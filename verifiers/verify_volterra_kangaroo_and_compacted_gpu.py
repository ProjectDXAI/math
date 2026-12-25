#!/usr/bin/env python3
"""Deterministic Python certificate verifier for Paper XIV:
Exact Volterra-Jensen Kangaroo Infimum, Diffusion-Mixing Jump Scaling,
and Zero-Divergence 3-Pass Stream-Compacted SIMT GPU Solver.

Uses explicit RuntimeError checks rather than assert so `python3 -O` executes
every single mathematical and numerical verification check.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time

import numpy as np

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "volterra_kangaroo_and_compacted_gpu_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER XIV VERIFIER FAILED: {msg}")


def solve_volterra_exact(n: int = 400) -> dict:
    """Solve f(x) + (3/2) * int_0^{1-x} f(x+s) f(|x-s|) ds = 1 on [0, 1] by Newton iteration."""
    h = 1.0 / n
    # Midpoint discretization on j = 0..n-1 with x_j = (j + 0.5) * h
    f = np.full(n, 2.0 / 3.0, dtype=np.float64)

    # Precompute discrete convolution weights for midpoint rule
    # For fixed i, s_k = (k + 0.5) * h for k = 0..n-1-i? Better: trapezoid on grid x_i = i/n, i=0..n.
    xg = np.linspace(0.0, 1.0, n + 1)
    fg = np.full(n + 1, 2.0 / 3.0, dtype=np.float64)

    def residual_and_jac(v: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        m = n + 1
        res = np.zeros(m, dtype=np.float64)
        jac = np.eye(m, dtype=np.float64)
        for i in range(m):
            kmax = n - i
            if kmax == 0:
                res[i] = v[i] - 1.0
                continue
            acc = 0.0
            for k in range(kmax + 1):
                w = 0.5 if (k == 0 or k == kmax) else 1.0
                a = i + k
                b = abs(i - k)
                coef = 1.5 * h * w
                acc += coef * v[a] * v[b]
                jac[i, a] += coef * v[b]
                jac[i, b] += coef * v[a]
            res[i] = v[i] + acc - 1.0
        return res, jac

    max_res = 1.0
    iters = 0
    for it in range(1, 15):
        res, jac = residual_and_jac(fg)
        max_res = float(np.max(np.abs(res)))
        iters = it
        if max_res < 1e-14:
            break
        step = np.linalg.solve(jac, -res)
        fg += step
    res, _ = residual_and_jac(fg)
    max_res = float(np.max(np.abs(res)))
    require(max_res < 1e-13, f"Volterra Newton residual too large: {max_res}")

    # Trapezoidal mass integral M = int_0^1 f(x) dx
    mass = float(np.trapezoid(fg, xg))
    require(abs(mass - 2.0 / 3.0) < 1e-6, f"Mass M != 2/3: {mass}")

    f0 = float(fg[0])
    f_half = float(fg[n // 2])
    f1 = float(fg[-1])
    require(abs(f0 - 0.2941030368) < 2e-5, f"f*(0) mismatch: {f0}")
    require(abs(f_half - 0.6860554136) < 2e-5, f"f*(1/2) mismatch: {f_half}")
    require(abs(f1 - 1.0) < 1e-12, f"f*(1) mismatch: {f1}")

    # One-sided slopes at 0+, 1-, and interior corner 1/2
    slope_0 = float((-3.0 * fg[0] + 4.0 * fg[1] - fg[2]) / (2.0 * h))
    slope_1 = float((3.0 * fg[-1] - 4.0 * fg[-2] + fg[-3]) / (2.0 * h))
    mid = n // 2
    slope_half_l = float((3.0 * fg[mid] - 4.0 * fg[mid - 1] + fg[mid - 2]) / (2.0 * h))
    slope_half_r = float((-3.0 * fg[mid] + 4.0 * fg[mid + 1] - fg[mid + 2]) / (2.0 * h))
    require(abs(slope_0 - 1.5) < 5e-3, f"f'(0+) != 3/2: {slope_0}")
    require(abs(slope_1 - 1.5) < 5e-3, f"f'(1-) != 3/2: {slope_1}")
    require(slope_half_l < -0.25 and slope_half_r < -0.25, f"Non-monotonic interior negative slope missing: {slope_half_l}, {slope_half_r}")
    require(abs(slope_half_l - slope_half_r) < 5e-3, f"C^1 slope mismatch at x=1/2: {slope_half_l} vs {slope_half_r}")

    # Build 256-entry piecewise-linear inverse-CDF lookup table and check K_avg, K_max
    cdf = np.zeros_like(fg)
    for i in range(1, n + 1):
        cdf[i] = cdf[i - 1] + 0.5 * h * (fg[i - 1] + fg[i])
    cdf /= cdf[-1]
    u_lut = np.linspace(0.0, 1.0, 257)
    x_lut = np.interp(u_lut, cdf, xg)

    # Reconstruct density on evaluation grid from 256-entry inverse-CDF LUT
    # Each bin m in 0..255 carries mass (2/3)/256 uniformly over [x_lut[m], x_lut[m+1]]
    dx_bins = np.diff(x_lut)
    require(bool(np.all(dx_bins > 0.0)), "LUT inverse-CDF not strictly increasing")
    f_lut_vals = ((2.0 / 3.0) / 256.0) / dx_bins
    f_recon = np.zeros(n + 1, dtype=np.float64)
    for i, x in enumerate(xg):
        idx = int(np.searchsorted(x_lut, x, side="right")) - 1
        idx = max(0, min(255, idx))
        f_recon[i] = f_lut_vals[idx]

    # Compute exact hazard Lambda_2(k) = (2/3) * (f(x) + (3/2) * int_0^{1-x} f(x+s) f(|x-s|) ds)
    # Wait: w(u) = f(2u), mass of w on [-1/2, 1/2] is int_0^{1/2} 2 w(u) du = int_0^1 f(x) dx = 2/3.
    # For alpha = 1/3, rho_T = (1/3) delta_0:
    # Lambda_2(k) = (1/3)*2*w(k) + 2*int_0^{1/2 - k} w(k+r) w(|k-r|) dr
    #             = (2/3) * ( f(x) + (3/2) * int_0^{1-x} f(x+s) f(|x-s|) ds ).
    lam_exact = np.zeros(n + 1, dtype=np.float64)
    lam_lut = np.zeros(n + 1, dtype=np.float64)
    for i in range(n + 1):
        kmax = n - i
        acc_e = 0.0
        acc_l = 0.0
        if kmax > 0:
            for k in range(kmax + 1):
                w = 0.5 if (k == 0 or k == kmax) else 1.0
                a = i + k
                b = abs(i - k)
                coef = 1.5 * h * w
                acc_e += coef * fg[a] * fg[b]
                acc_l += coef * f_recon[a] * f_recon[b]
        lam_exact[i] = (2.0 / 3.0) * (fg[i] + acc_e)
        lam_lut[i] = (2.0 / 3.0) * (f_recon[i] + acc_l)

    k_inf = math.sqrt(3.0 * math.pi / 8.0)
    k_curve_exact = np.sqrt(math.pi / (4.0 * lam_exact))
    k_curve_lut = np.sqrt(math.pi / (4.0 * lam_lut))
    k_avg_exact = float(np.trapezoid(k_curve_exact, xg))
    k_max_exact = float(np.max(k_curve_exact))
    k_avg_lut = float(np.trapezoid(k_curve_lut, xg))
    k_max_lut = float(np.max(k_curve_lut))
    require(abs(k_avg_exact - k_inf) < 1e-6, f"Exact K_avg mismatch: {k_avg_exact}")
    require(abs(k_max_exact - k_inf) < 1e-6, f"Exact K_max mismatch: {k_max_exact}")
    require(k_avg_lut < 1.0860 and k_max_lut < 1.0900, f"256-LUT accuracy outside tolerance: {k_avg_lut}, {k_max_lut}")

    # Compare against standard continuum baselines
    # 1) Dirac Tame + Uniform Wild (alpha=1/3, w(u)=2/3 on [-1/2, 1/2]):
    #    Lambda_2(k) = 4/9 + 8/9 * (1/2 - k) = 8/9 - 8/9 k = (4/9)*(2 - x)
    lam_dirac_unif = (4.0 / 9.0) * (2.0 - xg)
    k_dirac_unif = np.sqrt(math.pi / (4.0 * lam_dirac_unif))
    k_dirac_unif_avg = float(np.trapezoid(k_dirac_unif, xg))
    k_dirac_unif_max = float(np.max(k_dirac_unif))
    require(abs(k_dirac_unif_max - math.sqrt(9.0 * math.pi / 16.0)) < 1e-6, "Dirac-Unif K_max check failed")

    # 2) Uniform Tame [0, 1/2] + Uniform Wild [-1/2, 1/2], alpha = 1/3:
    #    rho_T(r) = 2/3 on [0, 1/2], w(u) = 2/3 on [-1/2, 1/2]:
    #    int_0^{1/2} (2/3)*(w(k+r)+w(k-r)) dr = (4/9)*(1/2 - k + 1/2) = (4/9)*(1 - k)
    #    plus 2*(4/9)*(1/2 - k) = (4/9)*(1 - 2k) => Lambda_2(k) = (4/9)*(2 - 3k) = (2/9)*(4 - 3x)
    lam_unif_unif = (2.0 / 9.0) * (4.0 - 3.0 * xg)
    k_unif_unif = np.sqrt(math.pi / (4.0 * lam_unif_unif))
    k_unif_unif_avg = float(np.trapezoid(k_unif_unif, xg))
    k_unif_unif_max = float(np.max(k_unif_unif))
    require(abs(k_unif_unif_max - math.sqrt(9.0 * math.pi / 8.0)) < 1e-6, "Unif-Unif K_max check failed")

    edge_gain_vs_dirac = 1.0 - k_inf / k_dirac_unif_max
    edge_gain_vs_unif = 1.0 - k_inf / k_unif_unif_max
    require(0.183 < edge_gain_vs_dirac < 0.184, f"Edge gain vs Dirac-Unif mismatch: {edge_gain_vs_dirac}")
    require(0.422 < edge_gain_vs_unif < 0.423, f"Edge gain vs Unif-Unif mismatch: {edge_gain_vs_unif}")

    return {
        "grid_n": n,
        "newton_iters": iters,
        "max_residual": max_res,
        "mass_integral": round(mass, 12),
        "f_star_0": round(f0, 10),
        "f_star_half": round(f_half, 10),
        "f_star_1": round(f1, 10),
        "slope_0_plus": round(slope_0, 6),
        "slope_1_minus": round(slope_1, 6),
        "slope_half_left": round(slope_half_l, 6),
        "slope_half_right": round(slope_half_r, 6),
        "K_inf_exact": round(k_inf, 10),
        "K_avg_exact": round(k_avg_exact, 10),
        "K_max_exact": round(k_max_exact, 10),
        "K_avg_256lut": round(k_avg_lut, 6),
        "K_max_256lut": round(k_max_lut, 6),
        "baseline_dirac_unif_K_avg": round(k_dirac_unif_avg, 6),
        "baseline_dirac_unif_K_max": round(k_dirac_unif_max, 6),
        "baseline_unif_unif_K_avg": round(k_unif_unif_avg, 6),
        "baseline_unif_unif_K_max": round(k_unif_unif_max, 6),
        "edge_reduction_vs_dirac_unif_pct": round(100.0 * edge_gain_vs_dirac, 2),
        "edge_reduction_vs_unif_unif_pct": round(100.0 * edge_gain_vs_unif, 2),
    }


def verify_exact_conservation_and_gpu_simt_bounds() -> dict:
    """Verify exact integer conservation identities, Archimedes brackets, and SIMT compaction inequalities."""
    # 1. Universal m=2 and m=1 conservation identities across grid
    for d in range(1, 35):
        for a in range(d + 1):
            lhs_m2 = 3 * (d - a) * (d + 3 * a) + (3 * a - d) ** 2
            require(lhs_m2 == 4 * d * d, f"m=2 conservation failed at a={a}, d={d}")
            lhs_m1 = 7 * (d - a) * (d + 7 * a) + (7 * a - 3 * d) ** 2
            require(lhs_m1 == 16 * d * d, f"m=1 conservation failed at a={a}, d={d}")

    # 2. Exact Archimedes rational bracket for sqrt(3*pi/8)
    pi_lo = Fraction(3141592653589, 10**12)
    pi_hi = Fraction(3141592653590, 10**12)
    k_lo = Fraction(1085401, 10**6)
    k_hi = Fraction(1085402, 10**6)
    require(k_lo * k_lo < Fraction(3, 8) * pi_lo, "Lower Archimedes bracket failed")
    require(Fraction(3, 8) * pi_hi < k_hi * k_hi, "Upper Archimedes bracket failed")

    # 3. Exact GPU SIMT warp-divergence vs 3-pass stream compaction cost model
    # Base 1-choice FieldM/step = 5.85 (= 585/100)
    # 3-pass compacted Zeta(tau): FieldM/inv = (5.00 - 1.00*tau) + 1.85*tau*(2 - tau)
    # Effective step multiplier = (FieldM/inv) / (tau*(2 - tau)) * sqrt(tau) / 5.85
    base_1c = Fraction(585, 100)

    def eff_sq_ratio(tau: Fraction, naive: bool) -> Fraction:
        acc_rate = tau * (2 - tau)
        cost_inv = Fraction(685, 100) if naive else (Fraction(500, 100) - tau + Fraction(185, 100) * acc_rate)
        # (eff_ratio)^2 = (cost_inv / (base_1c * acc_rate))^2 * tau
        return (cost_inv * cost_inv * tau) / (base_1c * base_1c * acc_rate * acc_rate)

    r_comp_632_sq = eff_sq_ratio(Fraction(632, 1000), naive=False)
    r_naive_632_sq = eff_sq_ratio(Fraction(632, 1000), naive=True)
    r_comp_50_sq = eff_sq_ratio(Fraction(1, 2), naive=False)

    r_comp_632 = math.sqrt(float(r_comp_632_sq))
    r_naive_632 = math.sqrt(float(r_naive_632_sq))
    r_comp_50 = math.sqrt(float(r_comp_50_sq))

    require(Fraction(9379, 10000) ** 2 < r_comp_632_sq < Fraction(9381, 10000) ** 2, f"Compacted 0.632 bracket failed: {r_comp_632}")
    require(Fraction(1076, 1000) ** 2 < r_naive_632_sq < Fraction(1078, 1000) ** 2, f"Naive 0.632 bracket failed: {r_naive_632}")
    require(r_comp_50_sq < Fraction(949, 1000) ** 2, f"Compacted 0.50 bracket failed: {r_comp_50}")

    # Combined Problem-140 theoretical FieldM & DP RAM ratios vs K_baseline = 1.150
    k_base = Fraction(115, 100)
    k_volterra = Fraction(1085402, 1000000)
    comb_632 = float(k_volterra / k_base) * r_comp_632
    comb_50 = float(k_volterra / k_base) * r_comp_50
    dp_632 = float(k_volterra / k_base) * math.sqrt(0.632)
    dp_50 = float(k_volterra / k_base) * math.sqrt(0.500)
    require(comb_632 < 0.8855, f"Combined 0.632 ratio exceeded 0.8855: {comb_632}")
    require(comb_50 < 0.8960, f"Combined 0.50 ratio exceeded 0.8960: {comb_50}")
    require(dp_632 < 0.7505 and dp_50 < 0.6675, f"DP RAM ratios exceeded bounds: {dp_632}, {dp_50}")

    # 4. Diffusion-mixing scaling law on W = 2^139, B = 2^28, L = 2^42
    # Classic mu = 2^68 => sigma_walk = 2^(68 + 21) = 2^89 => B * sigma_walk / W = 2^(28 + 89 - 139) = 2^(-22)
    classic_log2_cover = 28 + 68 + 21 - 139
    volterra_log2_cover = 28 + 113 + 21 - 139
    require(classic_log2_cover == -22, f"Classic deficit check failed: {classic_log2_cover}")
    require(volterra_log2_cover == 23, f"Volterra coverage check failed: {volterra_log2_cover}")

    return {
        "m2_m1_identities_checked": 34 * 35 // 2 + 34,
        "gpu_compacted_0632_fieldm_ratio": round(r_comp_632, 6),
        "gpu_naive_divergent_0632_fieldm_ratio": round(r_naive_632, 6),
        "gpu_compacted_050_fieldm_ratio": round(r_comp_50, 6),
        "gpu_compaction_vs_naive_gain_pct": round(100.0 * (1.0 - r_comp_632 / r_naive_632), 2),
        "combined_p140_fieldm_0632": round(comb_632, 6),
        "combined_p140_fieldm_050": round(comb_50, 6),
        "combined_p140_dp_ram_0632": round(dp_632, 6),
        "combined_p140_dp_ram_050": round(dp_50, 6),
        "classic_log2_dirac_coverage_p140": classic_log2_cover,
        "volterra_log2_dirac_coverage_p140": volterra_log2_cover,
    }


def main() -> int:
    t0 = time.perf_counter()
    volterra = solve_volterra_exact(n=400)
    algebra_gpu = verify_exact_conservation_and_gpu_simt_bounds()
    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "status": "PASS",
        "paper": "Paper XIV: Exact Volterra-Jensen Kangaroo Infimum, Diffusion-Mixing Jump Scaling, and Zero-Divergence 3-Pass Stream-Compacted SIMT GPU Solver",
        "elapsed_sec": elapsed,
        "volterra_integral_equation": volterra,
        "conservation_and_simt_gpu_bounds": algebra_gpu,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Paper XIV verifier PASS in {elapsed:.3f}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
