#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper XVI:
  Log-Free Binary Schatten Bounds, Antipodal Brascamp-Lieb Symmetrization,
  Dual-Fourier Cube Slicing, and Concrete Multi-Quadrillion MAJ o THR
  Lower Bounds on secp256k1.

Uses 50-digit outward-rounded Decimal arithmetic (`ROUND_CEILING` / `ROUND_FLOOR`)
for all certified binary (Suite A, N_bins = 8,000) and multi-limb (Suite F)
gate bounds, zero external packages (stdlib only), and zero `assert` statements
(safe under `python3 -O`). Writes `antipodal_bl_quotient_towers_receipt.json`.
"""
from __future__ import annotations

from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
CERT_JSON_PATH = HERE / "secp256k1_k_certificates.json"
RECEIPT_PATH = HERE / "antipodal_bl_quotient_towers_receipt.json"
EXPECTED_CERT_SHA256 = "7fab22f76dc3775579f13bd7e4c70567d60050648acd80252b78508d8b6cc58b"

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_L = 1 << 128
SECP_DELTA = (1 << 32) + 977


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# High-precision outward-rounded Decimal primitives (50 decimal digits)
# ==============================================================================

def _compute_pi_bounds(prec: int = 50) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec + 10
        def atan_dec(x: Decimal) -> Decimal:
            x2 = x * x
            term = x
            s = x
            k = 1
            eps = Decimal(10) ** (-(prec + 6))
            while True:
                term = -term * x2
                add = term / Decimal(2 * k + 1)
                if abs(add) < eps:
                    break
                s += add
                k += 1
            return s
        pi_mid = Decimal(4) * (Decimal(4) * atan_dec(Decimal(1) / Decimal(5)) - atan_dec(Decimal(1) / Decimal(239)))
        pad = Decimal(10) ** (-(prec - 4))
        return pi_mid - pad, pi_mid + pad


PI_LO, PI_HI = _compute_pi_bounds(50)


def dec_log2_ub(x: Decimal, prec: int = 50) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 6
        ctx.rounding = ROUND_CEILING
        ln_x = x.ln()
        ctx.rounding = ROUND_FLOOR
        ln_2 = Decimal(2).ln()
        ctx.rounding = ROUND_CEILING
        return ln_x / ln_2


def dec_log2_lb(x: Decimal, prec: int = 50) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 6
        ctx.rounding = ROUND_FLOOR
        ln_x = x.ln()
        ctx.rounding = ROUND_CEILING
        ln_2 = Decimal(2).ln()
        ctx.rounding = ROUND_FLOOR
        return ln_x / ln_2


def dec_pow_ub(base: Decimal, exp: Decimal, prec: int = 50) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 6
        ctx.rounding = ROUND_CEILING
        return (exp * base.ln()).exp()


def dec_pow_lb(base: Decimal, exp: Decimal, prec: int = 50) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 6
        ctx.rounding = ROUND_FLOOR
        return (exp * base.ln()).exp()


# ==============================================================================
# Suite A: Zero-Parameter Log-Free Binary secp256k1 Concrete Gates (Sec. 2)
# Outward-rounded 50-digit Decimal certificate at N_bins = 8,000, K_cut = 400
# ==============================================================================

def compute_schatten_staircase_Cp_dec(p_num: int, p_den: int, log2_L_int: int, n_terms: int = 25000) -> Decimal:
    """Strict outward-rounded upper bound on C_p(L) for p = p_num / p_den > 1."""
    with localcontext() as ctx:
        ctx.prec = 50
        p = Decimal(p_num) / Decimal(p_den)
        # Sum (2j - 1)^{-p} for j = 1..n_terms, plus integral upper bound on tail
        # sum_{j > n} (2j-1)^{-p} <= int_{n}^{\infty} (2x-1)^{-p} dx = (2n-1)^{1-p} / (2(p-1))
        ctx.rounding = ROUND_CEILING
        s_odd = Decimal(0)
        for j in range(1, n_terms + 1):
            term_base = Decimal(2 * j - 1)
            s_odd += dec_pow_ub(term_base, -p)
        tail_ub = dec_pow_ub(Decimal(2 * n_terms - 1), Decimal(1) - p) / (Decimal(2) * (p - Decimal(1)))
        two_over_pi_ub = Decimal(2) / PI_LO
        two_over_pi_lb = Decimal(2) / PI_HI
        main_term = Decimal(2) * dec_pow_ub(two_over_pi_ub, p) * (s_odd + tail_ub)
        # Additive remainder: (1 - (2/pi)^p) * L^{1-p}
        rem_factor = Decimal(1) - dec_pow_lb(two_over_pi_lb, p)
        L_pow = dec_pow_ub(Decimal(2), Decimal(log2_L_int) * (Decimal(1) - p))
        total = main_term + rem_factor * L_pow
        return dec_pow_ub(total, Decimal(1) / p)


def _r_cont_dec(alpha: Decimal, t: Decimal) -> Decimal:
    if t <= 0:
        return Decimal(1) + Decimal(2) * alpha / Decimal(3)
    if t <= alpha:
        return Decimal(1) + Decimal(2) * alpha / Decimal(3) - (t * t) / alpha + (t ** 3) / (Decimal(3) * alpha * alpha)
    if t <= 1:
        return Decimal(1) + alpha - t
    if t <= 1 + alpha:
        return (
            alpha ** 3 - alpha * alpha * t + alpha * alpha
            + (t ** 3) / Decimal(6) - (t * t) / Decimal(2) + t / Decimal(2) - Decimal(1) / Decimal(6)
        ) / (alpha * alpha)
    if t < 1 + 2 * alpha:
        return ((Decimal(1) + Decimal(2) * alpha - t) ** 3) / (Decimal(6) * alpha * alpha)
    return Decimal(0)


def _M_cont_dec(alpha: Decimal, t: Decimal) -> Decimal:
    if t <= 1:
        return Decimal(1)
    if t < 1 + 2 * alpha:
        return ((Decimal(1) + Decimal(2) * alpha - t) / (Decimal(2) * alpha)) ** 2
    return Decimal(0)


def _D2_cont_dec(alpha: Decimal, t: Decimal) -> Decimal:
    if t <= 0:
        return Decimal(8) / alpha
    if t <= alpha:
        return (Decimal(8) * alpha - Decimal(4) * t) / (alpha * alpha)
    if t <= 1 + alpha:
        return Decimal(4) / alpha
    if t < 1 + 2 * alpha:
        return Decimal(4) * (Decimal(1) + Decimal(2) * alpha - t) / (alpha * alpha)
    return Decimal(0)


def _build_grid_dec(alpha: Decimal, N_bins: int) -> tuple[Decimal, list[Decimal], list[Decimal], list[Decimal]]:
    with localcontext() as ctx:
        ctx.prec = 50
        ctx.rounding = ROUND_CEILING
        tmax = Decimal(1) + Decimal(2) * alpha
        dt = tmax / Decimal(N_bins)
        # Left endpoint t_left_i = i * tmax / N_bins rounded DOWN so monotone non-increasing functions are UPPER-bounded
        ctx.rounding = ROUND_FLOOR
        ts = [Decimal(i) * tmax / Decimal(N_bins) for i in range(N_bins)]
        ctx.rounding = ROUND_CEILING
        r_vals = [_r_cont_dec(alpha, t) for t in ts]
        M_vals = [_M_cont_dec(alpha, t) for t in ts]
        D2_vals = [_D2_cont_dec(alpha, t) for t in ts]
        return dt, r_vals, M_vals, D2_vals


def _phi_ub_from_grid(
    x_lb: Decimal, L_inv_ub: Decimal, dt_ub: Decimal,
    r_vals: list[Decimal], M_vals: list[Decimal], D2_vals: list[Decimal]
) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = 50
        ctx.rounding = ROUND_CEILING
        c1_add = (Decimal(1) - Decimal(2) / PI_HI) * L_inv_ub
        c2_add = Decimal("0.25") * (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * (L_inv_ub * L_inv_ub)
        c1 = Decimal(1) / (PI_LO * x_lb) + c1_add
        c2 = Decimal(1) / (Decimal(4) * PI_LO * PI_LO * x_lb * x_lb) + c2_add
        s = Decimal(0)
        for rv, Mv, D2v in zip(r_vals, M_vals, D2_vals):
            v = rv
            v1 = Mv * c1
            if v1 < v:
                v = v1
            v2 = D2v * c2
            if v2 < v:
                v = v2
            s += v
        return Decimal(2) * s * dt_ub


def compute_secp_zero_param_dec(
    alpha_num: int, alpha_den: int, C_43_ub: Decimal, N_bins: int = 8000, K_cut: int = 400
) -> dict:
    """Outward-rounded 50-digit Decimal certificate for live secp256k1 at R = round(alpha * L)."""
    with localcontext() as ctx:
        ctx.prec = 50
        # Exact integer ramp R = round(alpha_num * L / alpha_den)
        R_int = (alpha_num * SECP_L + alpha_den // 2) // alpha_den
        L_dec = Decimal(SECP_L)
        P_dec = Decimal(SECP_P)
        D_dec = Decimal(SECP_DELTA)

        # Outward bounds on exact alpha_eff = R_int / L
        ctx.rounding = ROUND_CEILING
        alpha_ub = Decimal(R_int) / L_dec
        ctx.rounding = ROUND_FLOOR
        alpha_lb = Decimal(R_int) / L_dec

        # Use alpha_ub in increasing factors and exact alpha_eff (rounded outward) on grid
        # Note: for alpha = 1/4 and 1/2, R_int / L is exact binary terminating!
        ctx.rounding = ROUND_CEILING
        L_inv = Decimal(1) / L_dec
        # L / sqrt(p) = (1 - Delta / L^2)^{-1/2}
        one_m_d = (P_dec / (L_dec * L_dec))  # < 1; floor for denominator
        ctx.rounding = ROUND_FLOOR
        one_m_d_lb = P_dec / (L_dec * L_dec)
        sqrt_ratio_lb = one_m_d_lb.sqrt()
        ctx.rounding = ROUND_CEILING
        L_over_sqrtp_ub = Decimal(1) / sqrt_ratio_lb

        # Repaired 2D Solinas split: main box 1 <= |q| <= 2^64 AND 1 <= |r| <= 2^64
        # On the 2D main box, ||h/p|| >= (|q| - 2^{-64})/L and ||Lh/p|| >= (|r| - (2^64+1)*Delta/L)/L
        eps_shift_ub = Decimal((1 << 64) + 1) * D_dec / L_dec
        check(eps_shift_ub > Decimal(1) / Decimal(1 << 64), "eps_shift must dominate 2^{-64}")

        dt_ub, r_vals, M_vals, D2_vals = _build_grid_dec(alpha_ub, N_bins)
        # If alpha_lb < alpha_ub (non-dyadic ramp), pad outward across [alpha_lb, alpha_ub]
        B_tot_ub = Decimal(8) / alpha_lb + Decimal(16)
        if alpha_lb < alpha_ub:
            pad_a = (alpha_ub - alpha_lb) * Decimal(100)
            r_vals = [v + pad_a for v in r_vals]
            M_vals = [v + pad_a for v in M_vals]
            D2_vals = [v + pad_a * Decimal(100) for v in D2_vals]

        Phi0_ub = (Decimal(1) + alpha_ub) ** 2
        tail_exact = B_tot_ub * (
            Decimal(1) / (Decimal(4) * PI_LO * PI_LO * (Decimal(K_cut) - eps_shift_ub))
            + (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * L_inv / Decimal(8)
        )
        sum_k = tail_exact
        for k in range(1, K_cut + 1):
            sum_k += _phi_ub_from_grid(Decimal(k) - eps_shift_ub, L_inv, dt_ub, r_vals, M_vals, D2_vals)

        S_q0 = Decimal(2) * Phi0_ub * sum_k
        S_qr_main = Decimal(4) * sum_k * sum_k

        dt_500, r5, M5, D5 = _build_grid_dec(alpha_ub, 500)
        if alpha_lb < alpha_ub:
            pad_a = (alpha_ub - alpha_lb) * Decimal(100)
            r5 = [v + pad_a for v in r5]
            M5 = [v + pad_a for v in M5]
            D5 = [v + pad_a * Decimal(100) for v in D5]
        # Tail 1: |q| <= 2^64, |r| > 2^64 (||h/p|| >= (|q| - 1/2)/L, ||Lh/p|| >= (|r| - 1)/L)
        sum_q_half = _phi_ub_from_grid(Decimal("0.5"), L_inv, dt_500, r5, M5, D5) + sum_k
        tail_2p64 = B_tot_ub * (
            Decimal(1) / (Decimal(4) * PI_LO * PI_LO * (Decimal(1 << 64) - Decimal(1)))
            + (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * L_inv / Decimal(8)
        )
        S_qr_tail1 = Decimal(4) * sum_q_half * tail_2p64

        # Tail 2: 2^64 < |q| <= L/2, arbitrary r in (-L/2, L/2] \ {0}
        # ||h/p|| >= (|q| - 1)/L, while for fixed q the progression {r*L + q*Delta mod p} has
        # circle spacing >= L - Delta, so sum_r Phi_R(Lh) <= Phi_0 + 2 * sum_{k>=1} Phi_R((k - 0.5)*(1 - Delta/L))
        ctx.rounding = ROUND_FLOOR
        sp_lb = Decimal(1) - D_dec / L_dec
        ctx.rounding = ROUND_CEILING
        sum_shell_t2 = B_tot_ub * (
            Decimal(1) / (Decimal(4) * PI_LO * PI_LO * sp_lb * sp_lb * (Decimal(200) - Decimal("0.5")))
            + (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * L_inv / Decimal(8)
        )
        for k in range(1, 201):
            sum_shell_t2 += _phi_ub_from_grid((Decimal(k) - Decimal("0.5")) * sp_lb, L_inv, dt_500, r5, M5, D5)
        S_qr_tail2 = Decimal(2) * tail_2p64 * (Phi0_ub + Decimal(2) * sum_shell_t2)
        S_qr_tail = S_qr_tail1 + S_qr_tail2

        diag = Decimal(2) * (Decimal(1) + Decimal(2) * alpha_ub / Decimal(3)) * ((Decimal(1) + alpha_ub) ** 2)
        off_h0 = Decimal(11) * L_over_sqrtp_ub * ((Decimal(1) + alpha_ub) ** 4)
        off_hne0 = Decimal(12) * L_over_sqrtp_ub * (Decimal(2) * S_q0 + S_qr_main + S_qr_tail)
        S4_over_L3_ub = diag + off_h0 + off_hne0

        C4_p38_ub = (S4_over_L3_ub * (L_over_sqrtp_ub ** 3)).sqrt().sqrt()
        # Lower bounds on G(phi_0) and G(f_xi) using ROUND_FLOOR
        S4_root_ub = S4_over_L3_ub.sqrt().sqrt()
        denom_ub = C_43_ub * S4_root_ub
        ctx.rounding = ROUND_FLOOR
        G_phi0_lb = Decimal(1 << 32) / denom_ub
        p_over_L2_lb = P_dec / (L_dec * L_dec)
        G_xi_lb = (Decimal(2) / PI_HI) * p_over_L2_lb * G_phi0_lb
        p_eighth_ub = dec_pow_ub(P_dec, Decimal(1) / Decimal(8))
        c0_phi0_lb = G_phi0_lb / p_eighth_ub
        c0_xi_lb = G_xi_lb / p_eighth_ub
        log2_G_phi0_lb = dec_log2_lb(G_phi0_lb)
        log2_G_xi_lb = dec_log2_lb(G_xi_lb)

        return {
            "alpha": f"{alpha_num}/{alpha_den}",
            "alpha_exact_dyadic": (alpha_num * SECP_L) % alpha_den == 0,
            "N_bins": N_bins,
            "S4_over_L3_ub": float(S4_over_L3_ub.quantize(Decimal("0.000001"), rounding=ROUND_CEILING)),
            "K0_S4_over_p38_ub": float(C4_p38_ub.quantize(Decimal("0.000001"), rounding=ROUND_CEILING)),
            "G_phi0_millions_lb": float((G_phi0_lb / Decimal(10**6)).quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "log2_G_phi0_lb": float(log2_G_phi0_lb.quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)),
            "c0_phi0_p18_lb": float(c0_phi0_lb.quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)),
            "G_xi_millions_lb": float((G_xi_lb / Decimal(10**6)).quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "log2_G_xi_lb": float(log2_G_xi_lb.quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)),
            "c0_xi_p18_lb": float(c0_xi_lb.quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)),
            "S_qr_tail_ub": f"{float(S_qr_tail):.6e}",
        }


def compute_universal_all_prime_dec(C_43_all_ub: Decimal) -> dict:
    """Outward-rounded universal prime bound for L >= 16 (at exact R = floor(L/4), alpha in [1/4 - 3/(4L), 1/4])."""
    with localcontext() as ctx:
        ctx.prec = 50
        ctx.rounding = ROUND_CEILING
        L_min = 16
        L_inv = Decimal(1) / Decimal(L_min)
        scale_p = Decimal(1) + Decimal(2) / Decimal(L_min)
        # For any L >= 16, R = floor(L/4) satisfies alpha_eff in [13/64, 1/4] (at L=19, 4/19 = 0.2105)
        alpha_hi = Decimal(1) / Decimal(4)
        alpha_lo = Decimal(4) / Decimal(19)
        Phi0_ub = (Decimal(1) + alpha_hi) ** 2
        B_tot_ub = Decimal(8) / alpha_lo + Decimal(16)
        # Build outward envelope across alpha in [alpha_lo, alpha_hi] on N_bins = 1000
        N_bins = 1000
        tmax = Decimal(1) + Decimal(2) * alpha_hi
        dt = tmax / Decimal(N_bins)
        ctx.rounding = ROUND_FLOOR
        ts = [Decimal(i) * tmax / Decimal(N_bins) for i in range(N_bins)]
        ctx.rounding = ROUND_CEILING
        r_vals = [_r_cont_dec(alpha_hi, t) for t in ts]
        M_vals = [_M_cont_dec(alpha_hi, t) for t in ts]
        D2_vals = [max(_D2_cont_dec(alpha_lo, t), _D2_cont_dec(alpha_hi, t)) for t in ts]

        K_cut = 200
        sum_shell = B_tot_ub * (
            (scale_p * scale_p) / (Decimal(4) * PI_LO * PI_LO * (Decimal(K_cut) - Decimal("0.5")))
            + (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * L_inv / Decimal(8)
        )
        sum_q0_r = B_tot_ub * (
            (scale_p * scale_p) / (Decimal(4) * PI_LO * PI_LO * Decimal(K_cut))
            + (Decimal(1) - Decimal(4) / (PI_HI * PI_HI)) * L_inv / Decimal(8)
        )
        for k in range(1, K_cut + 1):
            sum_shell += _phi_ub_from_grid((Decimal(k) - Decimal("0.5")) / scale_p, L_inv, dt, r_vals, M_vals, D2_vals)
            sum_q0_r += _phi_ub_from_grid(Decimal(k) / scale_p, L_inv, dt, r_vals, M_vals, D2_vals)
        diag = Decimal(2) * (Decimal(1) + Decimal(2) * alpha_hi / Decimal(3)) * ((Decimal(1) + alpha_hi) ** 2)
        off_h0 = Decimal(11) * ((Decimal(1) + alpha_hi) ** 4)
        S4_L16 = diag + off_h0 + Decimal(12) * (Decimal(2) * Phi0_ub * sum_q0_r + Decimal(2) * sum_shell * (Phi0_ub + Decimal(2) * sum_shell))

        # Asymptotic L -> infinity at alpha = 1/4
        dt_a, ra, Ma, D2a = _build_grid_dec(alpha_hi, 1000)
        B_tot_a = Decimal(8) / alpha_hi + Decimal(16)
        sum_shell_a = B_tot_a / (Decimal(4) * PI_LO * PI_LO * (Decimal(K_cut) - Decimal("0.5")))
        sum_q0_a = B_tot_a / (Decimal(4) * PI_LO * PI_LO * Decimal(K_cut))
        for k in range(1, K_cut + 1):
            sum_shell_a += _phi_ub_from_grid(Decimal(k) - Decimal("0.5"), Decimal(0), dt_a, ra, Ma, D2a)
            sum_q0_a += _phi_ub_from_grid(Decimal(k), Decimal(0), dt_a, ra, Ma, D2a)
        S4_asym = diag + off_h0 + Decimal(12) * (Decimal(2) * Phi0_ub * sum_q0_a + Decimal(2) * sum_shell_a * (Phi0_ub + Decimal(2) * sum_shell_a))
        C4_L16 = S4_L16.sqrt().sqrt()
        C4_asym = S4_asym.sqrt().sqrt()
        ctx.rounding = ROUND_FLOOR
        c_gate_asym = Decimal(1) / (C_43_all_ub * C4_asym)
        return {
            "S4_univ_L_ge_16_over_p32_ub": float(S4_L16.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)),
            "K0_S4_univ_L_ge_16_over_p38_ub": float(C4_L16.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)),
            "S4_univ_asym_over_p32_ub": float(S4_asym.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)),
            "K0_S4_univ_asym_over_p38_ub": float(C4_asym.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)),
            "c_gate_univ_asym_p18_lb": float(c_gate_asym.quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)),
        }


def audit_suite_a_zero_param() -> dict:
    check(SECP_P == SECP_L * SECP_L - SECP_DELTA, "secp256k1 Solinas identity failed")
    check(SECP_P % 12 == 7, "secp256k1 mod 12 != 7")
    cubic_char = pow(SECP_P - 7, (SECP_P - 1) // 3, SECP_P)
    check(cubic_char != 1 and pow(cubic_char, 3, SECP_P) == 1, "x^3 + 7 not irreducible over F_{p_secp}")

    C_43_secp = compute_schatten_staircase_Cp_dec(4, 3, 128, n_terms=25000)
    C_43_all = compute_schatten_staircase_Cp_dec(4, 3, 1, n_terms=25000)
    C_65_secp = compute_schatten_staircase_Cp_dec(6, 5, 128, n_terms=25000)
    check(C_43_secp < Decimal("1.915505"), f"C_43_secp exceeded 1.915505: {C_43_secp}")

    # Sweep with N_bins = 8,000 for optimal alpha = 1/4, and N_bins = 4,000 for secondary ramps
    sweep_specs = [(3, 20, 4000), (1, 5, 4000), (1, 4, 8000), (3, 10, 4000), (2, 5, 4000), (1, 2, 4000)]
    sweep = [compute_secp_zero_param_dec(num, den, C_43_secp, N_bins=nb, K_cut=400) for num, den, nb in sweep_specs]
    best = max(sweep, key=lambda x: x["G_phi0_millions_lb"])
    check(best["alpha"] == "1/4", f"unexpected optimal alpha {best['alpha']}")
    check(best["S4_over_L3_ub"] <= 237.91, f"S4/L^3 exceeded 237.91: {best['S4_over_L3_ub']}")
    check(best["K0_S4_over_p38_ub"] <= 3.9274, f"||K_0||_S4 exceeded 3.9274: {best['K0_S4_over_p38_ub']}")
    check(best["G_phi0_millions_lb"] > 570.91, f"G(phi_0) too small: {best['G_phi0_millions_lb']}")
    check(best["log2_G_phi0_lb"] > 29.0887, f"log2 G(phi_0) too small: {best['log2_G_phi0_lb']}")
    check(best["G_xi_millions_lb"] > 363.45, f"G(f_xi) too small: {best['G_xi_millions_lb']}")
    check(best["log2_G_xi_lb"] > 28.4372, f"log2 G(f_xi) too small: {best['log2_G_xi_lb']}")

    univ = compute_universal_all_prime_dec(C_43_all)
    check(univ["K0_S4_univ_asym_over_p38_ub"] < 4.478, f"universal asymptotic C4 mismatch: {univ}")

    # Small live curve exact checks: Dirichlet cosine identity at p=991, 3931 and S_4 domination at p=991
    small_curves = []
    max_trig_err = 0.0
    for p, L in ((991, 32), (3931, 64)):
        check(p % 12 == 7 and pow(p - 7, (p - 1) // 3, p) != 1, f"invalid test prime {p}")
        cos_sum = sum(abs(math.cos(2.0 * math.pi * y / p)) for y in range(p))
        exact_dir = 1.0 / math.sin(math.pi / (2.0 * p))
        err = abs(cos_sum - exact_dir) / exact_dir
        max_trig_err = max(max_trig_err, err)
        check(err < 1e-11 and cos_sum > (2.0 / math.pi) * p, f"Dirichlet cosine identity failed at p={p}")

        if L == 32:
            phi = [1 if pow((x * x * x + 7) % p, (p - 1) // 2, p) == 1 else -1 for x in range(p)]
            K0 = [[phi[(L * u + v) % p] for v in range(L)] for u in range(L)]
            G0 = [[sum(K0[i][k] * K0[j][k] for k in range(L)) for j in range(L)] for i in range(L)]
            S4_K0 = sum(G0[i][j] * G0[i][j] for i in range(L) for j in range(L))

            R = L // 4
            idx = list(range(-R + 1, L + R - 1))
            def gR(u: int) -> float:
                if 0 <= u <= L - 1:
                    return 1.0
                if -R < u < 0:
                    return 1.0 + u / R
                if L <= u < L - 1 + R:
                    return 1.0 - (u - (L - 1)) / R
                return 0.0
            sqg = [math.sqrt(gR(u)) for u in idx]
            N_R = len(idx)
            Kt = [[sqg[a] * sqg[b] * phi[(L * idx[a] + idx[b]) % p] for b in range(N_R)] for a in range(N_R)]
            Gt = [[sum(Kt[i][k] * Kt[j][k] for k in range(N_R)) for j in range(N_R)] for i in range(N_R)]
            S4_Kt = sum(Gt[i][j] * Gt[i][j] for i in range(N_R) for j in range(N_R))
            check(S4_K0 <= S4_Kt + 1e-9, "submatrix smoothing ||K0||_S4 <= ||K_tilde||_S4 failed")

            xi = 137
            R0 = [[phi[(L * u + v) % p] * math.cos(2.0 * math.pi * xi * ((L * u + v) % p) / p) for v in range(L)] for u in range(L)]
            GR = [[sum(R0[i][k] * R0[j][k] for k in range(L)) for j in range(L)] for i in range(L)]
            S4_R0 = sum(GR[i][j] * GR[i][j] for i in range(L) for j in range(L))
            check(S4_R0 <= S4_K0 + 1e-9, "||R_{0,xi}||_S4 <= ||K_0||_S4 failed")
            small_curves.append({
                "p": p, "L": L,
                "K0_S4_over_p38": round((S4_K0 ** 0.25) / (p ** 0.375), 5),
                "Kt_over_K0_S4_ratio": round((S4_Kt / S4_K0) ** 0.25, 5),
                "R0xi_over_K0_S4_ratio": round((S4_R0 / S4_K0) ** 0.25, 5),
            })

    return {
        "pass": True,
        "outward_rounded_decimal_digits": 50,
        "C_43_secp_ub": float(C_43_secp.quantize(Decimal("0.00000001"), rounding=ROUND_CEILING)),
        "C_43_all_L_ge_2_ub": float(C_43_all.quantize(Decimal("0.00000001"), rounding=ROUND_CEILING)),
        "C_65_secp_ub": float(C_65_secp.quantize(Decimal("0.00000001"), rounding=ROUND_CEILING)),
        "best_secp256k1_certified": best,
        "alpha_sweep": sweep,
        "universal_all_prime_bound": univ,
        "max_dirichlet_cos_rel_err": max_trig_err,
        "live_small_curve_checks": small_curves,
    }


# ==============================================================================
# Suite B: Antipodal Symmetrized GBL & Water-Filling Adaptive Cap (Sec. 4.1)
# ==============================================================================

def waterfill_cap(us: list[float], B_tot: float) -> float:
    """Finite water-filling cap: max(us) in inactive budget (sum u_j^2 <= B_tot), unique root otherwise."""
    if sum(u * u for u in us) <= B_tot:
        return max(max(us), math.sqrt(B_tot / len(us)))
    lo, hi = 0.0, max(us)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if sum(min(u, mid) ** 2 for u in us) <= B_tot:
            lo = mid
        else:
            hi = mid
    return lo


def audit_suite_b_antipodal_and_waterfill() -> dict:
    rng = random.Random(7701)
    max_lin = 0.0
    max_quad = 0.0
    for _ in range(50000):
        H = rng.uniform(10.0, 500.0)
        a = rng.uniform(-H, H)
        z = rng.uniform(-2.0 * H, 2.0 * H)
        dp = max(0.0, abs(a + z) - H)
        dm = max(0.0, abs(a - z) - H)
        az = abs(z)
        if az > 1e-12:
            max_lin = max(max_lin, (dp + dm) / az)
            max_quad = max(max_quad, (dp * dp + dm * dm) / (az * az))
    check(max_lin <= 1.0 + 1e-12 and max_quad <= 1.0 + 1e-12, "antipodal 1D inequality failed")

    # NC1: |z| = 1.2 * (2H) at corner a = H violates quadratic bound
    H_nc = 100.0
    z_nc = 240.0
    nc1_ratio = (max(0.0, H_nc + z_nc - H_nc) ** 2 + max(0.0, abs(H_nc - z_nc) - H_nc) ** 2) / (z_nc * z_nc)
    check(nc1_ratio > 1.02, f"NC1 failed to violate: {nc1_ratio}")

    # Water-filling adaptive L2 cap across r = 13..18 (verify weak dominance always + strict when active & min(u_j) < W_0)
    rungs = [(13, 920), (14, 565), (15, 370), (16, 256), (17, 184), (18, 138)]
    max_active_gain = 1.0
    max_coord_ratio = 0.0
    active_strict_checked = 0
    for _ in range(10000):
        r, M = rng.choice(rungs)
        s = rng.randint(2, r - 2)
        B_tot = ((M - 1.5) ** 2) * (r / (r - 1.0))
        us = [rng.uniform(0.1, 1.8) * math.sqrt(B_tot / s) for _ in range(s)]
        W_unif = math.sqrt(B_tot / s)
        W_wf = waterfill_cap(us, B_tot)
        check(W_wf >= W_unif - 1e-12, "water-filling failed to dominate uniform split")
        if sum(u * u for u in us) > B_tot:
            max_active_gain = max(max_active_gain, W_wf / W_unif)
            if min(us) < W_unif - 1e-9:
                check(W_wf > W_unif + 1e-12, "active clipping failed to give strict water-filling gain")
                active_strict_checked += 1
        sq_sum = sum(min(u, W_wf) ** 2 for u in us)
        max_z = math.sqrt((r - 1.0) / r * sq_sum)
        max_coord_ratio = max(max_coord_ratio, max_z / (M - 1.5))
    check(max_coord_ratio <= 1.0 + 1e-11 and max_active_gain > 1.5 and active_strict_checked > 1000, "water-filling audit failed")

    # NC2: Construct concrete vector z_perp in 1^perp with ||z_perp||^2 = 1.25 * B_nc overflowing |z_perp[0]| > M - 1.5
    r_nc, M_nc = 16, 256
    B_nc = ((M_nc - 1.5) ** 2) * (r_nc / (r_nc - 1.0))
    unit_vec = [(r_nc - 1.0) / math.sqrt(r_nc * (r_nc - 1.0))] + [-1.0 / math.sqrt(r_nc * (r_nc - 1.0))] * (r_nc - 1)
    check(abs(sum(unit_vec)) < 1e-12 and abs(sum(x * x for x in unit_vec) - 1.0) < 1e-12, "NC2 unit vector invalid")
    z_perp_nc = [math.sqrt(1.25 * B_nc) * x for x in unit_vec]
    nc2_z = max(abs(x) for x in z_perp_nc)
    check(nc2_z > M_nc - 1.5, "NC2 constructed vector in 1^perp did not overflow")

    return {
        "pass": True,
        "antipodal_1d_trials": 50000,
        "max_lin_ratio": round(max_lin, 12),
        "max_quad_ratio": round(max_quad, 12),
        "nc1_overshift_quad_ratio": round(nc1_ratio, 6),
        "waterfill_trials": 10000,
        "active_strict_gain_trials": active_strict_checked,
        "max_active_waterfill_gain_over_uniform": round(max_active_gain, 4),
        "max_coord_over_M_minus_1_5": round(max_coord_ratio, 12),
        "nc2_constructed_1perp_max_coord": round(nc2_z, 4),
    }


# ==============================================================================
# Suite C: Dual-Fourier BL Concave Chord-Gap Pad & Subspace c_min >= 1/r (Sec. 4.2)
# ==============================================================================

def audit_suite_c_dual_fourier_bl() -> dict:
    rng = random.Random(7806)
    max_pad_ratio = 0.0
    for _ in range(20000):
        s1 = rng.uniform(0.01, 50.0)
        s2 = rng.uniform(0.01, 50.0)
        w = rng.uniform(0.01, 10.0)
        x = rng.uniform(0.0, w)
        rat = (4.0 * min(s1 * x, s2 * (w - x))) / ((s1 + s2) * w)
        max_pad_ratio = max(max_pad_ratio, rat)
    check(max_pad_ratio <= 1.0 + 1e-12, "concave chord-gap pad violated")

    # Gram-Schmidt check: for any d-subspace V containing 1 in R^r, c_i = ||P_V e_i||^2 >= 1/r
    min_rc = 1e9
    trials = 500
    for _ in range(trials):
        r = rng.randint(5, 16)
        d = rng.randint(2, r - 1)
        inv_sr = 1.0 / math.sqrt(r)
        basis = [[inv_sr] * r]
        while len(basis) < d:
            v = [rng.gauss(0.0, 1.0) for _ in range(r)]
            for b in basis:
                dot = sum(v[k] * b[k] for k in range(r))
                v = [v[k] - dot * b[k] for k in range(r)]
            nrm = math.sqrt(sum(x * x for x in v))
            if nrm > 1e-6:
                basis.append([x / nrm for x in v])
        cs = [sum(b[i] * b[i] for b in basis) for i in range(r)]
        check(abs(sum(cs) - d) < 1e-10, "trace(P_V) != d")
        min_rc = min(min_rc, r * min(cs))
    check(min_rc >= 1.0 - 1e-11, f"c_min < 1/r detected: r*c_min={min_rc}")

    # NC3: Construct explicit 10-dim coordinate subspace V_nc = span(e_0, ..., e_9) in R^16 (does not contain 1)
    basis_nc = [[1.0 if i == j else 0.0 for i in range(16)] for j in range(10)]
    cs_nc = [sum(b[i] * b[i] for b in basis_nc) for i in range(16)]
    nc3_cmin = min(cs_nc)
    check(abs(sum(cs_nc) - 10.0) < 1e-12 and nc3_cmin == 0.0 and nc3_cmin < 1.0 / 16.0, "NC3 failed")

    return {
        "pass": True,
        "chord_gap_trials": 20000,
        "max_chord_gap_ratio": round(max_pad_ratio, 12),
        "subspace_trials": trials,
        "min_r_times_c_i": round(min_rc, 12),
        "nc3_without_all_ones_cmin": nc3_cmin,
    }


# ==============================================================================
# Suite D: Primal-Dual Complement Duality & Root/Weight Quotient Orbits (Sec. 5.1)
# ==============================================================================

def exact_det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    A = [row[:] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for k in range(col, n):
                A[r][k] -= fac * A[col][k]
    return det


def audit_suite_d_duality_and_orbits() -> dict:
    B_A4 = [
        [1, -1, 0, 0, 0],
        [0, 1, -1, 0, 0],
        [0, 0, 1, -1, 0],
        [0, 0, 0, 1, -1],
    ]
    Ginv = [[Fraction(min(i + 1, j + 1) * (5 - max(i + 1, j + 1)), 5) for j in range(4)] for i in range(4)]

    rng = random.Random(7801)
    checked_duality = 0
    for _ in range(120):
        U = [[rng.randint(-2, 2) for _ in range(4)] for _ in range(2)]
        minors = [U[0][i] * U[1][j] - U[0][j] * U[1][i] for i in range(4) for j in range(i + 1, 4)]
        g = 0
        for mv in minors:
            g = math.gcd(g, abs(mv))
        if g != 1:
            continue
        L_du = [[Fraction(sum(U[row][k] * B_A4[k][c] for k in range(4))) for c in range(5)] for row in range(2)]
        G_du = [[sum(L_du[i][c] * L_du[j][c] for c in range(5)) for j in range(2)] for i in range(2)]
        det_du_sq = exact_det_fraction(G_du)

        M_f = [[Fraction(U[r0][c0]) for c0 in range(4)] for r0 in range(2)]
        pivs = []
        row = 0
        for col in range(4):
            piv = next((r0 for r0 in range(row, 2) if M_f[r0][col] != 0), None)
            if piv is None:
                continue
            M_f[row], M_f[piv] = M_f[piv], M_f[row]
            pv = M_f[row][col]
            M_f[row] = [x / pv for x in M_f[row]]
            for r0 in range(2):
                if r0 != row and M_f[r0][col] != 0:
                    fac = M_f[r0][col]
                    M_f[r0] = [M_f[r0][k] - fac * M_f[row][k] for k in range(4)]
            pivs.append(col)
            row += 1
        frees = [c0 for c0 in range(4) if c0 not in pivs]
        K_rows = []
        for fc in frees:
            vec = [Fraction(0)] * 4
            vec[fc] = Fraction(1)
            for ri, pc in enumerate(pivs):
                vec[pc] = -M_f[ri][fc]
            lcm_d = 1
            for x in vec:
                lcm_d = math.lcm(lcm_d, x.denominator)
            K_rows.append([int(x * lcm_d) for x in vec])
        k_minors = [K_rows[0][i] * K_rows[1][j] - K_rows[0][j] * K_rows[1][i] for i in range(4) for j in range(i + 1, 4)]
        gk = 0
        for mv in k_minors:
            gk = math.gcd(gk, abs(mv))
        KG = [[sum(Fraction(K_rows[i][a]) * Ginv[a][b] for a in range(4)) for b in range(4)] for i in range(2)]
        G_pr = [[sum(KG[i][b] * Fraction(K_rows[j][b]) for b in range(4)) for j in range(2)] for i in range(2)]
        det_pr_sq = exact_det_fraction(G_pr) / Fraction(gk * gk)
        check(det_du_sq == 5 * det_pr_sq, f"exact rational duality mismatch: {det_du_sq} vs 5*{det_pr_sq}")
        checked_duality += 1
    check(checked_duality >= 40, "too few primitive rank-2 sublattices checked")

    orbit_checks = {}
    for r in (5, 6, 7):
        cnt = {2: 0, 4: 0, "6a": 0, "6b": 0}
        for vec in itertools.product(range(-2, 3), repeat=r):
            if sum(vec) != 0:
                continue
            n2 = sum(x * x for x in vec)
            if n2 not in (2, 4, 6):
                continue
            g = 0
            for x in vec:
                g = math.gcd(g, abs(x))
            if g != 1:
                continue
            if n2 == 2:
                cnt[2] += 1
            elif n2 == 4:
                cnt[4] += 1
            elif max(abs(x) for x in vec) == 2:
                cnt["6a"] += 1
            else:
                cnt["6b"] += 1
        p2, p4, p6a, p6b = cnt[2] // 2, cnt[4] // 2, cnt["6a"] // 2, cnt["6b"] // 2
        check(p2 == math.comb(r, 2), f"A_{r-1} S=2 mismatch")
        check(p4 == 3 * math.comb(r, 4), f"A_{r-1} S=4 mismatch")
        check(p6a == 3 * math.comb(r, 3), f"A_{r-1} S=6a mismatch")
        check(p6b == 10 * math.comb(r, 6), f"A_{r-1} S=6b mismatch")
        orbit_checks[f"A_{r-1}"] = {"S2": p2, "S4": p4, "S6a": p6a, "S6b": p6b}

    nc4_dropped_A6 = orbit_checks["A_6"]["S6b"]
    check(nc4_dropped_A6 == 70, f"NC4 expected 70, got {nc4_dropped_A6}")

    for r in range(13, 19):
        check(r - 1 < 2 * (r - 2) < 2 * r < 3 * (r - 3) < min(3 * r - 1, 4 * (r - 4)), f"shell ordering failed at r={r}")
    check(4 * (6 - 4) < 3 * (6 - 3), "NC5 shell inversion at r=6 failed")

    return {
        "pass": True,
        "exact_rational_A4_Astar4_duality_checked": checked_duality,
        "exact_rational_duality_error": 0,
        "bruteforce_orbit_pairs": orbit_checks,
        "nc4_omitted_6b_pairs_on_A6": nc4_dropped_A6,
        "nc5_r6_shell_inversion_confirmed": True,
    }


# ==============================================================================
# Suite E: Sub-sqrt(2) Fundamental Theorem, Coset Fibers, Exact Collar & Ladder (Sec. 5.2)
# ==============================================================================

def audit_suite_e_fiber_collar_ladder() -> dict:
    min_nonfund = 1e9
    for p_dim in (5, 6):
        for vec in itertools.product(range(0, 3), repeat=p_dim):
            if min(vec) != 0:
                continue
            if max(vec) - min(vec) >= 2:
                pair_sum = sum((vec[i] - vec[j]) ** 2 for i in range(p_dim) for j in range(p_dim))
                norm2 = pair_sum / (2.0 * p_dim)
                min_nonfund = min(min_nonfund, norm2)
    check(abs(min_nonfund - 2.0) < 1e-12, f"non-fundamental min norm^2 != 2: {min_nonfund}")

    # 2. 1D Half-gamma coset indexed multiset enclosure k*h <= |t|_{(k)} <= (k+1)*h,
    #    explicitly including boundary shifts t0 = 0 and t0 = h plus 20,000 random shifts
    rng = random.Random(7807)
    for gamma_b in (0.5, 1.0, 2.0):
        h_b = 0.5 * gamma_b
        for t0_b in (0.0, h_b):
            pts = sorted(abs(t0_b + k * gamma_b) for k in range(-8, 9))
            for idx_k in range(12):
                check(idx_k * h_b - 1e-12 <= pts[idx_k] <= (idx_k + 1) * h_b + 1e-12, f"boundary half-gamma failed t0={t0_b}")
    for _ in range(20000):
        gamma = rng.uniform(0.2, 2.0)
        h = 0.5 * gamma
        t0 = rng.uniform(0.0, h)
        pts = sorted(abs(t0 + k * gamma) for k in range(-6, 7))
        for idx_k in range(10):
            check(idx_k * h - 1e-12 <= pts[idx_k] <= (idx_k + 1) * h + 1e-12, "half-gamma bin containment failed")
    # NC6: shifted coset puts 2 points in [0, 0.6*gamma] while zero-shift puts only 1
    nc6_shifted = sum(1 for k in range(-3, 4) if abs(0.5 * 1.0 + k * 1.0) <= 0.6)
    nc6_zero = sum(1 for k in range(-3, 4) if abs(0.0 + k * 1.0) <= 0.6)
    check(nc6_shifted == 2 and nc6_zero == 1, "NC6 coset undercount check failed")

    # 3. Exact 8-rung geometric ladder independent predicates evaluated WITHOUT short-circuit break!
    #    Nested shells: Rung 0: max(tup) > T_0; Rung j (1 <= j < 8): T_j < max(tup) <= T_{j-1}; Inner: max(tup) <= T_7.
    #    And within rung j, unique first coordinate i where tup[i] > T_j.
    ladder = [12.0, 5.5, 2.75, 2.10, 1.78, 1.70, 1.55, 1.38]
    def rung_predicates(tup: list[float]) -> list[bool]:
        preds = [any(x > ladder[0] for x in tup)]
        for j in range(1, len(ladder)):
            preds.append(all(x <= ladder[j - 1] for x in tup) and any(x > ladder[j] for x in tup))
        preds.append(all(x <= ladder[-1] for x in tup))
        return preds

    hits = 0
    for _ in range(20000):
        tup = [rng.uniform(0.8, 14.0) for _ in range(6)]
        preds = rung_predicates(tup)
        check(sum(1 for b in preds if b) == 1, "independent ladder predicates overlapped or missed a tuple")
        active_rung = preds.index(True)
        if active_rung < len(ladder):
            T_in = ladder[active_rung]
            first_matches = [k for k in range(len(tup)) if all(tup[i] <= T_in for i in range(k)) and tup[k] > T_in]
            check(len(first_matches) == 1, "first-exceed index not unique inside active rung")
        hits += 1
    check(hits == 20000, "ladder count mismatch")
    inner_tup = [1.0] * 6
    check(rung_predicates(inner_tup)[-1] and sum(1 for b in rung_predicates(inner_tup) if b) == 1, "NC7 inner box check failed")

    return {
        "pass": True,
        "nonfundamental_min_norm2_Astar4_5": min_nonfund,
        "half_gamma_coset_trials": 20000,
        "half_gamma_boundary_t0_0_and_h_verified": True,
        "nc6_coset_undercount": {"shifted": nc6_shifted, "zero_shift": nc6_zero},
        "geometric_ladder_independent_predicate_trials": hits,
        "nc7_inner_box_confirmed": True,
    }


# ==============================================================================
# Suite F: 50-Digit Outward-Rounded Recomputation of All 12 Rung-Branch Gates (Sec. 6)
# ==============================================================================

def dec_log2_sum_ub(vals: list[Decimal], prec: int = 50) -> Decimal:
    """Exact outward-rounded log2(sum_i 2^{vals[i]}) with zero tail dropping."""
    with localcontext() as ctx:
        ctx.prec = prec + 6
        ctx.rounding = ROUND_CEILING
        m = max(vals)
        s = Decimal(0)
        ln2_lb = Decimal(2).ln()
        ctx.rounding = ROUND_CEILING
        for v in vals:
            diff = v - m
            if diff == 0:
                s += Decimal(1)
            else:
                # diff < 0 => diff * ln2_lb >= diff * ln(2), so exp(diff * ln2_lb) is upper bound!
                s += (diff * ln2_lb).exp()
        return m + dec_log2_ub(s, prec=prec)


def compute_secp256k1_gates_dec(
    r: int, M: int, K_by_s: dict[int, Decimal], K_pad_ub: Decimal = Decimal(0)
) -> dict:
    """Outward-rounded 50-digit Decimal recomputation of all multi-limb gate bounds from input K[s]."""
    check((M ** r) <= (1 << 128) < ((M + 1) ** r), f"Exact 128-bit packing budget failed at r={r}, M={M}")
    with localcontext() as ctx:
        ctx.prec = 50
        L_int = M ** r
        L_dec = Decimal(L_int)
        P_dec = Decimal(SECP_P)
        log2_M_ub = dec_log2_ub(Decimal(M))
        log2_L_ub = dec_log2_ub(L_dec)
        log2_L_lb = dec_log2_lb(L_dec)
        log2_P_lb = dec_log2_lb(P_dec)
        log2_3_ub = dec_log2_ub(Decimal(3))

        Ks = [Decimal(0)] * r
        for s in range(1, r - 1):
            ctx.rounding = ROUND_CEILING
            bpiv_ub = dec_log2_ub(Decimal(math.comb(r - 1, s))) + Decimal(s * (r - 1 - s)) * log2_M_ub
            Ks[s] = min(K_by_s[s] + K_pad_ub, bpiv_ub)

        # Outward-rounded C_p(r, L) for p = 2r / (2r - 1)
        p_num, p_den = 2 * r, 2 * r - 1
        p_dec = Decimal(p_num) / Decimal(p_den)
        ctx.rounding = ROUND_CEILING
        N_z = 25000
        # Hermite-Hadamard convexity of x^{-p}: k^{-p} <= int_{k-1/2}^{k+1/2} x^{-p} dx,
        # so sum_{k >= N_z} k^{-p} <= int_{N_z - 1/2}^{infty} x^{-p} dx = (N_z - 1/2)^{1-p} / (p - 1) strictly!
        s_z = Decimal(0)
        for k in range(1, N_z):
            s_z += dec_pow_ub(Decimal(k), -p_dec)
        zp_ub = s_z + dec_pow_ub(Decimal(N_z) - Decimal("0.5"), Decimal(1) - p_dec) / (p_dec - Decimal(1))
        two_pi_ub = Decimal(2) / PI_LO
        two_pi_lb = Decimal(2) / PI_HI
        one_m_2mp_ub = Decimal(1) - dec_pow_lb(Decimal(2), -p_dec)
        main_t = Decimal(2) * dec_pow_ub(two_pi_ub, p_dec) * one_m_2mp_ub * zp_ub
        rem_t = (Decimal(1) - dec_pow_lb(two_pi_lb, p_dec)) * dec_pow_ub(L_dec, Decimal(1) - p_dec)
        cp_ub = dec_pow_ub(main_t + rem_t, Decimal(1) / p_dec)
        log2_cp_ub = dec_log2_ub(cp_ub)

        catalan_r = math.comb(2 * r, r) // (r + 1)
        log2_even_main_ub = dec_log2_ub(Decimal(catalan_r)) + Decimal(r + 1) * log2_L_ub

        S2 = [[0] * (r + 1) for _ in range(r + 1)]
        S2[0][0] = 1
        for n in range(1, r + 1):
            for k in range(1, n + 1):
                S2[n][k] = k * S2[n - 1][k] + S2[n - 1][k - 1]
        subs = []
        for k in range(2, r + 1):
            ck = sum(S2[r][a] * S2[r][k - a] for a in range(1, k))
            if ck > 0:
                subs.append(dec_log2_ub(Decimal(ck)) + Decimal(k) * log2_L_ub)
        log2_even_sub_ub = dec_log2_sum_ub(subs)

        ctx.rounding = ROUND_CEILING
        inv_sqrtP_ub = Decimal(1) / P_dec.sqrt()
        inv_P_ub = Decimal(1) / P_dec
        weil_phi0_ub = dec_log2_ub(Decimal(6 * r - 2) * inv_sqrtP_ub + Decimal(2 * r * r - r + 1) * inv_P_ub)
        weil_xi_ub = dec_log2_ub(Decimal(6 * r) * inv_sqrtP_ub + Decimal(2 * r * r) * inv_P_ub)

        t_phi0 = [log2_even_main_ub, log2_even_sub_ub]
        t_xi = [log2_even_main_ub - Decimal(r), log2_even_sub_ub]

        ctx.rounding = ROUND_FLOOR
        G_ideal_lb = log2_L_lb - log2_cp_ub - log2_even_main_ub / Decimal(2 * r)

        dom_d = dom_sU = dom_sW = 0
        dom_excess = Decimal("-1e9")
        for sU in range(r):
            for sW in range(r):
                d = sU + sW + 1
                if d == 1:
                    continue
                ctx.rounding = ROUND_CEILING
                log2_cnt = Ks[sU] + Ks[sW] + Decimal(d + 1) * log2_L_ub
                exp3_base = (d - 2) if (2 <= d <= 2 * r - 2) else (d - 1)
                exp3 = min(2 * (d - r), exp3_base) if (d >= r) else exp3_base
                # (r - d) * log2(P): use log2_P_lb when r - d <= 0, log2_P_ub when r - d > 0
                if r - d <= 0:
                    pw = Decimal(exp3) * log2_3_ub + Decimal(r - d) * log2_P_lb
                else:
                    pw = Decimal(exp3) * log2_3_ub + Decimal(r - d) * dec_log2_ub(P_dec)
                tot = log2_cnt + min(weil_phi0_ub, pw)
                t_phi0.append(tot)
                ex = tot - log2_even_main_ub
                if ex > dom_excess:
                    dom_excess = ex
                    dom_d, dom_sU, dom_sW = d, sU, sW
                if d <= r - 1:
                    t_xi.append(log2_cnt)
                else:
                    t_xi.append(log2_cnt + min(weil_xi_ub, pw))

        log2_E_phi0_ub = dec_log2_sum_ub(t_phi0)
        log2_E_xi_ub = dec_log2_sum_ub(t_xi)

        ctx.rounding = ROUND_FLOOR
        G_exist_lb = log2_L_lb - log2_cp_ub - log2_E_phi0_ub / Decimal(2 * r)
        G_99_lb = G_exist_lb - dec_log2_ub(Decimal(100)) / Decimal(2 * r)
        G_xi_lb = (dec_log2_lb(Decimal("0.55")) + log2_L_lb) - log2_cp_ub - (log2_E_xi_ub + dec_log2_ub(Decimal(6))) / Decimal(2 * r)
        G_exist_Q_lb = dec_pow_lb(Decimal(2), G_exist_lb) / Decimal(10**15)
        G_99_Q_lb = dec_pow_lb(Decimal(2), G_99_lb) / Decimal(10**15)
        G_xi_Q_lb = dec_pow_lb(Decimal(2), G_xi_lb) / Decimal(10**15)
        G_ideal_Q_lb = dec_pow_lb(Decimal(2), G_ideal_lb) / Decimal(10**15)
        gap_bits = G_ideal_lb - G_exist_lb

        return {
            "G_exist_bits": float(G_exist_lb),
            "G_exist_Q": float(G_exist_Q_lb),
            "G_exist_Q_floor4": float(G_exist_Q_lb.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "G_99_bits": float(G_99_lb),
            "G_99_Q": float(G_99_Q_lb),
            "G_xi_bits": float(G_xi_lb),
            "G_xi_Q": float(G_xi_Q_lb),
            "G_ideal_bits": float(G_ideal_lb),
            "G_ideal_Q": float(G_ideal_Q_lb),
            "gap_bits": float(gap_bits),
            "dom_d": dom_d,
            "dom_sU": dom_sU,
            "dom_sW": dom_sW,
            "dom_excess": float(dom_excess),
        }


def audit_suite_f_multiquadrillion_gates() -> dict:
    raw = CERT_JSON_PATH.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    check(sha == EXPECTED_CERT_SHA256, f"K[s] certificate JSON SHA-256 mismatch: {sha}")
    rec = json.loads(raw.decode("utf-8"))

    # NC8: 139^18 overflows 2^128
    check((139 ** 18) > (1 << 128), "NC8 139^18 budget overflow check failed")

    max_diff_bits = 0.0
    max_pad_shift_bits = 0.0
    total_certs = 0
    rows = []
    for rg in rec["rungs"]:
        r = rg["r"]
        M = rg["M"]
        cl_val = el_val = None
        for bname in ("classical", "elementary"):
            bdata = rg["branches"][bname]
            certs = bdata["certs"]
            total_certs += len(certs)
            K_map = {c["s"]: Decimal(str(c["K_bits"])) for c in certs}
            py_gs = compute_secp256k1_gates_dec(r, M, K_map, K_pad_ub=Decimal(0))
            # Sensitivity audit: adding +1e-6 upward-rounding slack on every 6-decimal-place K_bits input
            py_gs_pad = compute_secp256k1_gates_dec(r, M, K_map, K_pad_ub=Decimal("1e-6"))
            max_pad_shift_bits = max(max_pad_shift_bits, abs(py_gs["G_exist_bits"] - py_gs_pad["G_exist_bits"]))
            for k in ("G_exist_bits", "G_99_bits", "G_xi_bits", "G_ideal_bits", "gap_bits"):
                diff = abs(py_gs[k] - bdata[k])
                max_diff_bits = max(max_diff_bits, diff)
                check(diff < 1e-5, f"Mismatch r={r} {bname} {k}: py={py_gs[k]} vs cert={bdata[k]}")
            if bname == "classical":
                cl_val = py_gs["G_exist_bits"]
            else:
                el_val = py_gs["G_exist_bits"]
            rows.append({
                "r": r,
                "M": M,
                "branch": bname,
                "G_exist_bits": round(py_gs["G_exist_bits"], 6),
                "G_exist_Q_floor4": py_gs["G_exist_Q_floor4"],
                "G_exist_Q_nearest4": round(py_gs["G_exist_Q"], 4),
                "G_exist_Q_padded_1e6_floor4": py_gs_pad["G_exist_Q_floor4"],
                "G_99_Q": round(py_gs["G_99_Q"], 4),
                "G_xi_Q": round(py_gs["G_xi_Q"], 4),
                "G_ideal_Q": round(py_gs["G_ideal_Q"], 4),
                "gap_bits": round(py_gs["gap_bits"], 6),
                "dom_d": py_gs["dom_d"],
                "dom_sU": py_gs["dom_sU"],
                "dom_sW": py_gs["dom_sW"],
                "dom_excess": round(py_gs["dom_excess"], 4),
            })
        check(cl_val is not None and el_val is not None and cl_val >= el_val - 1e-9, f"classical < elementary at r={r}")

    check(total_certs == 162, f"expected 162 K[s] certificates, found {total_certs}")
    return {
        "pass": True,
        "outward_rounded_decimal_digits": 50,
        "k_certificates_sha256": sha,
        "total_certs_audited": total_certs,
        "max_diff_bits_50digit_vs_stored_summary": max_diff_bits,
        "max_shift_bits_from_plus_1e6_K_pad": max_pad_shift_bits,
        "nc8_139_pow_18_overflow_caught": True,
        "rungs_summary": rows,
    }


def main() -> None:
    t0 = time.time()
    print("=== Paper XVI Deterministic Pure-Python Verifier (50-Digit Outward Decimal) ===")
    sa = audit_suite_a_zero_param()
    b = sa["best_secp256k1_certified"]
    print(f"  [PASS] Suite A (Zero-Param Binary, N_bins=8000): S4/L^3<={b['S4_over_L3_ub']}, G(phi0)>={b['G_phi0_millions_lb']}M, G(f_xi)>={b['G_xi_millions_lb']}M")
    sb = audit_suite_b_antipodal_and_waterfill()
    print(f"  [PASS] Suite B (Antipodal GBL & Water-Fill): max_active_gain={sb['max_active_waterfill_gain_over_uniform']}x, NC1/NC2 caught")
    sc = audit_suite_c_dual_fourier_bl()
    print(f"  [PASS] Suite C (Dual-Fourier BL): max_chord_pad={sc['max_chord_gap_ratio']}, min(r*c_i)={sc['min_r_times_c_i']}")
    sd = audit_suite_d_duality_and_orbits()
    print(f"  [PASS] Suite D (Primal-Dual Duality & Orbits): {sd['exact_rational_A4_Astar4_duality_checked']} exact A4<->A*4 checks, err=0")
    se = audit_suite_e_fiber_collar_ladder()
    print(f"  [PASS] Suite E (Fiber Tower & Geometric Ladder): min_nonfund={se['nonfundamental_min_norm2_Astar4_5']}, t0=0&h + 20k/20k ladder")
    sf = audit_suite_f_multiquadrillion_gates()
    print(f"  [PASS] Suite F (162 K[s] Certs, 50-digit Decimal): max_diff={sf['max_diff_bits_50digit_vs_stored_summary']:.2e}b, +1e-6 pad shift={sf['max_shift_bits_from_plus_1e6_K_pad']:.2e}b")
    for row in sf["rungs_summary"]:
        print(f"    r={row['r']} M={row['M']:3d} {row['branch']:10s}: G_exist_floor={row['G_exist_Q_floor4']:7.4f}Q (pad={row['G_exist_Q_padded_1e6_floor4']:7.4f}Q, 2^{row['G_exist_bits']:.5f}, gap={row['gap_bits']:.5f}b, dom={row['dom_excess']:+.2f}b)")

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "paper": "Paper XVI: Log-Free Binary Schatten Bounds, Antipodal Brascamp-Lieb Symmetrization, Dual-Fourier Cube Slicing, and Concrete Multi-Quadrillion Depth-2 Threshold Lower Bounds on secp256k1",
        "status": "PASS",
        "failures": 0,
        "elapsed_sec": elapsed,
        "suite_a_zero_param_binary": sa,
        "suite_b_antipodal_waterfill": sb,
        "suite_c_dual_fourier_bl": sc,
        "suite_d_duality_orbits": sd,
        "suite_e_fiber_collar_ladder": se,
        "suite_f_multiquadrillion_gates": sf,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PAPER XVI VERIFIER PASS ({elapsed}s) -> {RECEIPT_PATH.name} ===")


if __name__ == "__main__":
    main()
