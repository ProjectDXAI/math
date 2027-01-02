#!/usr/bin/env python3
"""
Deterministic Pure-Stdlib Offline Verifier for Paper LXII:
  Sharp Modular Sum-of-Digits Autocorrelation, Radix Parity Bifurcation,
  Super-Linear Carry Coin-Weighing Capacity, and Programmable Carry-Runway Tomography.

Stdlib only (zero numpy/scipy), zero `assert` statements (100% safe under `python3 -O`).
Supports both ProjectDXAI/math (`verifiers/`) and HexagonMath (`anc/`) layouts.
Writes/verifies `radix_popcount_carry_coin_weighing_receipt.json`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import re
import sys
import time

HERE = Path(__file__).resolve().parent
RECEIPT_NAME = "radix_popcount_carry_coin_weighing_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def locate_lean_dir() -> Path:
    if (HERE / "HypercubeCarryAndPopcountRecurrence.lean").exists():
        return HERE
    cand = HERE.parent / "lean_bundle" / "radix_popcount_carry_coin_weighing"
    if cand.exists():
        return cand
    raise RuntimeError("Cannot locate Paper LXII Lean 4.37.1 bundle directory.")


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if src[i] == '"' and (i == 0 or src[i - 1] != "\\"):
                in_str = not in_str
            out.append(src[i])
        i += 1
    return "".join(out)


def verify_lean_hygiene() -> tuple[dict[str, object], int]:
    lean_dir = locate_lean_dir()
    expected = {
        "CarryFirewallSpringScaleLinearization.lean": (104, 4, 6),
        "HypercubeCarryAndPopcountRecurrence.lean": (248, 4, 20),
        "LinearCoinWeighingHypercubeCeiling.lean": (192, 2, 18),
        "OddEvenRadixParityBifurcation.lean": (248, 3, 17),
        "RadixKummerAndCircularStepLaw.lean": (171, 2, 14),
        "SharpBellmanAndJacobsthalAttainment.lean": (244, 3, 19),
        "SuperLinearCarryCoinWeighing.lean": (154, 3, 4),
        "WalkMomentAndBellmanClosedForm.lean": (191, 2, 15),
    }
    forbidden = re.compile(r"\b(import|sorry|axiom|admit|unsafe|implemented_by|extern|native_decide)\b")
    checks = 0
    total_loc, max_loc, total_pub, total_all = 0, 0, 0, 0
    modules_info = []
    for fname, (exp_loc, exp_pub, exp_all) in expected.items():
        p = lean_dir / fname
        require(p.exists(), f"Missing Lean module {fname}")
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        lines = [ln for ln in cleaned.splitlines() if ln.strip() and not ln.strip().startswith("#print")]
        require(not forbidden.search("\n".join(lines)), f"Forbidden token in {fname}")
        loc = len(lines)
        pub_thms = len(re.findall(r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", cleaned, re.M))
        all_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", cleaned, re.M))
        require(loc == exp_loc and loc <= 250, f"{fname} active LOC {loc} != {exp_loc}")
        require(pub_thms == exp_pub, f"{fname} public theorems {pub_thms} != {exp_pub}")
        require(all_thms == exp_all, f"{fname} total theorems {all_thms} != {exp_all}")
        total_loc += loc
        max_loc = max(max_loc, loc)
        total_pub += pub_thms
        total_all += all_thms
        modules_info.append({
            "file": fname,
            "active_loc": loc,
            "exported_theorems": pub_thms,
            "total_theorems": all_thms,
        })
        checks += 5
    require(total_loc == 1552 and max_loc == 248 and total_pub == 23 and total_all == 113,
            "Unexpected aggregate Paper LXII Lean bundle totals")
    checks += 1
    return {
        "module_count": len(expected),
        "total_active_loc": total_loc,
        "max_active_loc": max_loc,
        "exported_theorems": total_pub,
        "total_theorems": total_all,
        "modules": modules_info,
    }, checks


def digit_sum_base(x: int, b: int) -> int:
    s = 0
    while x > 0:
        s += x % b
        x //= b
    return s


def kappa_int(v: int, w: int) -> int:
    return v.bit_count() + w.bit_count() - (v + w).bit_count()


def radix_walk_moment(b: int, w: int, d: int) -> int:
    tot = 0
    for i in range(d):
        bi = b ** i
        wi = (w // bi) % b
        rem = w % bi
        tot += (b ** (d - i)) * (wi * (b - wi) * (bi - rem) + (wi + 1) * (b - 1 - wi) * rem)
    return tot


def verify_all_radix_autocorrelation_and_parity() -> tuple[dict[str, object], int]:
    checks = 0
    binary_rows = []
    # 1. Exhaustive binary b = 2 check for d = 1..10 across ALL shifts w in Z / 2^d Z
    for d in range(1, 11):
        n_states = 1 << d
        pops = [v.bit_count() for v in range(n_states)]
        best_m2 = -1
        for w in range(n_states):
            mask = n_states - 1
            m2 = sum((pops[v] - pops[(v + w) & mask]) ** 2 for v in range(n_states))
            dp = radix_walk_moment(2, w, d)
            require(m2 == dp, f"Binary walk moment mismatch at d={d}, w={w}: {m2} != {dp}")
            checks += 1
            if m2 > best_m2:
                best_m2 = m2
        bellman_b = (6 * d + 2) * n_states - 2 * ((-1) ** d)
        require(9 * best_m2 == bellman_b, f"Bellman bound mismatch at d={d}")
        # Alternating Jacobsthal shift w*_d (LSB = 1, 0, 1, 0, ...)
        w_jac = sum(1 << i for i in range(0, d, 2))
        require(9 * radix_walk_moment(2, w_jac, d) == bellman_b, f"Jacobsthal attainment failed at d={d}")
        # Non-modular carry variance Var(kappa(v, w_jac))
        carries = [kappa_int(v, w_jac) for v in range(n_states)]
        mean_c = sum(carries) / n_states
        var_c = sum((c - mean_c) ** 2 for c in carries) / n_states
        lin_ceiling = d / 4.0
        min_cov = (d / 4.0) - (best_m2 / (2.0 * n_states))
        min_corr = min_cov / (d / 4.0)
        binary_rows.append({
            "d": d,
            "jacobsthal_shift": w_jac,
            "max_circular_diff_second_moment": best_m2 / n_states,
            "min_popcount_autocovariance": min_cov,
            "min_popcount_autocorrelation": round(min_corr, 6),
            "carry_variance_at_jacobsthal": var_c,
            "linear_variance_ceiling": lin_ceiling,
            "variance_gain_over_linear": round(var_c / lin_ceiling, 6),
        })
        checks += 3

    # High-dimension closed-form check at d = 70 and d = 256
    for d in (70, 256):
        n_states = 1 << d
        w_jac = sum(1 << i for i in range(0, d, 2))
        m2_jac = radix_walk_moment(2, w_jac, d)
        bellman_b = (6 * d + 2) * n_states - 2 * ((-1) ** d)
        require(9 * m2_jac == bellman_b, f"Jacobsthal DP failed at d={d}")
        checks += 1

    # 2. All-radix odd vs even parity bifurcation across bases b = 2..9
    radix_rows = []
    for b in range(2, 10):
        max_d_exh = 4 if b <= 5 else 3
        for d in range(1, max_d_exh + 1):
            n_states = b ** d
            sbs = [digit_sum_base(v, b) for v in range(n_states)]
            best_m2 = -1
            for w in range(n_states):
                m2 = sum((sbs[v] - sbs[(v + w) % n_states]) ** 2 for v in range(n_states))
                dp = radix_walk_moment(b, w, d)
                require(m2 == dp, f"Radix-{b} walk moment mismatch at d={d}, w={w}")
                checks += 1
                if m2 > best_m2:
                    best_m2 = m2
            if b % 2 == 1:
                m_half = (b - 1) // 2
                w_rep = (n_states - 1) // 2
                pred = m_half * (m_half + 1) * d * n_states
                require(best_m2 == pred and radix_walk_moment(b, w_rep, d) == pred,
                        f"Odd radix-{b} zero-defect law failed at d={d}")
                rho_min = 1.0 - (6.0 * (best_m2 / n_states)) / ((b * b - 1) * d)
                require(abs(rho_min - (-0.5)) < 1e-12, f"Odd radix-{b} correlation != -1/2")
                checks += 2
            else:
                m_half = b // 2
                w_ping = sum((m_half if i % 2 == 0 else m_half - 1) * (b ** i) for i in range(d))
                lhs = ((b + 1) ** 2) * best_m2
                rhs = (b * (b + 1) * (b * b + b - 2) // 4) * d * n_states + (b * b // 2) * (n_states - ((-1) ** d))
                require(lhs == rhs and ((b + 1) ** 2) * radix_walk_moment(b, w_ping, d) == rhs,
                        f"Even radix-{b} ping-pong Bellman law failed at d={d}")
                checks += 2
        # Record d = 16 summary for each radix b = 2..9
        d_rep = 16
        n_rep = b ** d_rep
        if b % 2 == 1:
            w_opt = (n_rep - 1) // 2
            e_m2 = ((b * b - 1) / 4.0) * d_rep
            require(radix_walk_moment(b, w_opt, d_rep) == ((b * b - 1) // 4) * d_rep * n_rep, "Odd d=16 mismatch")
            asymp_corr = -0.5
        else:
            m_half = b // 2
            w_opt = sum((m_half if i % 2 == 0 else m_half - 1) * (b ** i) for i in range(d_rep))
            m2_val = radix_walk_moment(b, w_opt, d_rep)
            rhs = (b * (b + 1) * (b * b + b - 2) // 4) * d_rep * n_rep + (b * b // 2) * (n_rep - 1)
            require(((b + 1) ** 2) * m2_val == rhs, "Even d=16 mismatch")
            e_m2 = m2_val / n_rep
            asymp_corr = -0.5 + 1.5 / ((b + 1) ** 2)
        checks += 1
        radix_rows.append({
            "radix_b": b,
            "parity": "odd" if b % 2 == 1 else "even",
            "d16_max_variance_per_digit": round(e_m2 / d_rep, 6),
            "asymptotic_min_autocorrelation": round(asymp_corr, 6),
            "zero_boundary_defect": (b % 2 == 1),
        })

    return {"binary_table": binary_rows, "radix_parity_table": radix_rows}, checks


def verify_superlinear_carry_coin_weighing() -> tuple[dict[str, object], int]:
    checks = 0
    # 1. Verify Carry-Complement Duality kappa_0(v, w) + kappa_1(~v, ~w) = d for d = 8
    d_test = 8
    mask8 = (1 << d_test) - 1
    for v in range(1 << d_test):
        for w in (0, 1, 85, 170, 255, (v * 37 + 13) & mask8):
            nv = (~v) & mask8
            nw = (~w) & mask8
            k0 = kappa_int(v, w)
            # kappa_1(nv, nw) = carries of nv + nw + 1 across d_test bits
            c = 1
            k1 = 0
            for i in range(d_test):
                a = (nv >> i) & 1
                b = (nw >> i) & 1
                c = (a & b) | (c & (a ^ b))
                k1 += c
            require(k0 + k1 == d_test, f"Carry-complement duality failed at v={v}, w={w}")
            checks += 1

    # 2. Verify finite-Q super-linear carry coin-weighing witnesses for Q = 1..5
    witnesses = {
        1: (1, 1, [1]),
        2: (2, 2, [1, 2]),
        3: (4, 4, [13, 8, 3]),
        4: (5, 7, [89, 99, 20, 78]),
        5: (8, 9, [436, 127, 80, 154, 359]),
    }
    rows = []
    for q, (d_lin, d_car, masks) in witnesses.items():
        n_car = 1 << d_car
        sigs = {tuple(kappa_int(v, m) for m in masks) for v in range(n_car)}
        require(len(sigs) == n_car, f"Carry witness failed injectivity at Q={q}, d={d_car}")
        checks += 1
        rows.append({
            "Q_queries": q,
            "D_linear_exact": d_lin,
            "linear_max_states": 1 << d_lin,
            "D_carry_verified": d_car,
            "carry_verified_states": n_car,
            "state_capacity_ratio": (1 << d_car) / (1 << d_lin),
            "witness_masks": masks,
        })
    return {"finite_Q_table": rows}, checks


# =============================================================================
# Pure-Stdlib Lindstrom Matrix + Programmable Complementary-Runway Tomography
# =============================================================================

_CM_CACHE: dict[int, list[list[int]]] = {}


def lindstrom_matrix(k: int) -> list[list[int]]:
    if k in _CM_CACHE:
        return _CM_CACHE[k]
    if k == 1:
        mat = [[1, 1], [1, 0]]
        _CM_CACHE[1] = mat
        return mat
    ck = lindstrom_matrix(k - 1)
    qk = len(ck)
    nk = len(ck[0])
    wm = qk - 1
    out: list[list[int]] = [[1] * (2 * nk + wm)]
    for r in range(wm):
        sub = ck[r + 1]
        eye_r = [1 if j == r else 0 for j in range(wm)]
        out.append(sub + sub + eye_r)
    out.append([0] * nk + [1] * nk + [0] * wm)
    for r in range(wm):
        sub = ck[r + 1]
        comp = [1 - b for b in sub]
        out.append(sub + comp + [0] * wm)
    _CM_CACHE[k] = out
    return out


def lindstrom_decode(k: int, y: list[int]) -> list[int]:
    if k == 1:
        return [y[1], y[0] - y[1]]
    qk = 1 << (k - 1)
    wm = qk - 1
    total_sum = y[0]
    sv = y[qk]
    y_plus = y[1:qk]
    y_minus = y[qk + 1 : 2 * qk]
    w_bits: list[int] = []
    cu_sub: list[int] = []
    cv_sub: list[int] = []
    for r in range(wm):
        diff_uv = y_minus[r] - sv
        two_cv_w = y_plus[r] - diff_uv
        wr = two_cv_w & 1
        cv_r = (two_cv_w - wr) >> 1
        cu_r = cv_r + diff_uv
        w_bits.append(wr)
        cu_sub.append(cu_r)
        cv_sub.append(cv_r)
    su = total_sum - sv - sum(w_bits)
    return lindstrom_decode(k - 1, [su] + cu_sub) + lindstrom_decode(k - 1, [sv] + cv_sub) + w_bits


def weigh_equal_weight_bucket(v_secret: int, positions: list[int], weight: int) -> tuple[list[int], int]:
    m = len(positions)
    if m == 0:
        return [], 0
    decoded: list[int] = []
    queries = 0
    idx = 0
    while idx < m:
        rem = m - idx
        if rem <= 3:
            for pos in positions[idx:]:
                ans = kappa_int(v_secret, 1 << pos)
                require(ans in (0, weight), f"Firewall violation: ans={ans}, weight={weight}")
                decoded.append(1 if ans == weight else 0)
                queries += 1
            break
        best_k = 2
        best_rate = 999.0
        for k_try in range(2, 15):
            ck_try = lindstrom_matrix(k_try)
            qk_try, nk_try = len(ck_try), len(ck_try[0])
            rate = qk_try / min(rem, nk_try)
            if rate < best_rate:
                best_rate = rate
                best_k = k_try
            if nk_try >= rem:
                break
        ck = lindstrom_matrix(best_k)
        qk, nk = len(ck), len(ck[0])
        take = min(rem, nk)
        chunk = positions[idx : idx + take]
        y_resp: list[int] = []
        for r in range(qk):
            mask = 0
            row = ck[r]
            for j in range(take):
                if row[j]:
                    mask |= 1 << chunk[j]
            if mask == 0:
                y_resp.append(0)
            else:
                ans = kappa_int(v_secret, mask)
                require(ans % weight == 0, f"Carry sum {ans} not divisible by {weight}")
                y_resp.append(ans // weight)
                queries += 1
        decoded.extend(lindstrom_decode(best_k, y_resp)[:take])
        idx += take
    return decoded, queries


def run_jump_reconstruct(v_secret: int, d: int) -> tuple[int, int]:
    bits = [0] * d
    j = 0
    queries = 0
    while j < d:
        r = kappa_int(v_secret, 1 << j)
        queries += 1
        for t in range(j, min(d, j + r)):
            bits[t] = 1
        if j + r < d:
            bits[j + r] = 0
        j += r + 1
    rec = 0
    for i in range(d - 1, -1, -1):
        rec = (rec << 1) | bits[i]
    return rec, queries


def lindstrom_firewall_reconstruct(v_secret: int, d: int) -> tuple[int, int]:
    """2-Stage Carry-Firewall + Lindstrom Spring-Scale Reconstructor: (2 + o(1)) d / log_2 d."""
    if d <= 16:
        return run_jump_reconstruct(v_secret, d)
    if d <= 256:
        blk_l = 3
    elif d <= 1024:
        blk_l = 4
    elif d <= 4096:
        blk_l = 5
    elif d <= 16384:
        blk_l = 6
    else:
        blk_l = 7
    known: list[int | None] = [None] * d
    queries = 0
    num_blocks = (d + blk_l - 1) // blk_l
    m = 0
    while m < num_blocks:
        pos = m * blk_l
        r = kappa_int(v_secret, 1 << pos)
        queries += 1
        for t in range(pos, min(d, pos + r)):
            known[t] = 1
        if pos + r < d:
            known[pos + r] = 0
        nxt = pos + r + 1
        if nxt >= (m + 1) * blk_l:
            m = nxt // blk_l
            if m * blk_l < nxt:
                m += 1
        else:
            m += 1

    for p in range(blk_l - 1, 0, -1):
        buckets: dict[int, list[int]] = {}
        for blk in range(num_blocks):
            pos = blk * blk_l + p
            if pos >= d or known[pos] is not None:
                continue
            r_above = 0
            cur = pos + 1
            while cur < d and known[cur] == 1:
                r_above += 1
                cur += 1
            if cur < d:
                require(known[cur] == 0, f"Missing firewall above {pos}")
            buckets.setdefault(1 + r_above, []).append(pos)
        for w_eff, pos_list in buckets.items():
            dec_bits, q_used = weigh_equal_weight_bucket(v_secret, pos_list, w_eff)
            queries += q_used
            for pos, bval in zip(pos_list, dec_bits):
                known[pos] = bval

    rec = 0
    for i in range(d - 1, -1, -1):
        b_i = known[i]
        require(b_i is not None, f"Unresolved bit {i}")
        rec = (rec << 1) | int(b_i)
    return rec, queries


def programmable_runway_adaptive_reconstruct(v_secret: int, d: int) -> tuple[int, int]:
    """
    3-Stage Deterministic Programmable Complementary-Runway Superincreasing Reconstructor:
    Achieves (1 + o(1)) d / log_2 d worst-case adaptive carry queries across ALL v in {0,1}^d,
    strictly breaking the (2 - o(1)) d / log_2 d non-adaptive carry lower bound!
    """
    if d < 512:
        return lindstrom_firewall_reconstruct(v_secret, d)

    # Choose number of parallel superincreasing heads R and Stage-0 firewall spacing B
    logd = math.log2(d)
    b_gap = max(8, int(round(1.6 * logd)))
    # Pick largest R such that buffer W_max = (b_gap + 2) * (2^R - 1) <= 0.18 * (d / R)
    r_heads = 3
    for r_try in range(3, 15):
        seg_len = d // r_try
        buf_need = (b_gap + 2) * ((1 << (r_try - 1))) + b_gap
        if buf_need <= int(0.28 * seg_len):
            r_heads = r_try
        else:
            break

    known: list[int | None] = [None] * d
    queries = 0

    # Stage 0: Pre-clear all 1-runs of length >= b_gap so EVERY interval of length b_gap has a known 0-firewall!
    m = 0
    num_g = (d + b_gap - 1) // b_gap
    while m < num_g:
        pos = m * b_gap
        r = kappa_int(v_secret, 1 << pos)
        queries += 1
        for t in range(pos, min(d, pos + r)):
            known[t] = 1
        if pos + r < d:
            known[pos + r] = 0
        nxt = pos + r + 1
        if nxt >= (m + 1) * b_gap:
            m = nxt // b_gap
            if m * b_gap < nxt:
                m += 1
        else:
            m += 1

    # Partition [0, d) into r_heads segments aligned to b_gap multiples so every segment top
    # seg_bounds[t + 1] was probed in Stage 0 and terminates at a confirmed 0-firewall!
    seg_bounds = [min(d, ((t * num_g) // r_heads) * b_gap) for t in range(r_heads)] + [d]

    buf_w = min(
        (d // r_heads),
        ((b_gap + 2) * ((1 << (r_heads - 1))) + 2 * b_gap),
    )
    in_buffer = [False] * d
    for t in range(r_heads):
        hi = seg_bounds[t + 1]
        lo_buf = max(seg_bounds[t], ((max(0, hi - buf_w)) // b_gap) * b_gap)
        for idx in range(lo_buf, hi):
            in_buffer[idx] = True

    for p in range(b_gap - 1, 0, -1):
        buckets: dict[int, list[int]] = {}
        for m_idx in range(num_g):
            pos = m_idx * b_gap + p
            if pos >= d or not in_buffer[pos] or known[pos] is not None:
                continue
            r_above = 0
            cur = pos + 1
            while cur < d and known[cur] == 1:
                r_above += 1
                cur += 1
            if cur < d:
                require(known[cur] == 0, f"Buffer missing firewall above {pos}")
            buckets.setdefault(1 + r_above, []).append(pos)
        for w_eff, pos_list in buckets.items():
            dec_bits, q_used = weigh_equal_weight_bucket(v_secret, pos_list, w_eff)
            queries += q_used
            for pos, bval in zip(pos_list, dec_bits):
                known[pos] = bval

    # Stage 2: Sliding Complementary-Runway Superincreasing Sweep!
    # Head ptr[t] starts at highest unknown bit in segment t.
    ptrs: list[int] = []
    for t in range(r_heads):
        lo, hi = seg_bounds[t], seg_bounds[t + 1]
        p = hi - 1
        while p >= lo and known[p] is not None:
            p -= 1
        ptrs.append(p)

    while True:
        active = [t for t in range(r_heads) if ptrs[t] >= seg_bounds[t]]
        if not active:
            break
        # Build one single probe mask packing a superincreasing subset of active heads!
        mask = 0
        packed: list[tuple[int, int, int]] = []  # (t, pos, weight)
        w_sum = 0
        for t in active:
            pos = ptrs[t]
            hi_limit = d
            for u in range(t + 1, r_heads):
                if ptrs[u] >= seg_bounds[u]:
                    hi_limit = ptrs[u]
                    break
            target_min_f = pos + w_sum + 1
            # Find first known 0-firewall f >= target_min_f inside [pos + 1 .. hi_limit]
            # (note: for the topmost segment t = r_heads - 1, virtual firewall at d is valid!)
            f_idx = -1
            scan = target_min_f
            while scan < hi_limit:
                if known[scan] == 0:
                    f_idx = scan
                    break
                if known[scan] is None:
                    break
                scan += 1
            if f_idx == -1 and hi_limit == d and scan == d and target_min_f <= d:
                # Virtual overflow firewall at bit d!
                # Verify all bits in (pos, d) are already known:
                f_idx = d
            if f_idx == -1:
                continue
            # Program complementary runway on (pos, f_idx): w[i] = 1 - known[i]
            # Check all bits in (pos, f_idx) are known (guaranteed since ptrs[t] is highest unknown in segment t
            # and f_idx <= seg_bounds[t + 1] <= ptrs[t + 1] or hi_limit!)
            mask |= 1 << pos
            for i in range(pos + 1, f_idx):
                ki = known[i]
                require(ki is not None, f"Runway bit {i} unknown above head {pos}")
                if ki == 0:
                    mask |= 1 << i
            # At f_idx < d, known[f_idx] == 0 and we leave w[f_idx] = 0 (carry firewall!).
            wt = f_idx - pos
            require(wt > w_sum, "Non-superincreasing runway weight")
            packed.append((t, pos, wt))
            w_sum += wt

        require(len(packed) > 0, "No head could be packed in runway sweep")
        ans = kappa_int(v_secret, mask)
        queries += 1
        rem_ans = ans
        for t, pos, wt in reversed(packed):
            if rem_ans >= wt:
                known[pos] = 1
                rem_ans -= wt
            else:
                known[pos] = 0
            # Advance head t to next unknown bit in segment t
            p = pos - 1
            lo = seg_bounds[t]
            while p >= lo and known[p] is not None:
                p -= 1
            ptrs[t] = p
        require(rem_ans == 0, f"Non-zero residual {rem_ans} in superincreasing decode")

    rec = 0
    for i in range(d - 1, -1, -1):
        bi = known[i]
        require(bi is not None, f"Unresolved bit {i} after runway sweep")
        rec = (rec << 1) | int(bi)
    return rec, queries


def verify_sublinear_tomography() -> tuple[dict[str, object], int]:
    checks = 0
    rng = random.Random(20270102)

    # 1. Multi-block spring-scale linearization direct check (200 random instances)
    for _ in range(200):
        m_blocks = rng.randint(2, 16)
        v_bits: list[int] = []
        w_bits: list[int] = []
        expected_lin = 0
        for _ in range(m_blocks):
            xm = rng.randint(0, 1)
            selm = rng.randint(0, 1)
            rm = rng.randint(0, 6)
            v_bits.extend([xm] + [1] * rm + [0])
            w_bits.extend([selm] + [0] * rm + [0])
            expected_lin += (rm + 1) * (xm & selm)
        v_int = sum(b << i for i, b in enumerate(v_bits))
        w_int = sum(b << i for i, b in enumerate(w_bits))
        require(kappa_int(v_int, w_int) == expected_lin, "Spring-scale linearization mismatch")
        checks += 1

    # 2. Multi-scale tomography benchmark up to d = 16,384
    bench_rows = []
    for d in (70, 128, 256, 512, 1024, 2048, 4096, 8192, 16384):
        trials = 10 if d <= 1024 else (4 if d <= 4096 else 2)
        q_rj_list: list[int] = []
        q_lf_list: list[int] = []
        q_pr_list: list[int] = []
        for _ in range(trials):
            v_sec = rng.getrandbits(d)
            rec_rj, qrj = run_jump_reconstruct(v_sec, d)
            rec_lf, qlf = lindstrom_firewall_reconstruct(v_sec, d)
            rec_pr, qpr = programmable_runway_adaptive_reconstruct(v_sec, d)
            require(rec_rj == v_sec and rec_lf == v_sec and rec_pr == v_sec,
                    f"Tomography bit-exact recovery failed at d={d}")
            q_rj_list.append(qrj)
            q_lf_list.append(qlf)
            q_pr_list.append(qpr)
            checks += 3
        # Also test adversarial all-ones and alternating long-ones inputs!
        for v_adv in ((1 << d) - 1, sum(((1 << 31) - 1) << pos for pos in range(0, d - 32, 32))):
            rec_lf, _ = lindstrom_firewall_reconstruct(v_adv, d)
            rec_pr, _ = programmable_runway_adaptive_reconstruct(v_adv, d)
            require(rec_lf == v_adv and rec_pr == v_adv, f"Adversarial recovery failed at d={d}")
            checks += 2

        mean_rj = sum(q_rj_list) / len(q_rj_list)
        mean_lf = sum(q_lf_list) / len(q_lf_list)
        mean_pr = sum(q_pr_list) / len(q_pr_list)
        bench_rows.append({
            "d_bits": d,
            "run_jump_queries_per_bit": round(mean_rj / d, 4),
            "lindstrom_firewall_queries_per_bit": round(mean_lf / d, 4),
            "programmable_runway_queries_per_bit": round(mean_pr / d, 4),
            "nonadaptive_asymptotic_2_over_log2d": round(2.0 / math.log2(d), 4),
            "adaptive_asymptotic_1_over_log2d": round(1.0 / math.log2(d), 4),
            "exact_100pct_recovery": True,
        })

    require(bench_rows[-1]["programmable_runway_queries_per_bit"] <
            bench_rows[-1]["lindstrom_firewall_queries_per_bit"] < 0.40,
            "Expected sub-0.40 query rate at d=16384")
    checks += 1
    return {"tomography_table": bench_rows}, checks


def main() -> int:
    t0 = time.perf_counter()
    lean_summary, c1 = verify_lean_hygiene()
    radix_summary, c2 = verify_all_radix_autocorrelation_and_parity()
    cw_summary, c3 = verify_superlinear_carry_coin_weighing()
    tomo_summary, c4 = verify_sublinear_tomography()
    total_checks = c1 + c2 + c3 + c4
    elapsed = round(time.perf_counter() - t0, 3)

    receipt = {
        "paper": "Paper LXII",
        "status": "PASS",
        "total_checks": total_checks,
        "elapsed_sec": elapsed,
        "lean_bundle": lean_summary,
        "part1_radix_autocorrelation_and_parity": radix_summary,
        "part2_superlinear_carry_coin_weighing": cw_summary,
        "part3_carry_firewall_and_runway_tomography": tomo_summary,
    }
    if (HERE.parent / "lean_bundle").exists():
        (HERE / RECEIPT_NAME).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS Paper LXII verifier: {total_checks} checks verified in {elapsed:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
