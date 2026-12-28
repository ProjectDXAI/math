# Paper XXXIX: Dependency Reduction, Bad-Characteristic Coadjoint Stalk Vanishing, Zero-Axiom Lean 4 Cores, and Exact Companion Certificates for `liuxiv:2612.0205`

**Author:** T.J. Barton (DX Research Group) · December 2026 · (`math.NT, math.RT, math.AG, cs.LO, cs.SC`)

## Summary & Explicit Credit

All credit for *Global Langlands functoriality over function fields* (`liuxiv:2612.0205v1`, 2,596 pages, posted 28 December 2026) belongs to Jihao Liu and the cited upstream works (`V. Lafforgue 2018`, `AGKRRV`, `Gaitsgory-Raskin arXiv:2508.02237v1`, `Bernstein-Lapid 2024`, `Lomeli arXiv:2610.23985v1`, and `Z. Hu hexagon:2611.00398/00399/00402`). Responding to the open invitation on `liuxiv:2612.0205v1` for verification, simplification, and formalization (without redistributing any copyrighted `liuxiv` PDFs or text), this companion package establishes:

1. **Internal DAG reachability and 301-page orphaned exploration cut (Section 2):** Verifies that `409` of `484` numbered theorems in `liuxiv:2612.0205v1` form an acyclic DAG supporting Main Theorem 2.1, while `75` theorems (`301` pages, Sections 41 to 45.11 after line 34 of p. 2278 through p. 2578) are unreachable exploration drafts once two convenience citations of Theorem 45.11 on pp. 2584 to 2585 of Theorem 45.13 are replaced by Theorem 39.5(1) and the off-level prefix tangent check.
2. **Replacing global full-support `OpenAI [158]` in Theorems 4.12 and 6.2 (Section 3):** Proves both everywhere-unramified (`U = X_0`, `p` not dividing `|W_G|`) global full-support steps without `[158]` or `Y' = Y` (`GR Conj. 1.3.10`): existence (`dim >= 1`) in genus `g >= 1` via Theorem 9.1 at `Sigma = empty` (`r^* phi_0` along `Bun_{D_0, y} -> Bun_{D_0}`, and independently via a reduced Gorenstein double `z(z - s) = eps a` + Theorem 18.3 depth-zero `Gan-Harris-Sawin` / `Keys` level removal), and multiplicity one (`dim = 1`) via `Gaitsgory-Raskin` `arXiv:2508.02237v1` Main Theorem `1.3.9(i)` (`Shv_Nilp(Bun_G) ≃ IndCoh_Nilp(Y')`) where Theorem 6.1 excursion separation forces `Z_rho <= Y'`.
3. **Unified bad-characteristic coadjoint closed-pair stalk vanishing (Section 4):** Proves a single conditional mixed-characteristic specialization-defect stalk vanishing theorem `T(P) = 0` separating the special-fiber coadjoint functional over `F_q_bar` from the char-0 dual representation `V` + `BZ`-isotypic retraction over `Q_l_bar` across the six irrational/non-square cut steps in `E_7/3, F_4/2, E_6/2, E_7/2, E_8/2, E_8/3`, tabulating the exact retained rational-orbit and arithmetic inputs at each site.
4. **Companion counterexamples, repairs, and exact certificates (Section 5):** Exhibits the untempered spherical generic `U_2` counterexample to local Theorem 5.5 of `Lomeli` (`arXiv:2610.23985v1`) and confirms `2612.0205v1`'s spherical tempered `V_1 = 0` usage; gives the elliptic-ruled-surface counterexample `X = P_C(O + O(-p))` to printed Corollary 11.2 (p. 44) of `liuxiv:2610.0001` (`arXiv:2610.35913v1`) and its lc amendment; provides a standalone 14-step exact rational contradiction (`-1308382833461355527 / 136457202431550 < 0` in `../../certificates/liuxiv_2611_0006_prop_9_21_certificate.json`) proving Proposition 9.21 of `liuxiv:2611.0006` across all `1,368` reconstructed singularity types (`1,396` integer variables); and supplies the `arXiv:2506.00553v3` (`Cor. 5.12(1)` + `Thm. 5.9`) replacement on p. 116 of `liuxiv:2611.0027`.
5. **Six-leaf zero-import, `[]`-axiom, 4-kernel Lean 4.37.1 formalization & `56,285`-check verifier (Section 6):** All 6 leaves (`<= 244` active lines each) pass `lean`, `leanchecker-paranoid`, `con-leche --verified`, and `nanoda_bin` with literal empty axiom footprint `[]`.

## Reproducibility

```bash
python3 -O verifiers/verify_global_langlands_function_fields_audit.py
python3 -O verifiers/verify_multikernel.py --filter global_langlands_function_fields_audit
```
