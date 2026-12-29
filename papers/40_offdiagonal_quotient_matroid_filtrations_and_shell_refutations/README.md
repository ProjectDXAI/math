# Paper XL: All-r Off-Diagonal Quotient-Matroid Filtration Closure, Complete Mode-0 Blocking Bounds, and Exact Single-Block Shell Refutations

- **Manuscript:** [`main.tex`](main.tex) | [`main.pdf`](main.pdf) | [`references.bib`](references.bib) | [hexagon:2612.10743](https://hexagonmath.org/abs/2612.10743)
- **Lean 4.37.1 Formalization:** [`../../lean_bundle/offdiagonal_quotient_matroid_filtrations/`](../../lean_bundle/offdiagonal_quotient_matroid_filtrations/) (`24` modular leaf modules, `3,371` active LOC, max `223 <= 250` active LOC per leaf, `18` exported empty-axiom `[]` theorems verified across four independent kernels)
- **Standalone Verifiers:**
  - `python3 -O verifiers/verify_offdiagonal_quotient_matroid_filtrations.py`
  - `python3 -O verifiers/verify_offdiagonal_matroid_4kernel.py`

## Main Results

1. **Complete Unconditional All-$r$ Off-Diagonal Filtration Closure (Section 2, Lean Theorems 1--8):** Permanently resolves Open Problem 6.4(2) of Paper XXV (`hexagon:2612.10305`) for every $r \ge 1$ and every admissible off-diagonal tuple via tail-deficit symmetry reduction, universal $-r_U/2$ $m$-slope elimination, three-case $q_2$-clamp $u_0$-reduction, and exact $K_{\mathrm{ac}}$-invariant zero-$d_U^2$ super-diagonal lifting.
2. **Complete Mode-0 ($w_2 = 0, \gamma \le 5 X_Z$) Blocking Closure and $\gamma = 6 X_Z$ Sharpness (Section 3, Lean Theorems 9--14):** Proves unrestricted all-$s$ Edmonds closure ($3t \ge 2s - h_F$), exact necessity of $P_{1,Ac}$ ($r = 10{,}000$), universal zero-AM-GM closure of $100\%$ of $s \in [h_F, 2 h_F]$ across all $\gamma \ge 0$, sharp $6 X_Z$ closures, $100\%$ gap-free Mode-0 closure for $\gamma \le 5 X_Z$, and an exact sharpness witness at $\gamma = 6 X_Z, h_F = X_Z$.
3. **High-$\gamma$ Cubic-56 Law and Exact Single-Block Shell Refutations (Section 4, Lean Theorems 15--18):** Proves $56 B^3 \le 9 h_Z (B + W_{\mathrm{diff}})^2$ and $u + (d^* + 2 d_B + X_Z + 2\gamma + W_{\mathrm{diff}}) \le M_0$, plus three exact integer counterexamples refuting the reduced four-bound system ($r = 10^5$), the shell-free six-bound single-block system $\{P_1, \dots, P_6\}$ ($r = 10^6$), and an explicit unrelaxed $30$-shell vector ($k = 2..30, r = 10^6$).
