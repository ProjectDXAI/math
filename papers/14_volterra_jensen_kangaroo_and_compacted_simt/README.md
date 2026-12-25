# Paper XIV: Exact Volterra-Jensen Kangaroo Infimum, Diffusion-Mixing Jump Scaling, and Zero-Divergence 3-Pass Stream-Compacted SIMT GPU Solver

- **PDF:** [`main.pdf`](main.pdf)
- **LaTeX source:** [`main.tex`](main.tex)
- **Zero-import Lean 4.37.1 formalization:** [`../../lean_bundle/volterra_kangaroo_compacted_gpu/VolterraKangarooAndCompactedGPUCore.lean`](../../lean_bundle/volterra_kangaroo_compacted_gpu/VolterraKangarooAndCompactedGPUCore.lean) (`629` lines, `72` exported theorems, literal empty axiom footprint `[]`, 4-kernel verified)
- **Deterministic Python verifier:** [`../../verifiers/verify_volterra_kangaroo_and_compacted_gpu.py`](../../verifiers/verify_volterra_kangaroo_and_compacted_gpu.py) (writes [`../../verifiers/volterra_kangaroo_and_compacted_gpu_receipt.json`](../../verifiers/volterra_kangaroo_and_compacted_gpu_receipt.json))

## Summary

1. **Exact Global Volterra-Jensen Infimum:** Proves that every static and adaptive $m = 2$ parity negation Kangaroo schedule satisfies $K_{\mathrm{avg}} \ge \sqrt{3\pi/8} = 1.085401866\dots$, uniquely attained with zero edge penalty ($K_{\mathrm{avg}} = K_{\max} = \sqrt{3\pi/8}$, `-18.35%` vs. Dirac-Uniform and `-42.25%` vs. Uniform-Uniform) by $\alpha^\star = 1/3$, Dirac Tame at $r = 0$, and the non-monotonic $C^1$ solution of $f^\star(x) + \frac{3}{2}\int_0^{1-x} f^\star(x+s)f^\star(|x-s|)\,ds = 1$ ($f^\star(0) = 0.294103$, $f^\star(1) = 1.0$, $f'(0^+) = f'(1^-) = 3/2$, $f'(1/2) = -0.27135$, automatic mass $M = 2/3$).
2. **Diffusion-Mixing Jump Scaling Law:** Proves $W^2 \le (B\mu)^2 L$ for symmetric 1D negation walks, closing the discrete gap to `1.0973 ± 0.0094` on `4,000` paired trials and dropping live $W = 2^{38}$ edge-key $K_{\mathrm{core}}$ from `1.5325` down to `1.0816 ± 0.0559`.
3. **3-Pass Stream-Compacted Zero-Divergence CPU and SIMT GPU Engines:** Proves naive divergent 32-lane SIMT Zeta loses `+7.6%` to `+23.1%`, while 3-pass indirect stream compaction recovers `+25.6%` on a live 40-core Metal GPU (`56.84 Meff/s`, `0.8717x` vs. fused 1-choice and `0.9803x` vs. low-register split 1-choice before Volterra's $K_{\mathrm{core}}$ gain), verifying `896/896` live 256-bit `secp256k1` CPU keys (`W = 2^{34}, 2^{38}`), `128/128` live `W = 2^{46}` GPU keys (`0.7865x` to `0.8464x` wall, `-30.0%` to `-33.1%` DP RAM), and a live `W = 2^{50}` GPU solve in `2.632s`.
