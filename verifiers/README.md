# Deterministic Python Certificate Verifiers (`verifiers/`)

Every script in this folder uses explicit `RuntimeError` checks rather than `assert`, so `python3 -O` executes every check with zero disabled assertions.

| Script | Target Release | Verified Scope |
| :--- | :--- | :--- |
| [`run_all.py`](run_all.py) | Full repository | Runs all 21 zero-import Lean 4 modules and all 5 Python verifiers (`--python-only` or `--lean-only` optional) |
| [`verify_flagship_certificates.py`](verify_flagship_certificates.py) | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) | Symbolic $\mathbb{Z}$, $\mathbb{F} _ 2$ (`4,096` pairs), and $\mathbb{Z}/2^{64}\mathbb{Z}$ checks for 12-mul $\mathrm{Res} _ {3,3}$; Groebner Hilbert stairs $H _ 1 \dots H _ 5$ and $f _ 6(3 \mid 3)$ rank `68` over $p _ {31}$ and $p _ {\mathrm{secp}}$; writes [`flagship_verification_receipt.json`](flagship_verification_receipt.json) |
| [`verify_plucker_channels_and_lcp.py`](verify_plucker_channels_and_lcp.py) | [Paper II](../papers/02_plucker_channels_and_lcp/main.pdf) | 26-mul $\mathrm{Res} _ {4,4}$ (`219` terms over $\mathbb{Z}$) and 30-mul $\mathrm{Res} _ {5,4}$; exhaustive $\mathbb{F} _ 2$ Carlitz coprimality (`256` and `512` pairs); Ritt quadratic saturation, Dickson totient rank deficit, and 10 chained $O(n)$ Rank-2 Cauchy-Loewner PPT pivots |
| [`verify_coalescence_fibring_and_tomography.py`](verify_coalescence_fibring_and_tomography.py) | [Paper III](../papers/03_coalescence_fibring_and_tomography/main.pdf) | Non-abelian $S _ 4$ entropic Ruzsa seesaw identity (`residual < 10^{-15}`); Forster sign-rank $\le 3$ vs. full rank $p$; zero-collision modulo $2j$ circular frontier rings; $2^k \times 2^k$ Prouhet-Thue-Morse moment matrices |
| [`verify_nodal_cuspidal_lhalf_audit.py`](verify_nodal_cuspidal_lhalf_audit.py) | [Audit IV](../papers/04_nodal_cuspidal_lhalf_audit/main.pdf) | 25-coset residue identity and coset-theta ranks; exact $\mathbb{F} _ p(S)$ cuspidal Stickelberger recovery (`18 / 18` vectors on $p \in \{43, 67\}$); all-orders cuspidal Weierstrass positivity; 80-digit coercivity-certified `256`-bit surrogate minima |
| [`verify_g18_hgm_kirillov.py`](verify_g18_hgm_kirillov.py) | [Paper VI](../papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) | Universal $\mathbb{Z}$-ring identities; `180 / 180` exhaustive $A _ 3^{(D)}(Q)$ orbits across $D \in \{1, 2, 3, 5, 7\}$; `28 / 28` genus-2 M\"obius pullbacks; `3 / 3` double-pole $k = p^2$ constant-$m = 4$ crossings; `16 / 16` Katz-Igusa Jacobian entries; `30 / 30` zero-lift char-$p$ anomalous logs; `9,216 / 9,216` 1D affine Kirillov pair identities, `5.87x` $O(L \cdot p)$ matvec demo, rank wall, and catalecticant controls; writes [`g18_hgm_kirillov_receipt.json`](g18_hgm_kirillov_receipt.json) |

## Run Commands

```bash
# Run all five Python verifiers (~40s)
python3 verifiers/run_all.py --python-only

# Run all 21 Lean 4 modules + all five Python verifiers (~2.5m)
python3 verifiers/run_all.py
```
