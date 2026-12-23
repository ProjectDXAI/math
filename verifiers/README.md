# Deterministic Python Certificate Verifiers (`verifiers/`)

Every script in this folder uses explicit `RuntimeError` checks rather than `assert`, so `python3 -O` executes every check with zero disabled assertions.

| Script | Target Release | Verified Scope |
| :--- | :--- | :--- |
| [`run_all.py`](run_all.py) | Full repository | Runs all 24 zero-import Lean 4 modules and all 6 Python verifiers (`--python-only`, `--lean-only`, and `--multikernel` optional) |
| [`verify_multikernel.py`](verify_multikernel.py) | Full repository ([Paper VII](../papers/07_finite_scale_complements_crypto_notes/main.pdf) Sec. 6) | Planted-fault self-test (`sorryAx`, custom axiom, corrupted proof) + 4-kernel replay (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`) across all `24/24` zero-import Lean 4.37.1 modules (`4,063` exported theorems, `97.74 MiB`, `142.39s`); writes [`multikernel_verification_receipt.json`](multikernel_verification_receipt.json) |
| [`verify_flagship_certificates.py`](verify_flagship_certificates.py) | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) | Symbolic $\mathbb{Z}$, $\mathbb{F} _ 2$ (`4,096` pairs), and $\mathbb{Z}/2^{64}\mathbb{Z}$ checks for 12-mul $\mathrm{Res} _ {3,3}$; Groebner Hilbert stairs $H _ 1 \dots H _ 5$ and $f _ 6(3 \mid 3)$ rank `68` over $p _ {31}$ and $p _ {\mathrm{secp}}$; writes [`flagship_verification_receipt.json`](flagship_verification_receipt.json) |
| [`verify_plucker_channels_and_lcp.py`](verify_plucker_channels_and_lcp.py) | [Paper II](../papers/02_plucker_channels_and_lcp/main.pdf) | 26-mul $\mathrm{Res} _ {4,4}$ (`219` terms over $\mathbb{Z}$) and 30-mul $\mathrm{Res} _ {5,4}$; exhaustive $\mathbb{F} _ 2$ Carlitz coprimality (`256` and `512` pairs); Ritt quadratic saturation, Dickson totient rank deficit, and 10 chained $O(n)$ Rank-2 Cauchy-Loewner PPT pivots |
| [`verify_coalescence_fibring_and_tomography.py`](verify_coalescence_fibring_and_tomography.py) | [Paper III](../papers/03_coalescence_fibring_and_tomography/main.pdf) | Non-abelian $S _ 4$ entropic Ruzsa seesaw identity (`residual < 10^{-15}`); Forster sign-rank $\le 3$ vs. full rank $p$; zero-collision modulo $2j$ circular frontier rings; $2^k \times 2^k$ Prouhet-Thue-Morse moment matrices |
| [`verify_nodal_cuspidal_lhalf_audit.py`](verify_nodal_cuspidal_lhalf_audit.py) | [Audit IV](../papers/04_nodal_cuspidal_lhalf_audit/main.pdf) | 25-coset residue identity and coset-theta ranks; exact $\mathbb{F} _ p(S)$ cuspidal Stickelberger recovery (`18 / 18` vectors on $p \in \{43, 67\}$); all-orders cuspidal Weierstrass positivity; 80-digit coercivity-certified `256`-bit surrogate minima |
| [`verify_g18_hgm_kirillov.py`](verify_g18_hgm_kirillov.py) | [Paper VI](../papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) | Universal $\mathbb{Z}$-ring identities; `180 / 180` exhaustive $A _ 3^{(D)}(Q)$ orbits across $D \in \{1, 2, 3, 5, 7\}$; `28 / 28` genus-2 M\"obius pullbacks; `3 / 3` double-pole $k = p^2$ constant-$m = 4$ crossings; `16 / 16` Katz-Igusa Jacobian entries; `30 / 30` zero-lift char-$p$ anomalous logs; `9,216 / 9,216` 1D affine Kirillov pair identities, `5.87x` $O(L \cdot p)$ matvec demo, rank wall, and catalecticant controls; writes [`g18_hgm_kirillov_receipt.json`](g18_hgm_kirillov_receipt.json) |
| [`verify_crypto_notes_complements.py`](verify_crypto_notes_complements.py) | [Paper VII](../papers/07_finite_scale_complements_crypto_notes/main.pdf) | Symbolic $\mathbb{Z}$-ring checks; Dirichlet CF local rank-3 block filter ($L \in \{64, 128, 256\}$, exact match + sharp $p = L^2$ crossover); above-$W^2$ Chebyshev Poisson-dual Legendre screening (`p = 65537..1000033`); prime-order $j=0$ Step-2 Mobius & $\psi _ {16}$ rigidity vs 2-torsion order-16 control (`2/8`, `0` zeros vs `8/8`, `14/14`); exact Cauchy-Schur ranks `2, 6, 20, 70`; MPS Schmidt ranks `4, 8`; exhaustive `9`-AND $\mathbb{F} _ 2$ $\mathrm{Res} _ {3,3}$ (`64/64`), `26`-AND $\mathrm{Res} _ {4,4}$ (`256/256`), and codim-2 Note `000144` obstruction (`16/16`, `64/64`); writes [`crypto_notes_complements_receipt.json`](crypto_notes_complements_receipt.json) |

## Run Commands

```bash
# Run all six Python verifiers (~40s)
python3 verifiers/run_all.py --python-only

# Run all 24 Lean 4 modules + all six Python verifiers (~2m)
python3 verifiers/run_all.py

# Run independent 4-kernel audit across all 24 Lean 4 modules (~142s)
python3 -O verifiers/verify_multikernel.py
```
