# Weight-Graded Groebner Staircase Certificates (`certificates/`)

These five JSON files store the monic weight-graded Groebner bases and staircase dimension tables for the unramified doubling-tower ideals on $E _ 7 : y^2 = x^3 + 7$ through depth $k = 4$ (Section 5 of [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf)).

| File | Tower Depth | Variables | Monic Rules | Hilbert Polynomial $H _ k(d)$ | Stabilization Weight $d _ k^\star$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| [`graph0.json`](graph0.json) | $k = 0$ | $2$ (`x_0, y_0`) | `1` | $d$ | `1` |
| [`graph1.json`](graph1.json) | $k = 1$ | $4$ (`x_0..y_1`) | `5` | $4d - 6$ | `9` |
| [`graph2.json`](graph2.json) | $k = 2$ | $6$ (`x_0..y_2`) | `17` | $16d - 60$ | `12` |
| [`graph3.json`](graph3.json) | $k = 3$ | $8$ (`x_0..y_3`) | `49` | $64d - 372$ | `16` |
| [`graph4.json`](graph4.json) | $k = 4$ | $10$ (`x_0..y_4`) | `145` | $256d - 2028$ | `19` |

Running [`../verifiers/verify_flagship_certificates.py`](../verifiers/verify_flagship_certificates.py) loads `graph0.json` through `graph4.json`, verifies the staircase counts against direct affine-point Vandermonde evaluations over both $p _ {31} = 2{,}147{,}483{,}587$ and $p _ {\mathrm{secp}} = 2^{256} - 2^{32} - 977$, and evaluates the associated-graded syzygy rank recursion to certify $H _ 5(d) = 1024d - 10260$ with stabilization weight $d _ 5^\star = 23$.
