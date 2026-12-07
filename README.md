# Exact $O(a^4 F^4)$ Rotational Isotropy at the Magic Supercritical Cure II Point $w_{K_3}^* = \frac{2}{3}$, All-$N$ One-Loop $\Lambda$-Parameter Ratios, and Triality Coset Decomposition for 4D $D_4$ Lattice Yang–Mills

**AIRR.SCIENCE Record:** `ARR-2026-7NN1GPAPAZ9TVB4H` (v1)  
**Author:** Lluis Eriksson  
**License:** MIT

## Core Results

1. **Exact $O(a^4 F^4)$ $\mathrm{SO}(4)$ Rotational Isotropy at the Unique Magic Supercritical Cure II Point $w_{K_3}^* = \frac{2}{3}$ ($\alpha = 2$, $\beta_P = \frac{1}{3}$):**
   - Over all 6 independent components of $F_{\mu\nu} \in \mathfrak{so}(4)$ across the 32 $K_3$ triangles and 72 $P_{\mathrm{tet}}$ Petrie 4-cycles:
     $$\sum_{K_3}\Phi^4 = \frac{3}{2}I_2^2 - 3\,\mathrm{Pf}^2 - \frac{1}{2}S_4 - 6\,\mathcal{A}_{\mathrm{cub}}, \qquad \sum_{P_{\mathrm{tet}}}\Phi^4 = 3 I_2^2 + 6\,\mathrm{Pf}^2 + 3 S_4 + 36\,\mathcal{A}_{\mathrm{cub}}.$$
   - The $W(F_4) = \mathrm{Aut}(D_4)$ point group (order $1{,}152$) locks the $W(B_4)$ quartic anisotropies $S_4$ and $\mathcal{A}_{\mathrm{cub}}$ into the unique $W(F_4)$-invariant combination $S_4 + 12\,\mathcal{A}_{\mathrm{cub}}$, on which $K_3$ and $P_{\mathrm{tet}}$ carry opposite signs in exact ratio $-1 : +6$ and cancel identically at the unique supercritical, OS-positive point $w_{K_3}^* = \frac{2}{3} > \frac{1}{2}$:
     $$2\sum_{K_3}\Phi^4 + \frac{1}{3}\sum_{P_{\mathrm{tet}}}\Phi^4 = 4 I_2^2 - 4\,\mathrm{Pf}^2 = 2 I_2^2 + \mathrm{Tr}(F^4).$$
   - Rotational breaking enters strictly at $O(a^6 F^6)$ with exact normalized sixth-moment ratios $2 : \frac{7}{4} : \frac{4}{3}$ across three $\mathrm{SO}(4)$-conjugate simple bivectors.

2. **Exact All-$N$, All-$w_{K_3}$ Concave Quadratic One-Loop $\Lambda$-Parameter Law:**
   $$c_{\mathrm{lat}}^{D_4}(w_{K_3}, N) = \frac{11(4 - w_{K_3})}{192 N} + N\bigl[c_{N,0} + c_{N,1}(1 - w_{K_3}) + c_{N,2}(1 - w_{K_3})^2\bigr], \qquad c_{N,2} = -\frac{1}{2\,\mathrm{Vol}}\|H_0^{-1/2}\Delta V_1 H_0^{-1/2}\|_F^2 < 0.$$
   - Overdetermined Schwinger-subtracted constant-$B$ background-field coefficients ($L = 6, 8, 10$, explicit LLL cut $B/m^2 \le 0.57$, 2–3 DOF): $c_{N,0} = -0.2223(7)$, $c_{N,1} = -0.0236(9)$, $c_{N,2} = -0.00649(8)$.
   - Literature cross-check at $w_{K_3} = 1$: $\Lambda_{D_4,\mathrm{NN}}^{K_3}(\mathrm{SU}(2))/\Lambda_{\mathbb{Z}^4}(\mathrm{SU}(2)) = 0.2948(44)$ (Di Giacomo–Maggiore–Panagopoulos 1987: $0.29$).
   - Magic point $w_{K_3}^* = \frac{2}{3}$: $\Lambda_{D_4}^{\mathrm{Cure\,II}}(\frac{2}{3})/\Lambda_{D_4}^{K_3} = 0.9211(59)$ ($\mathrm{SU}(2)$), $0.8699(56)$ ($\mathrm{SU}(3)$), $0.8527(55)$ ($\mathrm{SU}(4)$).

3. **Exact Real-Symmetrized Triality Operator Decomposition of $\tilde{H}_{\mathrm{alt}}(p)$:**
   $$\tilde{H}_{\mathrm{alt}}(p) + \frac{3}{2}\tilde{v}^{\mathrm{tw}}(p)\tilde{v}^{\mathrm{tw}}(p)^T = 6\,\mathrm{diag}(s(p))(6 I_{12} - E E^T)\mathrm{diag}(s(p)) + \bigoplus_{r=0}^2 B_4(c_{(r)}(p)),$$
   with sum-of-squares positive-semidefinite inter-frame shear $6\sum_{r<r'}\|y_r - y_{r'}\|^2 \ge 0$ and complete loop-derived 12D orthogonal diagonalizations at $\Gamma$ and $M^*$.

4. **Live 37-Chain 4D $\mathrm{SU}(3)$ Metropolis QMC Benchmark of Magic $w_{K_3}^* = \frac{2}{3}$:**
   - Exact spectral exponentiation (`max_unitarity_err = 1.11e-15`, `max_det_err = 1.12e-15`).
   - Hysteresis-free collapse of Hot, $I_3$, and $\mathbb{CP}^2$ starts across $\beta \in [0.5, 5.0]$, $0.0\sigma$ strong-coupling $O(\beta^2)$ match, weak-coupling $\frac{4}{3}$ duality with predicted bare-coupling shift $\Delta\beta_{\mathrm{eff}} \approx +0.019$, and positive area-law Creutz ratios $\chi(2,2)$.

## Verification & Reproduction

```bash
# 1. Standalone zero-dependency Lean 4.36.0 (15 theorems, 0 sorry, standard axioms only)
lean lean/D4MagicIsotropicCureIIAndLambdaRatio.lean

# 2. AST-audited zero-float SymPy verification (10/10 certificates)
python src/verify_zero_float.py

# 3. Full pytest regression suite (14/14 tests)
pytest -q tests/test_verify.py

# 4. Constant-B 1-loop Lambda calculation & 37-chain 4D SU(3) QMC suite + Schwinger analysis + figures
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python src/verify_d4_lambda_and_magic_qmc.py
python src/analyze_lambda_schwinger.py
python src/make_figures.py
```

## Repository Contents

- `paper.tex` / `paper.pdf` — Camera-ready manuscript (`CLEAN_ZERO_WARNINGS`)
- `lean/D4MagicIsotropicCureIIAndLambdaRatio.lean` — Standalone Lean 4.36.0 formalization (15 theorems: 10 loop-derived, 2 $\mathfrak{so}(4)$/$W(F_4)$ matrix, 1 concrete $\mathrm{SU}(2)$/$\mathrm{SU}(3)$ matrix Fierz + all-$N$, 2 universal algebraic)
- `src/verify_zero_float.py` — AST-audited zero-float SymPy suite (`10/10` certificates)
- `src/verify_d4_lambda_and_magic_qmc.py` — Constant-$B$ background-field & 37-chain 4D $\mathrm{SU}(3)$ QMC engine
- `src/analyze_lambda_schwinger.py` — Exact continuum Schwinger subtraction & $\Lambda$-ratio summary
- `src/make_figures.py` — Type-42 vector PDF figure generator (`figs/fig1..3*.pdf`)
- `tests/test_verify.py` — `14/14` `pytest` regression suite
- `artifacts/cycle9_live_results.json`, `artifacts/cycle9_schwinger_summary.json` — Archived live numerical results
