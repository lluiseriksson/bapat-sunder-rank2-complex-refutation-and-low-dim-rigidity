# Rank-Two Complex Refutation of the Bapat–Sunder Conjecture, Exact $O(n^3)$ Cauchy–Binet Spectral Decomposition, and Low-Dimensional Rigidity

**Author:** Lluis Eriksson (with transparent assistance from Google Antigravity)  
**Licenses:** Code: MIT (`LICENSE`) | Manuscript & Figures: CC-BY-4.0 (`LICENSE-MANUSCRIPT`)

## Key Results

1. **Universal Row-Sum Eigenpair, $\mathbb{C}\mathbb{P}^1$ Scaling Invariance, and Exact $O(n^3)$ Rank-2 Cauchy–Binet Gram Decomposition (Theorem 1):**
   - For every $n \times n$ matrix $A$, $F_A := A \circ \operatorname{adj}_{\mathrm{per}}(A)$ satisfies $F_A \mathbf{1} = \operatorname{per}(A)\mathbf{1}$ identically, reducing Bapat–Sunder ($\operatorname{per}(A)I_n - F_A \succeq 0$) to $\lambda_{\max}(F_A|_{\mathbf{1}^\perp}) \le \operatorname{per}(A)$.
   - Exact diagonal congruence invariance $F_{DAD^*} = |\det D|^2 F_A$ makes $F_A / \operatorname{per}(A)$ a projective invariant on $(\mathbb{C}\mathbb{P}^1)^n$ for rank-2 Hermitian PSD matrices $A = uu^* + vv^*$, with exact $O(n^3)$ Gram factorization $F_A = \sum_{k=0}^{n-1} k!(n-1-k)!(U_k U_k^* + V_k V_k^*) \succeq 0$.
2. **Low-Dimensional Rigidity, $t I_3$ Shift-Laplacian Reduction, Circulant AM-GM Barrier, and Real Balanced Saturation (Theorem 2):**
   - Exact $n=2$ quadratic identity $\operatorname{per}(A)\|w\|^2 - w^* F_A w = |b|^2 |w_1 - w_2|^2 \ge 0$.
   - Exact $n=3$ shift-Laplacian identity $\operatorname{per}(A_0 + t I_3)I_3 - F_{A_0 + t I_3} = (\operatorname{per}(A_0)I_3 - F_{A_0}) + t L(|A_0|^{\circ 2})$, reducing $n=3$ Hermitian PSD rigidity to rank $\le 2$, where $F_{A_0}|_{\mathbf{1}^\perp}$ collapses to $3(V_{0,\perp}V_{0,\perp}^* + U_{2,\perp}U_{2,\perp}^*)$.
   - Exact $n$-th root circulant Fourier spectrum $\lambda_m(F_{A_n(r)}) = n^2(m-1)!(n-1-m)!r^{2m}$ ($1 \le m \le n-1$), proving unconditionally that $\sup_{r>0}\lambda_{\max}(F_{A_n(r)}|_{\mathbf{1}^\perp})/\operatorname{per}(A_n(r)) = (n-1)^{-1/n} < 1$ for all $n \ge 3$ and all $r > 0$.
   - Exact direct-sum boundary saturation ($\lambda_{\max}/\operatorname{per} = 1$) on the real rank-2 balanced family $A = J_{2m} + zz^T = 2(J_m \oplus J_m)$.
3. **Zero-Float Gaussian-Integer Rank-2 Complex Refutations at $n = 8, 9, 10$ (Theorem 3):**
   - Machine-checked directly inside the Lean 4.36.0 kernel (`thm16`–`thm18`) AND cross-verified by direct Gray-code Ryser permanent over $\mathbb{Z}[i]$ (`cert08`–`cert11`):
     - **$n = 8$ general rank-2:** $\operatorname{per}(A_8) = 573{,}191{,}776{,}350{,}720$, gap $+648{,}442{,}380{,}656{,}640 > 0$ (Rayleigh ratio $1.01166 > 1$).
     - **$n = 9$ ultra-compact $s = 1$ ($A_9 = J_9 + z_9 z_9^*$):** $\operatorname{per}(A_9) = 6{,}088{,}320$, gap $+11{,}572{,}992 > 0$ (Rayleigh ratio $1.00433 > 1$).
     - **$n = 10$ high-margin $s = 2$ ($A_{10} = 4 J_{10} + z_{10} z_{10}^*$):** Rayleigh ratio $1.08557 > 1$ (spectral ratio $1.09508$).

## Reproducibility

```bash
lean -DwarningAsError=true lean/BapatSunderRank2.lean
python verification/verify_bapat_sunder_rank2.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
cd paper && pdflatex main.tex && pdflatex main.tex
```
