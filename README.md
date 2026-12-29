# Self-Perimeter, Projection Constants, and the Deręgowska–Lewandowska Conjecture

A self-contained functional analysis manuscript and zero-dependency **Lean 4.16.0** formalization addressing the open conjecture of Beata Deręgowska and Barbara Lewandowska ([arXiv:2610.06141](https://arxiv.org/abs/2610.06141), October 2026):

> For every finite-dimensional subspace $V \subset \ell_\infty^N$ with absolute projection constant $\lambda(V) < 4/3$,
> $$d\bigl(V, \ell_\infty^{\dim V}\bigr) \le \frac{\lambda(V)}{4 - 3\lambda(V)}.$$

## Main Results

1. **Theorem 1 (Universal Self-Perimeter–Distance Inequality & Complete Resolution in Dimension 2):**
   - For **every** 2-dimensional real Banach space $V$ with dual $X = V^*$,
     $$L(X) \le 6 + \frac{2}{d(X, \ell_1^2)} = 6 + \frac{2}{d(V, \ell_\infty^2)},$$
     with equality if and only if $V \cong \ell_\infty^2$.
   - Elementary 4-line trace-duality proof (via zonotope decomposition + inscribed-polygon approximation) of $\lambda(V) \ge 8/L(V^*)$.
   - Combined, $\lambda(V) \ge 4d/(3d+1)$, completely resolving the Deręgowska–Lewandowska conjecture for every 2-dimensional real Banach space $V$ (including all 2-dimensional subspaces $V \subset \ell_\infty^N$ of arbitrary codimension $N - 2 \ge 1$ and all non-polyhedral subspaces $V \subset C(K)$).

2. **Theorem 2 (Strictly Sharper Universal Codimension-1 Bound):**
   - Direct 5-line matrix proof (independent of Blatter–Cheney) that every hyperplane $V = \ker(f) \subset \ell_\infty^N$ ($\|f\|_1 = 1$) satisfies $\lambda(V) \ge 2 - 2\|f\|_\infty$.
   - Yields $d(V, \ell_\infty^{N-1}) \le \frac{\lambda(V)}{2 - \lambda(V)}$ for all $\lambda(V) < 2$, strictly sharper than $\frac{\lambda(V)}{4 - 3\lambda(V)}$ throughout $(1, 4/3)$.

3. **Theorem 3 (Arbitrary-Codimension Closure & Diagonally-Dominant Annihilators):**
   - Exact $\ell_\infty$-direct sum closure: $\lambda(\bigoplus_\infty V_r) = \max_r \lambda(V_r)$ and $d(\bigoplus_\infty V_r, \ell_\infty^{\sum \dim V_r}) \le \max_r d(V_r, \ell_\infty^{\dim V_r})$, giving arbitrary-codimension, arbitrary-dimension subspaces satisfying the conjecture.
   - Explicit distance and perturbation-stability bounds for arbitrary-codimension-$k$ diagonally-dominant annihilator subspaces $V = \bigcap_{r=1}^k \ker(f^{(r)}) \subset \ell_\infty^N$.

4. **Theorem 4 (Exact Symmetric-Octagon Family $O(s)$ & Quantitative Sharpness):**
   - For $O(s) = \{(x,y) \in \mathbb{R}^2 : |x|,|y| \le 1,\, |x \pm y| \le s\} \subset \ell_\infty^4$ ($s \in [\sqrt{2}, 2]$),
     $$L(O(s)^*) = \frac{8(s^2 - 2s + 2)}{s}, \qquad \lambda(O(s)) = \frac{s}{s^2 - 2s + 2} = \frac{8}{L(O(s)^*)} < \frac{4}{3},$$
     saturating Theorem 1(b) identically across the entire continuum, with $d(O(s), \ell_\infty^2) \le \frac{2}{s} \le \frac{\lambda}{2 - \lambda} \le \frac{\lambda}{4 - 3\lambda}$.

## Lean 4.16.0 Formalization (`lean/`)

Zero external dependencies, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`, zero custom axioms. All **22 theorems** depend exclusively on `[propext, Quot.sound]` or `[propext]`.

| Paper Result | Lean 4 Theorem | Axioms |
|---|---|---|
| Lemma 3.1 ($s_1 + s_2 \le 3$) | `max_area_sum_le_three` | `propext, Quot.sound` |
| Prop. 3.3 ($\gamma_2$ arc-length bound) | `quadrant_perimeter_algebra`, `quadrant_denom_lower`, `quadrant_perimeter_bound` | `propext, Quot.sound` |
| Eq. (3.6) (cubic positivity) | `cubic_positivity_identity`, `cubic_positivity_certificate` | `propext, Quot.sound` |
| Theorem 1(a) ($L \le 6 + 2/d$, uniqueness) | `self_perimeter_distance_main_ineq`, `self_perimeter_distance_strict` | `propext, Quot.sound` |
| Theorem 1(b)–(c) (trace & rearrangement) | `trace_duality_2d_bound`, `projection_to_bm_rearrangement`, `self_perimeter_to_bm_distance` | `propext, Quot.sound` |
| Theorem 2 (codim-1 bound & sharpness) | `codim1_row_lower_bound`, `codim1_projection_lower_bound`, `codim1_sharper_than_conj` | `propext, Quot.sound` |
| Theorem 3(b) (diag. dom. & stability) | `diag_dominant_pivot_step`, `perturbation_bm_stability` | `propext` / `propext, Quot.sound` |
| Theorem 4 (symmetric octagons $O(s)$) | `octagon_denom_pos`, `octagon_lam_lt_four_thirds`, `octagon_lam_times_perim_eq_eight`, `octagon_projection_matrix_identities`, `octagon_dist_le_codim1_bound`, `octagon_two_minus_lam_pos` | `propext` / `propext, Quot.sound` |

## Build Instructions

### LaTeX Manuscript
```powershell
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```

### Lean 4.16.0 Verification
```powershell
cd lean
$env:PATH = "$env:USERPROFILE\.elan\bin;" + $env:PATH
lake build
```
