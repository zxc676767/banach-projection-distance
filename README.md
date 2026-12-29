# Self-Perimeter, Projection Constants, and the Deręgowska–Lewandowska Conjecture

A self-contained functional analysis manuscript and zero-dependency **Lean 4.16.0** formalization addressing the open conjecture of Beata Deręgowska and Barbara Lewandowska ([arXiv:2610.06141](https://arxiv.org/abs/2610.06141), October 2026; follow-up linear stability [arXiv:2612.13590](https://arxiv.org/abs/2612.13590), December 2026):

> For every finite-dimensional subspace $V \subset \ell_\infty^N$ with absolute projection constant $\lambda(V) < 4/3$,
> $$d\bigl(V, \ell_\infty^{\dim V}\bigr) \le \frac{\lambda(V)}{4 - 3\lambda(V)}.$$

## Main Results

1. **Theorem 1.1 (Universal Self-Perimeter–Distance Inequalities, Pole-Free Stronger Bound, & Complete Resolution in Dimension 2):**
   - For **every** 2-dimensional real Banach space $V$ with dual $X = V^*$, we prove the completely self-contained inequality $L(X) \le 6 + 2/d(X, \ell_1^2)$ and, via Asplund's theorem $d(X, \ell_1^2) \le 3/2$, the **strictly stronger linear bound**
     $$L(X) \le 10 - 2\,d(X, \ell_1^2) \le 6 + \frac{2}{d(X, \ell_1^2)},$$
     each with equality if and only if $V \cong \ell_\infty^2$.
   - Elementary 4-line trace-duality proof (via zonotope decomposition + inscribed-polygon approximation) of $\lambda(V) \ge 8/L(V^*)$.
   - Combined, this resolves the Deręgowska–Lewandowska conjecture completely for every 2-dimensional real Banach space $V$ (of arbitrary codimension in $\ell_\infty^N$ or non-polyhedral in $C(K)$) and establishes the **strictly stronger, pole-free estimate**
     $$d(V, \ell_\infty^2) \le 5 - \frac{4}{\lambda(V)} < \frac{\lambda(V)}{4 - 3\lambda(V)} \qquad \forall\,\lambda(V) \in (1, 4/3),$$
     with exact gap $\frac{16(\lambda - 1)^2}{\lambda(4 - 3\lambda)} > 0$ and slope $4$ at $\lambda = 1$ (vs. slope $22$ in `arXiv:2612.13590`).

2. **Theorem 1.2 (Strictly Sharper Universal Codimension-1 Bound):**
   - Direct 5-line matrix proof (independent of Blatter–Cheney) that every hyperplane $V = \ker(f) \subset \ell_\infty^N$ ($\|f\|_1 = 1$) satisfies $\lambda(V) \ge 2 - 2\|f\|_\infty$.
   - Yields $d(V, \ell_\infty^{N-1}) \le \frac{\lambda(V)}{2 - \lambda(V)}$ for all $\lambda(V) < 2$ (slope $2$ at $\lambda = 1$), strictly sharper than $\frac{\lambda(V)}{4 - 3\lambda(V)}$ throughout $(1, 4/3)$.

3. **Theorem 1.3 (Arbitrary-Codimension Closure & Diagonally-Dominant Annihilators):**
   - Exact $\ell_\infty$-direct sum closure: $\lambda(\bigoplus_\infty V_r) = \max_r \lambda(V_r)$ and $d(\bigoplus_\infty V_r, \ell_\infty^{\sum \dim V_r}) \le \max_r d(V_r, \ell_\infty^{\dim V_r})$, giving arbitrary-codimension, arbitrary-dimension subspaces satisfying the conjecture.
   - Explicit distance and perturbation-stability bounds for arbitrary-codimension-$k$ diagonally-dominant annihilator subspaces $V = \bigcap_{r=1}^k \ker(f^{(r)}) \subset \ell_\infty^N$.

4. **Theorem 1.4 (Exact Symmetric-Octagon Family $O(s)$ & Quantitative Sharpness):**
   - For $O(s) = \{(x,y) \in \mathbb{R}^2 : |x|,|y| \le 1,\, |x \pm y| \le s\} \subset \ell_\infty^4$ ($s \in [\sqrt{2}, 2]$),
     $$L(O(s)^*) = \frac{8(s^2 - 2s + 2)}{s}, \qquad \lambda(O(s)) = \frac{s}{s^2 - 2s + 2} = \frac{8}{L(O(s)^*)} < \frac{4}{3},$$
     saturating Theorem 1.1(b) identically across the entire continuum.

5. **Theorem 1.5 (Exact Phase Transition for Arbitrary-Dimension, Arbitrary-Codimension Hyperoctahedral Truncated Cubes $Q_m(s) \subset \ell_\infty^{m^2}$):**
   - For every $m \ge 3$ and $s \in [1, 2]$, Rudin averaging over the hyperoctahedral group $B_m$ proves the exact phase transition at $s_m^* := \frac{2m - 2}{2m - 3} < \frac{3}{2}$:
     $$\lambda\bigl(Q_m(s)\bigr) = \min\Biggl(\frac{2}{s},\; 2 - \frac{1}{m - 1}\Biggr).$$
   - Throughout $s \in [s_m^*, 2]$, the Banach--Mazur distance attains the universal lower bound identically: $d(Q_m(s), \ell_\infty^m) = \lambda(Q_m(s)) = 2/s$, verifying the Deręgowska–Lewandowska conjecture across arbitrary dimension $m \ge 3$ and arbitrary codimension $m(m-1) \ge 6$ whenever $s \in (3/2, 2]$.

## Lean 4.16.0 Formalization (`lean/`)

Zero external dependencies, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`, zero custom axioms. All **28 theorems** depend exclusively on `[propext, Quot.sound]` or `[propext]`.

| Paper Result | Lean 4 Theorem | Axioms |
|---|---|---|
| Lemma 3.1 ($s_1 + s_2 \le 3$) | `max_area_sum_le_three` | `propext, Quot.sound` |
| Prop. 3.3 ($\gamma_2$ arc-length bound) | `quadrant_perimeter_algebra`, `quadrant_denom_lower`, `quadrant_perimeter_bound` | `propext, Quot.sound` |
| Lemma 3.4 (circumscribed-rectangle refinement) | `circumscribed_rect_bm_bound` | `propext, Quot.sound` |
| Eq. (3.9) (cubic positivity) | `cubic_positivity_identity`, `cubic_positivity_certificate` | `propext, Quot.sound` |
| Theorem 1.1(a) ($L \le 6 + 2/d$, $L \le 10 - 2d$, gap) | `self_perimeter_distance_main_ineq`, `self_perimeter_distance_strict`, `self_perimeter_linear_bound`, `linear_bound_strictly_tighter_than_hyperbolic` | `propext, Quot.sound` |
| Theorem 1.1(b)–(c) (trace, $5 - 4/\lambda$, gap) | `trace_duality_2d_bound`, `projection_to_bm_rearrangement`, `self_perimeter_to_bm_distance`, `stronger_2d_bm_bound_and_gap` | `propext, Quot.sound` |
| Theorem 1.2 (codim-1 bound & sharpness) | `codim1_row_lower_bound`, `codim1_projection_lower_bound`, `codim1_sharper_than_conj` | `propext, Quot.sound` |
| Theorem 1.3(b) (diag. dom. & stability) | `diag_dominant_pivot_step`, `perturbation_bm_stability` | `propext` / `propext, Quot.sound` |
| Theorem 1.4 (symmetric octagons $O(s)$) | `octagon_denom_pos`, `octagon_lam_lt_four_thirds`, `octagon_lam_times_perim_eq_eight`, `octagon_projection_matrix_identities`, `octagon_dist_le_codim1_bound`, `octagon_two_minus_lam_pos` | `propext` / `propext, Quot.sound` |
| Theorem 1.5 (hyperoctahedral $Q_m(s)$ phase transition) | `hyperoctahedral_Qm_row2_lower_bound`, `hyperoctahedral_Qm_phase_and_distance_chain` | `propext, Quot.sound` |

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
lake clean
lake build
```
