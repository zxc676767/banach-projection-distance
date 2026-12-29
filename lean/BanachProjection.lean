/-
  BanachProjection.lean
  Zero-dependency Lean 4.16.0 formalization of the algebraic and discrete-analytic
  theorems underlying:
    "Self-Perimeter, Projection Constants, and the Deręgowska--Lewandowska Conjecture"

  All proofs are strictly constructive over `Int` and `Nat` (zero `sorry`,
  zero `Classical.choice`, zero `Lean.ofReduceBool`, zero external dependencies).
-/

namespace BanachProjection

/-! ### Helper lemmas for integer arithmetic -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by
      rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'

private theorem mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  have h1 : 0 ≤ c * (b - a) := by
    have : c * (b - a) = c * b - c * a := Int.mul_sub c b a
    omega
  by_cases hab : a ≤ b
  · exact hab
  · have hneg : 0 < a - b := by omega
    have hpos : 0 < c * (a - b) := Int.mul_pos hc hneg
    have hrel : c * (a - b) = -(c * (b - a)) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    omega

private theorem le_of_mul_le_mul_right_pos {c a b : Int} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  apply le_of_mul_le_mul_left_pos hc
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact h

private theorem natAbs_ge_self (a : Int) : a ≤ (Int.natAbs a : Int) := by
  cases a with
  | ofNat n =>
    simp [Int.natAbs]
  | negSucc n =>
    have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have h2 : (0 : Int) ≤ (Int.natAbs (Int.negSucc n) : Int) := Int.ofNat_nonneg _
    omega

private theorem natAbs_ge_neg (a : Int) : -a ≤ (Int.natAbs a : Int) := by
  cases a with
  | ofNat n =>
    have h0 : (0 : Int) ≤ (n : Int) := Int.ofNat_nonneg n
    simp only [Int.natAbs, Int.ofNat_eq_coe]
    omega
  | negSucc n =>
    simp [Int.natAbs, Int.neg_negSucc]

private theorem natAbs_mul_eq (a b : Int) :
    (Int.natAbs (a * b) : Int) = (Int.natAbs a : Int) * (Int.natAbs b : Int) := by
  rw [Int.natAbs_mul, Int.natCast_mul]

private theorem mul_le_natAbs_mul (a b : Int) :
    a * b ≤ (Int.natAbs a : Int) * (Int.natAbs b : Int) := by
  rw [← natAbs_mul_eq]
  exact natAbs_ge_self (a * b)

/-! ### Finite sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_le_finSum : (n : Nat) → (f g : Fin n → Int) →
    (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h => by
    simp only [finSum]
    have ih := finSum_le_finSum n (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc)
    have hlast := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem finSum_mul_left : (n : Nat) → (c : Int) → (f : Fin n → Int) →
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, c, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left n c (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right : (n : Nat) → (c : Int) → (f : Fin n → Int) →
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, c, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_right n c (fun i => f i.castSucc), Int.add_mul]

/-! ### Theorem 1(a): Area Constraint, Quadrant Perimeter Bound, Cubic Certificate, and Main Inequality -/

/-- Exact area identity: for `a, b, c, e ∈ [0, D]` with `a*e + b*c ≤ D^2`,
    we have `(a + b) + (c + e) ≤ 3 * D` (i.e. `s₁ + s₂ ≤ 3`). -/
theorem max_area_sum_le_three (D a b c e : Int)
    (hD : 0 < D)
    (haD : a ≤ D) (hbD : b ≤ D) (hcD : c ≤ D) (heD : e ≤ D)
    (harea : a * e + b * c ≤ D * D) :
    (a + b) + (c + e) ≤ 3 * D := by
  have h1 : 0 ≤ (D - a) * (D - e) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (D - b) * (D - c) := Int.mul_nonneg (by omega) (by omega)
  have hid : D * ((a + b) + (c + e)) + (D - a) * (D - e) + (D - b) * (D - c) =
      2 * (D * D) + (a * e + b * c) := by
    have e1 : (D - a) * (D - e) = D * D - D * e - a * D + a * e := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (D - b) * (D - c) = D * D - D * c - b * D + b * c := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e3 : D * ((a + b) + (c + e)) = D * a + D * b + D * c + D * e := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have ca : a * D = D * a := Int.mul_comm a D
    have cb : b * D = D * b := Int.mul_comm b D
    omega
  have hmul : D * ((a + b) + (c + e)) ≤ D * (3 * D) := by
    have h3D : D * (3 * D) = 3 * (D * D) := by
      rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
    omega
  exact le_of_mul_le_mul_left_pos hD hmul

/-- Exact algebraic identity for the two-piece inscribed-hexagon perimeter bound in quadrant `Q₂`. -/
theorem quadrant_perimeter_algebra (D a b x0 y0 : Int) :
    a * b * x0 + a * (D - a) * (D - y0) + a * b * y0 + b * (D - b) * (D - x0) =
      2 * a * b * D - (a + b - D) * (b * (D - x0) + a * (D - y0)) := by
  have h1 : a * (D - a) * (D - y0) = a * D * D - a * D * y0 - a * a * D + a * a * y0 := by
    rw [Int.mul_sub a D a, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : b * (D - b) * (D - x0) = b * D * D - b * D * x0 - b * b * D + b * b * x0 := by
    rw [Int.mul_sub b D b, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : (a + b - D) * (b * (D - x0) + a * (D - y0)) =
      a * b * D - a * b * x0 + a * a * D - a * a * y0 +
      b * b * D - b * b * x0 + b * a * D - b * a * y0 -
      D * b * D + D * b * x0 - D * a * D + D * a * y0 := by
    rw [Int.mul_sub b D x0, Int.mul_sub a D y0]
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    simp only [← Int.mul_assoc]
    omega
  have c1 : b * a * D = a * b * D := by rw [Int.mul_comm b a]
  have c2 : b * a * y0 = a * b * y0 := by rw [Int.mul_comm b a]
  have c3 : D * b * D = b * D * D := by rw [Int.mul_comm D b]
  have c4 : D * b * x0 = b * D * x0 := by rw [Int.mul_comm D b]
  have c5 : D * a * D = a * D * D := by rw [Int.mul_comm D a]
  have c6 : D * a * y0 = a * D * y0 := by rw [Int.mul_comm D a]
  have c7 : 2 * a * b * D = a * b * D + a * b * D := by
    have : 2 * a = a + a := by omega
    rw [this, Int.add_mul, Int.add_mul]
  omega

/-- Cleared-denominator lower bound `a * b * (2 * D - s₂) ≤ D * (b * (D - x0) + a * (D - y0))`. -/
theorem quadrant_denom_lower (D a b x0 y0 s2 : Int)
    (ha0 : 0 < a) (haD : a ≤ D)
    (hb0 : 0 < b) (hbD : b ≤ D)
    (hx0 : x0 ≤ D) (hy0 : y0 ≤ D)
    (hs2 : x0 + y0 ≤ s2) :
    a * b * (2 * D - s2) ≤ D * (b * (D - x0) + a * (D - y0)) := by
  have hab : 0 < a * b := Int.mul_pos ha0 hb0
  have hstep1 : a * b * (2 * D - s2) ≤ a * b * ((D - x0) + (D - y0)) := by
    have : 0 ≤ a * b * (((D - x0) + (D - y0)) - (2 * D - s2)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at this
    omega
  have hstep2 : a * b * (D - x0) ≤ D * b * (D - x0) := by
    have : 0 ≤ (D - a) * (b * (D - x0)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    rw [Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc] at this
    omega
  have hstep3 : a * b * (D - y0) ≤ D * a * (D - y0) := by
    have : 0 ≤ (D - b) * (a * (D - y0)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    rw [Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc] at this
    have c1 : b * a * (D - y0) = a * b * (D - y0) := by rw [Int.mul_comm b a]
    omega
  have hexp1 : a * b * ((D - x0) + (D - y0)) = a * b * (D - x0) + a * b * (D - y0) :=
    Int.mul_add (a * b) (D - x0) (D - y0)
  have hexp2 : D * (b * (D - x0) + a * (D - y0)) = D * b * (D - x0) + D * a * (D - y0) := by
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
  omega

/-- Complete cleared-denominator quadrant perimeter bound:
    `len_X(γ₂) ≤ 2 - (s₁ - 1)(2 - s₂)`. -/
theorem quadrant_perimeter_bound (D a b x0 y0 s2 : Int)
    (ha0 : 0 < a) (haD : a ≤ D)
    (hb0 : 0 < b) (hbD : b ≤ D)
    (hs1 : D ≤ a + b)
    (hx0 : x0 ≤ D) (hy0 : y0 ≤ D)
    (hs2 : x0 + y0 ≤ s2) :
    D * (a * b * x0 + a * (D - a) * (D - y0) + a * b * y0 + b * (D - b) * (D - x0)) ≤
      a * b * (2 * D * D - (a + b - D) * (2 * D - s2)) := by
  rw [quadrant_perimeter_algebra D a b x0 y0]
  have hden := quadrant_denom_lower D a b x0 y0 s2 ha0 haD hb0 hbD hx0 hy0 hs2
  have hmul : (a + b - D) * (a * b * (2 * D - s2)) ≤
      (a + b - D) * (D * (b * (D - x0) + a * (D - y0))) := by
    have : 0 ≤ (a + b - D) * (D * (b * (D - x0) + a * (D - y0)) - a * b * (2 * D - s2)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at this
    omega
  have hl : D * (2 * a * b * D - (a + b - D) * (b * (D - x0) + a * (D - y0))) =
      2 * a * b * D * D - (a + b - D) * (D * (b * (D - x0) + a * (D - y0))) := by
    rw [Int.mul_sub]
    have e1 : D * (2 * a * b * D) = 2 * a * b * D * D := by
      rw [Int.mul_comm D (2 * a * b * D)]
    have e2 : D * ((a + b - D) * (b * (D - x0) + a * (D - y0))) =
        (a + b - D) * (D * (b * (D - x0) + a * (D - y0))) := by
      rw [← Int.mul_assoc, Int.mul_comm D (a + b - D), Int.mul_assoc]
    omega
  have hr : a * b * (2 * D * D - (a + b - D) * (2 * D - s2)) =
      2 * a * b * D * D - (a + b - D) * (a * b * (2 * D - s2)) := by
    rw [Int.mul_sub]
    have e1 : a * b * (2 * D * D) = 2 * a * b * D * D := by
      have p1 : a * b * (2 * D * D) = a * b * 2 * D * D := by
        rw [← Int.mul_assoc (a * b) (2 * D) D, ← Int.mul_assoc (a * b) 2 D]
      have p2 : a * b * 2 = 2 * a * b := by
        rw [Int.mul_comm (a * b) 2, ← Int.mul_assoc]
      rw [p1, p2]
    have e2 : a * b * ((a + b - D) * (2 * D - s2)) =
        (a + b - D) * (a * b * (2 * D - s2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * b) (a + b - D), Int.mul_assoc]
    omega
  omega

/-- Exact sum-of-squares algebraic identity for the cubic positivity certificate:
    `1 - 2x(1 - x^2) = (1 - x)^2 + x^2 (2x - 1)`. -/
theorem cubic_positivity_identity (D x : Int) :
    D * D * D - 2 * x * (D * D - x * x) =
      D * (D - x) * (D - x) + x * x * (2 * x - D) := by
  have h1 : D * (D - x) * (D - x) = D * D * D - 2 * D * D * x + D * x * x := by
    rw [Int.mul_sub D D x, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : D * x * D = D * D * x := by
      rw [Int.mul_assoc, Int.mul_comm x D, ← Int.mul_assoc]
    have c2 : D * D * x + D * D * x = 2 * D * D * x := by
      have : 2 * D = D + D := by omega
      rw [this, Int.add_mul, Int.add_mul]
    omega
  have h2 : x * x * (2 * x - D) = 2 * x * x * x - x * x * D := by
    rw [Int.mul_sub]
    have : x * x * (2 * x) = 2 * x * x * x := by
      rw [← Int.mul_assoc, Int.mul_comm (x * x) 2, ← Int.mul_assoc, Int.mul_assoc 2 x x]
    omega
  have h3 : 2 * x * (D * D - x * x) = 2 * x * D * D - 2 * x * x * x := by
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
  have c3 : 2 * x * D * D = 2 * D * D * x := by
    rw [Int.mul_assoc 2 x D, Int.mul_comm x D, ← Int.mul_assoc,
        Int.mul_assoc (2 * D) x D, Int.mul_comm x D, ← Int.mul_assoc]
  have c4 : x * x * D = D * x * x := by
    rw [Int.mul_comm (x * x) D, ← Int.mul_assoc]
  omega

/-- Strict positivity of `D^3 - 2x(D^2 - x^2)` for all `D > 0` and `D/2 ≤ x ≤ D`. -/
theorem cubic_positivity_certificate (D x : Int)
    (hD : 0 < D) (hxD : x ≤ D) (h2x : D ≤ 2 * x) :
    0 < D * D * D - 2 * x * (D * D - x * x) := by
  rw [cubic_positivity_identity D x]
  have hterm1 : 0 ≤ D * (D - x) * (D - x) := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by omega) (sq_nonneg (D - x))
  have hterm2 : 0 ≤ x * x * (2 * x - D) :=
    Int.mul_nonneg (sq_nonneg x) (by omega)
  by_cases hlt : x < D
  · have hpos1 : 0 < D * (D - x) * (D - x) := by
      rw [Int.mul_assoc]
      exact Int.mul_pos hD (Int.mul_pos (by omega) (by omega))
    omega
  · have heq : x = D := by omega
    subst heq
    have hpos2 : 0 < x * x * (2 * x - x) :=
      Int.mul_pos (Int.mul_pos hD hD) (by omega)
    omega

/-- Algebraic core of Theorem 1(a): for all `D > 0` and `0 ≤ y ≤ x ≤ D` with `x + y ≤ D`,
    `(D + x) * (D^2 - D*x - D*y + 2*x*y) ≤ D^3`, proving `L(X) ≤ 6 + 2 / (1 + x) ≤ 6 + 2 / d`. -/
theorem self_perimeter_distance_main_ineq (D x y : Int)
    (hD : 0 < D) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxD : x ≤ D) (hxy : x + y ≤ D) :
    (D + x) * (D * D - D * x - D * y + 2 * x * y) ≤ D * D * D := by
  have hx0 : 0 ≤ x := by omega
  have hDx : 0 < D + x := by omega
  by_cases hhalf : 2 * x ≤ D
  · -- Case 1: x ≤ D/2
    have h1 : D * D - D * x - D * y + 2 * x * y ≤ D * (D - x) := by
      have hnn : 0 ≤ y * (D - 2 * x) := Int.mul_nonneg hy0 (by omega)
      have e1 : D * (D - x) = D * D - D * x := Int.mul_sub D D x
      have e2 : y * (D - 2 * x) = y * D - y * (2 * x) := Int.mul_sub y D (2 * x)
      have c1 : y * D = D * y := Int.mul_comm y D
      have c2 : y * (2 * x) = 2 * x * y := by
        rw [Int.mul_comm y (2 * x)]
      omega
    have h2 : (D + x) * (D * D - D * x - D * y + 2 * x * y) ≤ (D + x) * (D * (D - x)) := by
      have : 0 ≤ (D + x) * (D * (D - x) - (D * D - D * x - D * y + 2 * x * y)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at this
      omega
    have h3 : (D + x) * (D * (D - x)) = D * D * D - D * x * x := by
      have e1 : (D + x) * (D * (D - x)) = D * ((D + x) * (D - x)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D + x) D, Int.mul_assoc]
      have e2 : (D + x) * (D - x) = D * D - x * x := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have : x * D = D * x := Int.mul_comm x D
        omega
      rw [e1, e2, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
    have h4 : 0 ≤ D * x * x := by
      rw [Int.mul_assoc]
      exact Int.mul_nonneg (by omega) (sq_nonneg x)
    omega
  · -- Case 2: x > D/2
    have h2x : D ≤ 2 * x := by omega
    have h1 : D * D - D * x - D * y + 2 * x * y ≤ 2 * x * (D - x) := by
      have hnn : 0 ≤ (D - x - y) * (2 * x - D) := Int.mul_nonneg (by omega) (by omega)
      have e1 : (D - x - y) * (2 * x - D) =
          2 * x * (D - x) - (D * D - D * x - D * y + 2 * x * y) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have c1 : D * (2 * x) = 2 * x * D := Int.mul_comm D (2 * x)
        have c2 : x * (2 * x) = 2 * x * x := by
          rw [Int.mul_comm x (2 * x), Int.mul_assoc]
        have c3 : x * D = D * x := Int.mul_comm x D
        have c4 : y * (2 * x) = 2 * x * y := Int.mul_comm y (2 * x)
        have c5 : y * D = D * y := Int.mul_comm y D
        omega
      omega
    have h2 : (D + x) * (D * D - D * x - D * y + 2 * x * y) ≤ (D + x) * (2 * x * (D - x)) := by
      have : 0 ≤ (D + x) * (2 * x * (D - x) - (D * D - D * x - D * y + 2 * x * y)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at this
      omega
    have h3 : (D + x) * (2 * x * (D - x)) = 2 * x * (D * D - x * x) := by
      have e1 : (D + x) * (2 * x * (D - x)) = (2 * x) * ((D + x) * (D - x)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D + x) (2 * x), Int.mul_assoc]
      have e2 : (D + x) * (D - x) = D * D - x * x := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have : x * D = D * x := Int.mul_comm x D
        omega
      rw [e1, e2]
    have hcub := cubic_positivity_certificate D x hD hxD h2x
    omega

/-- Strict inequality when `x > 0`, certifying the uniqueness of equality at `V ≅ ℓ_∞²`. -/
theorem self_perimeter_distance_strict (D x y : Int)
    (hD : 0 < D) (hy0 : 0 ≤ y) (hx0 : 0 < x) (hxD : x ≤ D) (hxy : x + y ≤ D) :
    (D + x) * (D * D - D * x - D * y + 2 * x * y) < D * D * D := by
  by_cases hhalf : 2 * x ≤ D
  · have h1 : D * D - D * x - D * y + 2 * x * y ≤ D * (D - x) := by
      have hnn : 0 ≤ y * (D - 2 * x) := Int.mul_nonneg hy0 (by omega)
      have e1 : D * (D - x) = D * D - D * x := Int.mul_sub D D x
      have e2 : y * (D - 2 * x) = y * D - y * (2 * x) := Int.mul_sub y D (2 * x)
      have c1 : y * D = D * y := Int.mul_comm y D
      have c2 : y * (2 * x) = 2 * x * y := Int.mul_comm y (2 * x)
      omega
    have h2 : (D + x) * (D * D - D * x - D * y + 2 * x * y) ≤ (D + x) * (D * (D - x)) := by
      have : 0 ≤ (D + x) * (D * (D - x) - (D * D - D * x - D * y + 2 * x * y)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at this
      omega
    have h3 : (D + x) * (D * (D - x)) = D * D * D - D * x * x := by
      have e1 : (D + x) * (D * (D - x)) = D * ((D + x) * (D - x)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D + x) D, Int.mul_assoc]
      have e2 : (D + x) * (D - x) = D * D - x * x := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have : x * D = D * x := Int.mul_comm x D
        omega
      rw [e1, e2, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
    have hpos : 0 < D * x * x := by
      rw [Int.mul_assoc]
      exact Int.mul_pos hD (Int.mul_pos hx0 hx0)
    omega
  · have h2x : D ≤ 2 * x := by omega
    have h1 : D * D - D * x - D * y + 2 * x * y ≤ 2 * x * (D - x) := by
      have hnn : 0 ≤ (D - x - y) * (2 * x - D) := Int.mul_nonneg (by omega) (by omega)
      have e1 : (D - x - y) * (2 * x - D) =
          2 * x * (D - x) - (D * D - D * x - D * y + 2 * x * y) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have c1 : D * (2 * x) = 2 * x * D := Int.mul_comm D (2 * x)
        have c2 : x * (2 * x) = 2 * x * x := by
          rw [Int.mul_comm x (2 * x), Int.mul_assoc]
        have c3 : x * D = D * x := Int.mul_comm x D
        have c4 : y * (2 * x) = 2 * x * y := Int.mul_comm y (2 * x)
        have c5 : y * D = D * y := Int.mul_comm y D
        omega
      omega
    have h2 : (D + x) * (D * D - D * x - D * y + 2 * x * y) ≤ (D + x) * (2 * x * (D - x)) := by
      have : 0 ≤ (D + x) * (2 * x * (D - x) - (D * D - D * x - D * y + 2 * x * y)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at this
      omega
    have h3 : (D + x) * (2 * x * (D - x)) = 2 * x * (D * D - x * x) := by
      have e1 : (D + x) * (2 * x * (D - x)) = (2 * x) * ((D + x) * (D - x)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D + x) (2 * x), Int.mul_assoc]
      have e2 : (D + x) * (D - x) = D * D - x * x := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have : x * D = D * x := Int.mul_comm x D
        omega
      rw [e1, e2]
    have hcub := cubic_positivity_certificate D x hD hxD h2x
    omega

/-! ### Theorem 1(b)–(c): Trace Duality Bound and Exact Projection-to-Distance Rearrangement -/

/-- Discrete trace-duality aggregation step (Theorem 1(b)):
    if `m i ≤ lam * u i` for all `i : Fin r`, then `∑ m i ≤ lam * ∑ u i`. -/
theorem trace_duality_2d_bound (r : Nat) (u m : Fin r → Int) (lam : Int)
    (h : ∀ i, m i ≤ lam * u i) :
    finSum r m ≤ lam * finSum r u := by
  have h1 := finSum_le_finSum r m (fun i => lam * u i) h
  rw [finSum_mul_left r lam u] at h1
  exact h1

/-- Exact algebraic rearrangement for Theorem 1(c):
    `λ ≥ 4d / (3d + 1)` and `λ < 4/3` imply `d ≤ λ / (4 - 3λ)` (cleared by denominator `D > 0`). -/
theorem projection_to_bm_rearrangement (D lam d : Int)
    (hproj : 4 * d * D ≤ lam * (3 * d + D)) :
    d * (4 * D - 3 * lam) ≤ lam * D := by
  have h1 : lam * (3 * d + D) = 3 * lam * d + lam * D := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm lam 3, Int.mul_assoc]
  have h2 : d * (4 * D - 3 * lam) = 4 * d * D - 3 * lam * d := by
    rw [Int.mul_sub]
    have c1 : d * (4 * D) = 4 * d * D := by
      rw [← Int.mul_assoc, Int.mul_comm d 4]
    have c2 : d * (3 * lam) = 3 * lam * d := by
      rw [Int.mul_comm d (3 * lam)]
    omega
  omega

/-- End-to-end combination of Theorem 1(a) (`L ≤ 6 + 2/d`) and Theorem 1(b) (`λ L ≥ 8`)
    into the Deręgowska--Lewandowska inequality `d (4 - 3λ) ≤ λ` (scaled by `D > 0`). -/
theorem self_perimeter_to_bm_distance (D L lam d : Int)
    (hD : 0 < D) (hlam0 : 0 ≤ lam) (hd0 : 0 < d)
    (hperim : L * d ≤ (6 * d + 2 * D) * D)
    (htrace : 8 * D * D ≤ lam * L) :
    d * (4 * D - 3 * lam) ≤ lam * D := by
  have hstep1 : 8 * D * D * d ≤ lam * (L * d) := by
    have : 0 ≤ (lam * L - 8 * D * D) * d := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_assoc] at this
    omega
  have hstep2 : lam * (L * d) ≤ lam * ((6 * d + 2 * D) * D) := by
    have : 0 ≤ lam * ((6 * d + 2 * D) * D - L * d) := Int.mul_nonneg hlam0 (by omega)
    rw [Int.mul_sub] at this
    omega
  have hcomb : (2 * D) * (4 * d * D) ≤ (2 * D) * (lam * (3 * d + D)) := by
    have el : (2 * D) * (4 * d * D) = 8 * D * D * d := by
      have a1 : (2 * D) * (4 * d * D) = 2 * 4 * D * D * d := by
        rw [Int.mul_assoc 2 D (4 * d * D), Int.mul_comm D (4 * d * D),
            ← Int.mul_assoc 2 (4 * d * D) D]
        have : 4 * d * D = 4 * D * d := by
          rw [Int.mul_assoc, Int.mul_comm d D, ← Int.mul_assoc]
        rw [this]
        have : 2 * (4 * D * d) * D = (2 * 4) * D * D * d := by
          simp only [Int.mul_assoc]
          have : D * (d * D) = D * (D * d) := by rw [Int.mul_comm d D]
          rw [this]
        exact this
      have a2 : 2 * 4 = (8 : Int) := rfl
      rw [a1, a2]
    have er : (2 * D) * (lam * (3 * d + D)) = lam * ((6 * d + 2 * D) * D) := by
      have a1 : (6 * d + 2 * D) * D = 2 * D * (3 * d + D) := by
        rw [Int.add_mul, Int.mul_add]
        have b1 : 2 * D * (3 * d) = 6 * d * D := by
          rw [Int.mul_assoc 2 D (3 * d), Int.mul_comm D (3 * d), ← Int.mul_assoc,
              ← Int.mul_assoc]
          have : 2 * 3 = (6 : Int) := rfl
          rw [this]
        have b2 : 2 * D * D = 2 * D * D := rfl
        omega
      rw [a1, ← Int.mul_assoc, Int.mul_comm (2 * D) lam, Int.mul_assoc]
    omega
  have hproj : 4 * d * D ≤ lam * (3 * d + D) :=
    le_of_mul_le_mul_left_pos (by omega : 0 < 2 * D) hcomb
  exact projection_to_bm_rearrangement D lam d hproj

/-! ### Theorem 2: Direct Self-Contained Codimension-1 Bound `λ(ker f) ≥ 2 - 2‖f‖_∞` -/

/-- Row-wise `ℓ₁`-norm lower bound for any projection `P = I - y ⊗ f` onto `ker(f)`.
    Scaled by `D = ‖f‖₁ > 0` and `E > 0` (denominator of `y`). -/
theorem codim1_row_lower_bound (D E M fi yi : Int)
    (hfiM : (Int.natAbs fi : Int) ≤ M) :
    D * E + (Int.natAbs yi : Int) * (D - 2 * M) ≤
      (Int.natAbs (D * E - yi * fi) : Int) + (Int.natAbs yi : Int) * (D - (Int.natAbs fi : Int)) := by
  have hyi_nn : (0 : Int) ≤ (Int.natAbs yi : Int) := Int.ofNat_nonneg _
  have hge := natAbs_ge_self (D * E - yi * fi)
  have hmul := mul_le_natAbs_mul yi fi
  have h1 : D * E - (Int.natAbs yi : Int) * (Int.natAbs fi : Int) ≤
      (Int.natAbs (D * E - yi * fi) : Int) := by omega
  have h2 : (Int.natAbs yi : Int) * (Int.natAbs fi : Int) ≤ (Int.natAbs yi : Int) * M := by
    have : 0 ≤ (Int.natAbs yi : Int) * (M - (Int.natAbs fi : Int)) :=
      Int.mul_nonneg hyi_nn (by omega)
    rw [Int.mul_sub] at this
    omega
  have h3 : (Int.natAbs yi : Int) * (D - 2 * M) =
      (Int.natAbs yi : Int) * D - 2 * ((Int.natAbs yi : Int) * M) := by
    rw [Int.mul_sub]
    have : (Int.natAbs yi : Int) * (2 * M) = 2 * ((Int.natAbs yi : Int) * M) := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.natAbs yi : Int) 2, Int.mul_assoc]
    omega
  have h4 : (Int.natAbs yi : Int) * (D - (Int.natAbs fi : Int)) =
      (Int.natAbs yi : Int) * D - (Int.natAbs yi : Int) * (Int.natAbs fi : Int) :=
    Int.mul_sub _ _ _
  omega

/-- Complete finite-dimensional proof of `λ(ker f) ≥ 2 - 2‖f‖_∞` over `Fin N`!
    Here `f : Fin N → Int` has `∑ |f_i| = D > 0` and `|f_i| ≤ M < D/2`,
    `y : Fin N → Int` satisfies `∑ f_i y_i = D * E` (`E > 0`),
    and every row `ℓ₁`-norm of `I - y ⊗ f` is at most `lam * E`.
    Conclusion: `2 * D - 2 * M ≤ lam`. -/
theorem codim1_projection_lower_bound (N : Nat) (D E M lam : Int)
    (f y : Fin N → Int)
    (hD : 0 < D) (hE : 0 < E) (hMhalf : 2 * M < D)
    (hf_norm : finSum N (fun i => (Int.natAbs (f i) : Int)) = D)
    (hf_max : ∀ i, (Int.natAbs (f i) : Int) ≤ M)
    (hfy : finSum N (fun i => f i * y i) = D * E)
    (hrow : ∀ i, (Int.natAbs (D * E - y i * f i) : Int) +
      (Int.natAbs (y i) : Int) * (D - (Int.natAbs (f i) : Int)) ≤ lam * E) :
    2 * D - 2 * M ≤ lam := by
  -- Step 1: For every i, |y_i| * (D - 2M) ≤ (lam - D) * E
  have hcoord : ∀ i, (Int.natAbs (f i) : Int) * ((Int.natAbs (y i) : Int) * (D - 2 * M)) ≤
      (Int.natAbs (f i) : Int) * ((lam - D) * E) := by
    intro i
    have hlb := codim1_row_lower_bound D E M (f i) (y i) (hf_max i)
    have hri := hrow i
    have hsub : (Int.natAbs (y i) : Int) * (D - 2 * M) ≤ (lam - D) * E := by
      rw [Int.sub_mul]
      omega
    have : 0 ≤ (Int.natAbs (f i) : Int) *
        ((lam - D) * E - (Int.natAbs (y i) : Int) * (D - 2 * M)) :=
      Int.mul_nonneg (Int.ofNat_nonneg _) (by omega)
    rw [Int.mul_sub] at this
    omega
  -- Step 2: Sum over i : Fin N
  have hsum := finSum_le_finSum N
    (fun i => (Int.natAbs (f i) : Int) * ((Int.natAbs (y i) : Int) * (D - 2 * M)))
    (fun i => (Int.natAbs (f i) : Int) * ((lam - D) * E))
    hcoord
  have hrhs : finSum N (fun i => (Int.natAbs (f i) : Int) * ((lam - D) * E)) =
      D * ((lam - D) * E) := by
    rw [finSum_mul_right N ((lam - D) * E) (fun i => (Int.natAbs (f i) : Int)), hf_norm]
  have hlhs_eq : finSum N (fun i => (Int.natAbs (f i) : Int) * ((Int.natAbs (y i) : Int) * (D - 2 * M))) =
      finSum N (fun i => (Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int)) * (D - 2 * M) := by
    have hfun : (fun i => (Int.natAbs (f i) : Int) * ((Int.natAbs (y i) : Int) * (D - 2 * M))) =
        (fun i => ((Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int)) * (D - 2 * M)) := by
      funext i; rw [Int.mul_assoc]
    rw [hfun, finSum_mul_right]
  -- Step 3: D * E = ∑ f_i y_i ≤ ∑ |f_i| |y_i|
  have hfy_le : D * E ≤ finSum N (fun i => (Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int)) := by
    rw [← hfy]
    exact finSum_le_finSum N (fun i => f i * y i)
      (fun i => (Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int))
      (fun i => mul_le_natAbs_mul (f i) (y i))
  -- Step 4: Multiply by (D - 2M) > 0 and cancel D * E > 0
  have hstep4 : (D * E) * (D - 2 * M) ≤
      finSum N (fun i => (Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int)) * (D - 2 * M) := by
    have : 0 ≤ (finSum N (fun i => (Int.natAbs (f i) : Int) * (Int.natAbs (y i) : Int)) - D * E) *
        (D - 2 * M) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at this
    omega
  have hcomb : (D * E) * (D - 2 * M) ≤ (D * E) * (lam - D) := by
    have e1 : D * ((lam - D) * E) = (D * E) * (lam - D) := by
      rw [Int.mul_comm (lam - D) E, ← Int.mul_assoc]
    omega
  have hcancel : D - 2 * M ≤ lam - D :=
    le_of_mul_le_mul_left_pos (Int.mul_pos hD hE) hcomb
  omega

/-- Strict sharpness of Theorem 2 over Deręgowska--Lewandowska's bound on `(1, 4/3)`:
    `λ / (2 - λ) < λ / (4 - 3λ)` in cleared denominators. -/
theorem codim1_sharper_than_conj (D lam : Int)
    (hD : 0 < D) (hgt1 : D < lam) (hlt43 : 3 * lam < 4 * D) :
    0 < 4 * D - 3 * lam ∧
    4 * D - 3 * lam < 2 * D - lam ∧
    lam * (4 * D - 3 * lam) < lam * (2 * D - lam) := by
  refine ⟨by omega, by omega, ?_⟩
  have : 0 < lam * ((2 * D - lam) - (4 * D - 3 * lam)) :=
    Int.mul_pos (by omega) (by omega)
  rw [Int.mul_sub] at this
  omega

/-! ### Theorem 4: Exact Symmetric-Octagon Family `O(s)` -/

/-- Positivity of the denominator `s^2 - 2sD + 2D^2` for all `D > 0` and all `s`. -/
theorem octagon_denom_pos (D s : Int) (hD : 0 < D) :
    0 < s * s - 2 * s * D + 2 * D * D := by
  have hid : s * s - 2 * s * D + 2 * D * D = (s - D) * (s - D) + D * D := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : D * s = s * D := Int.mul_comm D s
    have c2 : 2 * s * D = s * D + s * D := by
      have : 2 * s = s + s := by omega
      rw [this, Int.add_mul]
    have c3 : 2 * D * D = D * D + D * D := by
      have : 2 * D = D + D := by omega
      rw [this, Int.add_mul]
    omega
  have h1 : 0 ≤ (s - D) * (s - D) := sq_nonneg (s - D)
  have h2 : 0 < D * D := Int.mul_pos hD hD
  omega

/-- Strict universal bound `λ(O(s)) < 4/3` for ALL real `s` (`4s^2 - 11sD + 8D^2 > 0`). -/
theorem octagon_lam_lt_four_thirds (D s : Int) (hD : 0 < D) :
    3 * (s * D) < 4 * (s * s - 2 * s * D + 2 * D * D) := by
  have hid : 16 * (4 * (s * s - 2 * s * D + 2 * D * D) - 3 * (s * D)) =
      (8 * s - 11 * D) * (8 * s - 11 * D) + 7 * (D * D) := by
    have e1 : (8 * s - 11 * D) * (8 * s - 11 * D) =
        64 * (s * s) - 176 * (s * D) + 121 * (D * D) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 8 * s * (8 * s) = 64 * (s * s) := by
        rw [Int.mul_assoc 8 s (8 * s), Int.mul_comm s (8 * s), ← Int.mul_assoc, ← Int.mul_assoc]
        have : 8 * 8 = (64 : Int) := rfl
        rw [this, Int.mul_assoc]
      have a2 : 8 * s * (11 * D) = 88 * (s * D) := by
        rw [Int.mul_assoc 8 s (11 * D), Int.mul_comm s (11 * D), ← Int.mul_assoc, ← Int.mul_assoc]
        have : 8 * 11 = (88 : Int) := rfl
        rw [this, Int.mul_assoc, Int.mul_comm D s]
      have a3 : 11 * D * (8 * s) = 88 * (s * D) := by
        rw [Int.mul_assoc 11 D (8 * s), Int.mul_comm D (8 * s), ← Int.mul_assoc, ← Int.mul_assoc]
        have : 11 * 8 = (88 : Int) := rfl
        rw [this, Int.mul_assoc]
      have a4 : 11 * D * (11 * D) = 121 * (D * D) := by
        rw [Int.mul_assoc 11 D (11 * D), Int.mul_comm D (11 * D), ← Int.mul_assoc, ← Int.mul_assoc]
        have : 11 * 11 = (121 : Int) := rfl
        rw [this, Int.mul_assoc]
      omega
    have e2 : 16 * (4 * (s * s - 2 * s * D + 2 * D * D) - 3 * (s * D)) =
        64 * (s * s) - 176 * (s * D) + 128 * (D * D) := by
      have c1 : 2 * s * D = 2 * (s * D) := Int.mul_assoc 2 s D
      have c2 : 2 * D * D = 2 * (D * D) := Int.mul_assoc 2 D D
      rw [c1, c2]
      omega
    omega
  have h1 : 0 ≤ (8 * s - 11 * D) * (8 * s - 11 * D) := sq_nonneg (8 * s - 11 * D)
  have h2 : 0 < 7 * (D * D) := Int.mul_pos (by omega) (Int.mul_pos hD hD)
  omega

/-- Exact identity `λ(O(s)) * L(O(s)*) = 8` for all `s` and `D`. -/
theorem octagon_lam_times_perim_eq_eight (D s : Int) :
    (s * D) * (8 * (s * s - 2 * s * D + 2 * D * D)) =
      8 * D * (s * (s * s - 2 * s * D + 2 * D * D)) := by
  have h1 : (s * D) * 8 = 8 * D * s := by
    rw [Int.mul_comm (s * D) 8, Int.mul_comm s D, ← Int.mul_assoc]
  rw [← Int.mul_assoc, h1, Int.mul_assoc (8 * D)]

/-- Verification of the explicit symmetric projection matrix onto `O(s)`
    (scaled by `Δ = s^2 - 2sD + 2D^2` with `α = s(s - D)`, `2β = s(2D - s)`):
    projection identity `α + 2β/s = 1`, Row 1/2 norm `α + 2β = sD`, Row 3/4 norm `(2α + 2β)/s = D`. -/
theorem octagon_projection_matrix_identities (D s : Int) :
    let Δ := s * s - 2 * s * D + 2 * D * D
    let α := s * (s - D)
    let twoβ := s * (2 * D - s)
    (α * s + twoβ * D = Δ * s) ∧
    (α + twoβ = s * D) ∧
    (2 * α + twoβ = s * s) := by
  dsimp only
  have hα : s * (s - D) = s * s - s * D := Int.mul_sub s s D
  have h2β : s * (2 * D - s) = 2 * s * D - s * s := by
    rw [Int.mul_sub]
    have : s * (2 * D) = 2 * s * D := by
      rw [← Int.mul_assoc, Int.mul_comm s 2]
    omega
  have h2sD : 2 * s * D = s * D + s * D := by
    have : 2 * s = s + s := by omega
    rw [this, Int.add_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hα, h2β, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have c1 : 2 * s * D * D = 2 * D * D * s := by
      rw [Int.mul_assoc 2 s D, Int.mul_comm s D, ← Int.mul_assoc,
          Int.mul_assoc (2 * D) s D, Int.mul_comm s D, ← Int.mul_assoc]
    have c2 : s * D * s = s * s * D := by
      rw [Int.mul_assoc, Int.mul_comm D s, ← Int.mul_assoc]
    have c3 : 2 * s * D * s = 2 * s * s * D := by
      rw [Int.mul_assoc 2 s D, Int.mul_assoc 2 (s * D) s, c2, ← Int.mul_assoc, ← Int.mul_assoc]
    have c4 : 2 * s * s * D = s * s * D + s * s * D := by
      have : 2 * s = s + s := by omega
      rw [this, Int.add_mul, Int.add_mul]
    omega
  · omega
  · omega

/-- Exact distance comparison `2/s ≤ λ(O(s)) / (2 - λ(O(s)))` for all `s ∈ [4/3, 2]`
    (covering `s ∈ [√2, 2]` since `√2 > 4/3`). -/
theorem octagon_dist_le_codim1_bound (D s : Int)
    (hlow : 4 * D ≤ 3 * s) (hhigh : s ≤ 2 * D) :
    2 * (2 * s * s - 5 * s * D + 4 * D * D) ≤ s * s := by
  have hid : s * s - 2 * (2 * s * s - 5 * s * D + 4 * D * D) =
      (3 * s - 4 * D) * (2 * D - s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 3 * s * (2 * D) = 6 * s * D := by
      rw [Int.mul_assoc 3 s (2 * D), Int.mul_comm s (2 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 3 * 2 = (6 : Int) := rfl
      rw [this, Int.mul_assoc, Int.mul_comm D s, ← Int.mul_assoc]
    have c2 : 3 * s * s = 3 * (s * s) := Int.mul_assoc 3 s s
    have c3 : 4 * D * (2 * D) = 8 * (D * D) := by
      rw [Int.mul_assoc 4 D (2 * D), Int.mul_comm D (2 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 4 * 2 = (8 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c4 : 4 * D * s = 4 * s * D := by
      rw [Int.mul_assoc, Int.mul_comm D s, ← Int.mul_assoc]
    have c5 : 2 * s * s = 2 * (s * s) := Int.mul_assoc 2 s s
    have c6 : 4 * D * D = 4 * (D * D) := Int.mul_assoc 4 D D
    have c7 : 5 * s * D = 5 * (s * D) := Int.mul_assoc 5 s D
    have c8 : 6 * s * D = 6 * (s * D) := Int.mul_assoc 6 s D
    have c9 : 4 * s * D = 4 * (s * D) := Int.mul_assoc 4 s D
    omega
  have hnn : 0 ≤ (3 * s - 4 * D) * (2 * D - s) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Positivity of `2 - λ(O(s))` denominator `2s^2 - 5sD + 4D^2 > 0` for all `D > 0`. -/
theorem octagon_two_minus_lam_pos (D s : Int) (hD : 0 < D) :
    0 < 2 * s * s - 5 * s * D + 4 * D * D := by
  have hid : 8 * (2 * s * s - 5 * s * D + 4 * D * D) =
      (4 * s - 5 * D) * (4 * s - 5 * D) + 7 * (D * D) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 4 * s * (4 * s) = 16 * (s * s) := by
      rw [Int.mul_assoc 4 s (4 * s), Int.mul_comm s (4 * s), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 4 * 4 = (16 : Int) := rfl
      rw [this, Int.mul_assoc]
    have a2 : 4 * s * (5 * D) = 20 * (s * D) := by
      rw [Int.mul_assoc 4 s (5 * D), Int.mul_comm s (5 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 4 * 5 = (20 : Int) := rfl
      rw [this, Int.mul_assoc, Int.mul_comm D s]
    have a3 : 5 * D * (4 * s) = 20 * (s * D) := by
      rw [Int.mul_assoc 5 D (4 * s), Int.mul_comm D (4 * s), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 5 * 4 = (20 : Int) := rfl
      rw [this, Int.mul_assoc]
    have a4 : 5 * D * (5 * D) = 25 * (D * D) := by
      rw [Int.mul_assoc 5 D (5 * D), Int.mul_comm D (5 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 5 * 5 = (25 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c1 : 2 * s * s = 2 * (s * s) := Int.mul_assoc 2 s s
    have c2 : 5 * s * D = 5 * (s * D) := Int.mul_assoc 5 s D
    have c3 : 4 * D * D = 4 * (D * D) := Int.mul_assoc 4 D D
    omega
  have h1 : 0 ≤ (4 * s - 5 * D) * (4 * s - 5 * D) := sq_nonneg (4 * s - 5 * D)
  have h2 : 0 < 7 * (D * D) := Int.mul_pos (by omega) (Int.mul_pos hD hD)
  omega

/-! ### Theorem 3(b): Diagonally-Dominant Annihilator Pivot Bound & Perturbation Stability -/

/-- Reverse triangle inequality bound for diagonally-dominant pivot rows (Theorem 3(b)):
    if `|a_rr| * xMax - offDiag * xMax ≤ rhs`, where `δ = |a_rr| - offDiag > 0`,
    then `δ * xMax ≤ rhs`. -/
theorem diag_dominant_pivot_step (diagAbs offDiag xMax rhs : Int)
    (hdom : diagAbs * xMax - offDiag * xMax ≤ rhs) :
    (diagAbs - offDiag) * xMax ≤ rhs := by
  rw [Int.sub_mul]
  exact hdom

/-- Perturbation stability bound for Theorem 3(b): if `‖Φ(x) - x‖ ≤ (θ/D) ‖x‖`
    with `0 ≤ θ < D`, then `(D - θ) ‖x‖ ≤ D ‖Φ(x)‖ ≤ (D + θ) ‖x‖`,
    yielding `d(V, V₀) ≤ (D + θ) / (D - θ)`. -/
theorem perturbation_bm_stability (D theta normX normY diff : Int)
    (hD : 0 < D)
    (hdiff_le : D * diff ≤ theta * normX)
    (htri_up : normY ≤ normX + diff)
    (htri_lo : normX ≤ normY + diff) :
    (D - theta) * normX ≤ D * normY ∧ D * normY ≤ (D + theta) * normX := by
  have hu : D * normY ≤ D * normX + D * diff := by
    have : 0 ≤ D * (normX + diff - normY) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_add] at this
    omega
  have hl : D * normX ≤ D * normY + D * diff := by
    have : 0 ≤ D * (normY + diff - normX) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_add] at this
    omega
  rw [Int.sub_mul, Int.add_mul]
  exact ⟨by omega, by omega⟩

/-! ### Stronger Linear Self-Perimeter Bound, Improvement Gap, and Circumscribed-Rectangle Refinement -/

/-- Exact circumscribed-rectangle corner norm bound (Lemma in Section 3):
    for `0 < a, b ≤ D` with `a + b = D + x`, we have `D * (D - a) ≤ b * (D - x)` and
    `D * (D - b) ≤ a * (D - x)`, and the corner norm satisfies
    `1 + (x + y)/2 + (1 - x)(x - y)/2 = 1 + x - x(x - y)/2` (cleared by `2 D^2`). -/
theorem circumscribed_rect_bm_bound (D a b x y : Int)
    (haD : a ≤ D) (hbD : b ≤ D)
    (hsum : a + b = D + x) (hx0 : 0 ≤ x) :
    D * (D - a) ≤ b * (D - x) ∧
    D * (D - b) ≤ a * (D - x) ∧
    D * (2 * D + x + y) + (D - x) * (x - y) =
      2 * D * D + 2 * D * x - x * (x - y) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnn : 0 ≤ x * (D - b) := Int.mul_nonneg hx0 (by omega)
    have hda : D - a = b - x := by omega
    rw [hda, Int.mul_sub D b x, Int.mul_sub b D x, Int.mul_sub x D b] at *
    have c1 : b * D = D * b := Int.mul_comm b D
    have c2 : b * x = x * b := Int.mul_comm b x
    have c3 : x * D = D * x := Int.mul_comm x D
    omega
  · have hnn : 0 ≤ x * (D - a) := Int.mul_nonneg hx0 (by omega)
    have hdb : D - b = a - x := by omega
    rw [hdb, Int.mul_sub D a x, Int.mul_sub a D x, Int.mul_sub x D a] at *
    have c1 : a * D = D * a := Int.mul_comm a D
    have c2 : a * x = x * a := Int.mul_comm a x
    have c3 : x * D = D * x := Int.mul_comm x D
    omega
  · rw [Int.sub_mul D x (x - y), Int.mul_add D (2 * D + x) y,
        Int.mul_add D (2 * D) x, Int.mul_sub D x y]
    have c1 : D * (2 * D) = 2 * D * D := by
      rw [← Int.mul_assoc, Int.mul_comm D 2]
    have c2 : 2 * D * x = D * x + D * x := by
      have : 2 * D = D + D := by omega
      rw [this, Int.add_mul]
    omega

/-- Strictly stronger linear self-perimeter bound `L(X) ≤ 10 - 2 d` (Theorem 1(a)):
    for all `D > 0`, `0 ≤ y ≤ x ≤ D` with `x + y ≤ D`, `d ≤ D + x`, and
    Asplund's bound `2 * d ≤ 3 * D`, we have
    `8 D^2 - 2 (D x + D y - 2 x y) ≤ 10 D^2 - 2 D d`. -/
theorem self_perimeter_linear_bound (D x y d : Int)
    (hD : 0 < D) (hy0 : 0 ≤ y) (hxy : x + y ≤ D)
    (hd1 : d ≤ D + x) (hdAsplund : 2 * d ≤ 3 * D) :
    8 * D * D - 2 * (D * x + D * y - 2 * x * y) ≤ 10 * D * D - 2 * D * d := by
  have a8 : 8 * D * D = 8 * (D * D) := Int.mul_assoc 8 D D
  have a10 : 10 * D * D = 10 * (D * D) := Int.mul_assoc 10 D D
  have a2D : 2 * D * D = 2 * (D * D) := Int.mul_assoc 2 D D
  have a2x : 2 * D * x = 2 * (D * x) := Int.mul_assoc 2 D x
  by_cases hhalf : 2 * x ≤ D
  · -- Case 1: x ≤ D/2
    have hnn1 : 0 ≤ y * (D - 2 * x) := Int.mul_nonneg hy0 (by omega)
    have e1 : y * (D - 2 * x) = D * y - 2 * x * y := by
      rw [Int.mul_sub, Int.mul_comm y D, Int.mul_comm y (2 * x)]
    have hnn2 : 0 ≤ 2 * D * (D + x - d) := Int.mul_nonneg (by omega) (by omega)
    have e2 : 2 * D * (D + x - d) = 2 * D * D + 2 * D * x - 2 * D * d := by
      rw [Int.mul_sub, Int.mul_add]
    omega
  · -- Case 2: x > D/2
    have hnn1 : 0 ≤ (D - x - y) * (2 * x - D) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (D - x - y) * (2 * x - D) =
        2 * x * (D - x) - (D * D - D * x - D * y + 2 * x * y) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have c1 : D * (2 * x) = 2 * x * D := Int.mul_comm D (2 * x)
      have c2 : x * (2 * x) = 2 * x * x := by
        rw [Int.mul_comm x (2 * x), Int.mul_assoc]
      have c3 : x * D = D * x := Int.mul_comm x D
      have c4 : y * (2 * x) = 2 * x * y := Int.mul_comm y (2 * x)
      have c5 : y * D = D * y := Int.mul_comm y D
      omega
    have hsq : 0 ≤ (2 * x - D) * (2 * x - D) := sq_nonneg (2 * x - D)
    have e2 : (2 * x - D) * (2 * x - D) = 4 * (x * x) - 4 * (D * x) + D * D := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : 2 * x * (2 * x) = 4 * (x * x) := by
        rw [Int.mul_assoc 2 x (2 * x), Int.mul_comm x (2 * x), ← Int.mul_assoc, ← Int.mul_assoc]
        have : 2 * 2 = (4 : Int) := rfl
        rw [this, Int.mul_assoc]
      have c2 : 2 * x * D = 2 * (D * x) := by
        rw [Int.mul_assoc, Int.mul_comm x D]
      have c3 : D * (2 * x) = 2 * (D * x) := by
        rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
      omega
    have e3 : 2 * x * (D - x) = 2 * (D * x) - 2 * (x * x) := by
      rw [Int.mul_sub, Int.mul_assoc 2 x D, Int.mul_comm x D, Int.mul_assoc 2 x x]
    have hnn3 : 0 ≤ D * (3 * D - 2 * d) := Int.mul_nonneg (by omega) (by omega)
    have e4 : D * (3 * D - 2 * d) = 3 * (D * D) - 2 * D * d := by
      rw [Int.mul_sub]
      have c1 : D * (3 * D) = 3 * (D * D) := by
        rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
      have c2 : D * (2 * d) = 2 * D * d := by
        rw [← Int.mul_assoc, Int.mul_comm D 2]
      omega
    omega

/-- Exact identity showing `10 - 2 d < 6 + 2 / d` for all `d > 1`:
    `(6 d + 2 D) D - (10 D - 2 d) d = 2 (d - D)^2`. -/
theorem linear_bound_strictly_tighter_than_hyperbolic (D d : Int) :
    (6 * d + 2 * D) * D - (10 * D - 2 * d) * d = 2 * ((d - D) * (d - D)) := by
  rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have c1 : 6 * d * D = 6 * (D * d) := by
    rw [Int.mul_assoc, Int.mul_comm d D]
  have c2 : 10 * D * d = 10 * (D * d) := Int.mul_assoc 10 D d
  have c3 : d * D = D * d := Int.mul_comm d D
  have c4 : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
  have c5 : 2 * D * D = 2 * (D * D) := Int.mul_assoc 2 D D
  omega

/-- Stronger 2D Banach--Mazur bound `d ≤ 5 - 4 / λ` and exact strict improvement identity
    `λ / (4 - 3λ) - (5 - 4/λ) = 16 (λ - 1)^2 / (λ (4 - 3λ)) > 0`. -/
theorem stronger_2d_bm_bound_and_gap (D L lam d : Int)
    (hlam0 : 0 < lam)
    (hperim : L ≤ 10 * D - 2 * d)
    (htrace : 8 * D * D ≤ lam * L) :
    d * lam ≤ (5 * lam - 4 * D) * D ∧
    lam * lam - (5 * lam - 4 * D) * (4 * D - 3 * lam) = 16 * ((lam - D) * (lam - D)) := by
  refine ⟨?_, ?_⟩
  · have h1 : lam * L ≤ lam * (10 * D - 2 * d) := by
      have : 0 ≤ lam * ((10 * D - 2 * d) - L) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at this
      omega
    have h2 : lam * (10 * D - 2 * d) = 10 * lam * D - 2 * (d * lam) := by
      rw [Int.mul_sub]
      have c1 : lam * (10 * D) = 10 * lam * D := by
        rw [← Int.mul_assoc, Int.mul_comm lam 10]
      have c2 : lam * (2 * d) = 2 * (d * lam) := by
        rw [← Int.mul_assoc, Int.mul_comm lam 2, Int.mul_assoc, Int.mul_comm lam d]
      omega
    have h3 : (5 * lam - 4 * D) * D = 5 * lam * D - 4 * D * D := Int.sub_mul (5 * lam) (4 * D) D
    have h4 : 10 * lam * D = 5 * lam * D + 5 * lam * D := by
      have : 10 * lam = 5 * lam + 5 * lam := by omega
      rw [this, Int.add_mul]
    have h5 : 8 * D * D = 4 * D * D + 4 * D * D := by
      have : 8 * D = 4 * D + 4 * D := by omega
      rw [this, Int.add_mul]
    omega
  · rw [Int.sub_mul (5 * lam) (4 * D), Int.mul_sub (5 * lam), Int.mul_sub (4 * D),
        Int.sub_mul lam D, Int.mul_sub lam, Int.mul_sub D,
        Int.mul_sub 16, Int.mul_sub 16, Int.mul_sub 16]
    have c1 : 5 * lam * (4 * D) = 20 * (lam * D) := by
      rw [Int.mul_assoc 5 lam (4 * D), Int.mul_comm lam (4 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 5 * 4 = (20 : Int) := rfl
      rw [this, Int.mul_assoc, Int.mul_comm D lam]
    have c2 : 5 * lam * (3 * lam) = 15 * (lam * lam) := by
      rw [Int.mul_assoc 5 lam (3 * lam), Int.mul_comm lam (3 * lam), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 5 * 3 = (15 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c3 : 4 * D * (4 * D) = 16 * (D * D) := by
      rw [Int.mul_assoc 4 D (4 * D), Int.mul_comm D (4 * D), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 4 * 4 = (16 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c4 : 4 * D * (3 * lam) = 12 * (lam * D) := by
      rw [Int.mul_assoc 4 D (3 * lam), Int.mul_comm D (3 * lam), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 4 * 3 = (12 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c5 : D * lam = lam * D := Int.mul_comm D lam
    omega

/-! ### Theorem 5: Hyperoctahedral Truncated Cubes `Q_m(s) ⊂ ℓ_∞^{m^2}` Phase Transition -/

/-- Universal Type-II row-norm lower bound for every `B_m`-equivariant projection onto `Q_m(s)`
    (`K = m - 1 ≥ 2`, `α/E + (2K D / s)(β/E) = 1`, i.e. `α s + 2 K D β = E s`):
    - Regime A (`2 K D ≤ (2 K - 1) s`, i.e. `s ≥ s_m^*`): `R₂ ≥ 2/s`, cleared as `2 E ≤ 2|α| + (4K - 2)|β|`.
    - Regime B (`(2 K - 1) s ≤ 2 K D`, i.e. `s ≤ s_m^*`): `R₂ ≥ (2K - 1)/K`, cleared as
      `(2K - 1) E s ≤ K D (2|α| + (4K - 2)|β|)`. -/
theorem hyperoctahedral_Qm_row2_lower_bound (K D E s alpha beta : Int)
    (hK : 2 ≤ K) (hD : 0 < D) (hs : 0 < s)
    (hproj : alpha * s + 2 * K * D * beta = E * s) :
    (2 * K * D ≤ (2 * K - 1) * s →
      2 * E ≤ 2 * (Int.natAbs alpha : Int) + (4 * K - 2) * (Int.natAbs beta : Int)) ∧
    ((2 * K - 1) * s ≤ 2 * K * D →
      (2 * K - 1) * E * s ≤
        K * D * (2 * (Int.natAbs alpha : Int) + (4 * K - 2) * (Int.natAbs beta : Int))) := by
  have ha : alpha ≤ (Int.natAbs alpha : Int) := natAbs_ge_self alpha
  have hb : beta ≤ (Int.natAbs beta : Int) := natAbs_ge_self beta
  have ha_nn : (0 : Int) ≤ (Int.natAbs alpha : Int) := Int.ofNat_nonneg _
  have hb_nn : (0 : Int) ≤ (Int.natAbs beta : Int) := Int.ofNat_nonneg _
  refine ⟨?_, ?_⟩
  · intro hregA
    have h1 : 2 * (alpha * s) ≤ 2 * ((Int.natAbs alpha : Int) * s) := by
      have : 0 ≤ 2 * (((Int.natAbs alpha : Int) - alpha) * s) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      rw [Int.sub_mul, Int.mul_sub] at this
      omega
    have h2 : 2 * (2 * K * D * beta) ≤ (4 * K - 2) * (Int.natAbs beta : Int) * s := by
      have h2a : 4 * K * D * beta ≤ 4 * K * D * (Int.natAbs beta : Int) := by
        have : 0 ≤ (4 * K * D) * ((Int.natAbs beta : Int) - beta) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        rw [Int.mul_sub] at this
        omega
      have h2b : 4 * K * D * (Int.natAbs beta : Int) ≤ (4 * K - 2) * s * (Int.natAbs beta : Int) := by
        have hmul2 : 4 * K * D ≤ (4 * K - 2) * s := by
          have e1 : (4 * K - 2) * s = 2 * ((2 * K - 1) * s) := by
            rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
            have : 4 * K = 2 * (2 * K) := by omega
            rw [this, Int.mul_assoc]
            omega
          have e2 : 4 * K * D = 2 * (2 * K * D) := by
            have : 4 * K = 2 * (2 * K) := by omega
            rw [this, Int.mul_assoc]
          omega
        have : 0 ≤ ((4 * K - 2) * s - 4 * K * D) * (Int.natAbs beta : Int) :=
          Int.mul_nonneg (by omega) hb_nn
        rw [Int.sub_mul] at this
        omega
      have c1 : 2 * (2 * K * D * beta) = 4 * K * D * beta := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
        have : 2 * 2 = (4 : Int) := rfl
        rw [this]
      have c2 : (4 * K - 2) * s * (Int.natAbs beta : Int) =
          (4 * K - 2) * (Int.natAbs beta : Int) * s := by
        rw [Int.mul_assoc, Int.mul_comm s (Int.natAbs beta : Int), ← Int.mul_assoc]
      omega
    have hcomb : (2 * E) * s ≤
        (2 * (Int.natAbs alpha : Int) + (4 * K - 2) * (Int.natAbs beta : Int)) * s := by
      rw [Int.add_mul]
      have c1 : (2 * E) * s = 2 * (E * s) := Int.mul_assoc 2 E s
      have c2 : 2 * (E * s) = 2 * (alpha * s) + 2 * (2 * K * D * beta) := by
        rw [← hproj, Int.mul_add]
      have c3 : 2 * ((Int.natAbs alpha : Int) * s) = 2 * (Int.natAbs alpha : Int) * s :=
        (Int.mul_assoc 2 _ s).symm
      omega
    exact le_of_mul_le_mul_right_pos hs hcomb
  · intro hregB
    have h1 : (2 * K - 1) * (alpha * s) ≤ 2 * K * D * (Int.natAbs alpha : Int) := by
      have h1a : (2 * K - 1) * s * alpha ≤ (2 * K - 1) * s * (Int.natAbs alpha : Int) := by
        have : 0 ≤ ((2 * K - 1) * s) * ((Int.natAbs alpha : Int) - alpha) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        rw [Int.mul_sub] at this
        omega
      have h1b : (2 * K - 1) * s * (Int.natAbs alpha : Int) ≤ 2 * K * D * (Int.natAbs alpha : Int) := by
        have : 0 ≤ (2 * K * D - (2 * K - 1) * s) * (Int.natAbs alpha : Int) :=
          Int.mul_nonneg (by omega) ha_nn
        rw [Int.sub_mul] at this
        omega
      have c1 : (2 * K - 1) * (alpha * s) = (2 * K - 1) * s * alpha := by
        rw [Int.mul_comm alpha s, ← Int.mul_assoc]
      omega
    have h2 : (2 * K - 1) * (2 * K * D * beta) ≤
        K * D * ((4 * K - 2) * (Int.natAbs beta : Int)) := by
      have h2a : ((2 * K - 1) * (2 * K * D)) * beta ≤
          ((2 * K - 1) * (2 * K * D)) * (Int.natAbs beta : Int) := by
        have : 0 ≤ ((2 * K - 1) * (2 * K * D)) * ((Int.natAbs beta : Int) - beta) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
        rw [Int.mul_sub] at this
        omega
      have c1 : (2 * K - 1) * (2 * K * D) = K * D * (4 * K - 2) := by
        rw [Int.mul_comm (2 * K - 1) (2 * K * D), Int.mul_assoc 2 K D,
            Int.mul_comm 2 (K * D), Int.mul_assoc (K * D) 2 (2 * K - 1)]
        have : 2 * (2 * K - 1) = 4 * K - 2 := by omega
        rw [this]
      rw [c1] at h2a
      have l1 : (2 * K - 1) * (2 * K * D * beta) = (K * D * (4 * K - 2)) * beta := by
        rw [← Int.mul_assoc (2 * K - 1) (2 * K * D) beta, c1]
      have r1 : K * D * ((4 * K - 2) * (Int.natAbs beta : Int)) =
          (K * D * (4 * K - 2)) * (Int.natAbs beta : Int) :=
        (Int.mul_assoc (K * D) (4 * K - 2) (Int.natAbs beta : Int)).symm
      omega
    have h3 : (2 * K - 1) * E * s =
        (2 * K - 1) * (alpha * s) + (2 * K - 1) * (2 * K * D * beta) := by
      rw [Int.mul_assoc, ← hproj, Int.mul_add]
    have h4 : K * D * (2 * (Int.natAbs alpha : Int) + (4 * K - 2) * (Int.natAbs beta : Int)) =
        2 * K * D * (Int.natAbs alpha : Int) + K * D * ((4 * K - 2) * (Int.natAbs beta : Int)) := by
      rw [Int.mul_add]
      have c1 : K * D * (2 * (Int.natAbs alpha : Int)) = 2 * K * D * (Int.natAbs alpha : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (K * D) 2, ← Int.mul_assoc]
      omega
    omega

/-- Attainment, strict phase-transition separation `2 K^2 < (2K - 1)^2` (so `R₁ < R₂` on the plateau),
    critical threshold `s_m^* < 3/2`, and exact distance chain `2/s ≤ λ/(2 - λ) ≤ λ/(4 - 3λ)`
    for all `m ≥ 3` (`K = m - 1 ≥ 2`) and `s ∈ (3/2, 2]`. -/
theorem hyperoctahedral_Qm_phase_and_distance_chain (K D s : Int)
    (hK : 2 ≤ K) (hD : 0 < D) (hlow : 3 * D < 2 * s) (hhigh : s ≤ 2 * D) :
    2 * K * K < (2 * K - 1) * (2 * K - 1) ∧
    2 * (2 * K) < 3 * (2 * K - 1) ∧
    2 * K * D < (2 * K - 1) * s ∧
    0 < 4 * s - 6 * D ∧
    2 * (2 * s - 2 * D) ≤ 2 * s ∧
    2 * (4 * s - 6 * D) ≤ 2 * (2 * s - 2 * D) := by
  have hsep : (2 * K - 1) * (2 * K - 1) - 2 * K * K = 2 * ((K - 1) * (K - 1)) - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * K * (2 * K) = 4 * (K * K) := by
      rw [Int.mul_assoc 2 K (2 * K), Int.mul_comm K (2 * K), ← Int.mul_assoc, ← Int.mul_assoc]
      have : 2 * 2 = (4 : Int) := rfl
      rw [this, Int.mul_assoc]
    have c2 : 2 * K * K = 2 * (K * K) := Int.mul_assoc 2 K K
    omega
  have hKm1 : 1 ≤ (K - 1) * (K - 1) := by
    have hpos : 0 ≤ (K - 2) * (K - 2) := sq_nonneg (K - 2)
    have h1 : (K - 1) * (K - 1) = (K - 2) * (K - 2) + 2 * K - 3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega
  have hcrit : 2 * K * D < (2 * K - 1) * s := by
    have h1 : 4 * K * D ≤ 3 * (2 * K - 1) * D - D := by
      have : 3 * (2 * K - 1) * D = (6 * K - 3) * D := by
        have : 3 * (2 * K - 1) = 6 * K - 3 := by omega
        rw [this]
      rw [this]
      have hnn : 0 ≤ (2 * K - 4) * D := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.sub_mul] at *
      have c1 : 6 * K * D = 4 * K * D + 2 * K * D := by
        have : 6 * K = 4 * K + 2 * K := by omega
        rw [this, Int.add_mul]
      have c2 : 3 * D = D + D + D := by omega
      have c3 : 4 * D = D + D + D + D := by omega
      omega
    have h2 : 3 * (2 * K - 1) * D < 2 * (2 * K - 1) * s := by
      have : 0 < (2 * K - 1) * (2 * s - 3 * D) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at this
      have c1 : (2 * K - 1) * (2 * s) = 2 * (2 * K - 1) * s := by
        rw [← Int.mul_assoc, Int.mul_comm (2 * K - 1) 2]
      have c2 : (2 * K - 1) * (3 * D) = 3 * (2 * K - 1) * D := by
        rw [← Int.mul_assoc, Int.mul_comm (2 * K - 1) 3]
      omega
    have c3 : 4 * K * D = 2 * (2 * K * D) := by
      have : 4 * K = 2 * (2 * K) := by omega
      rw [this, Int.mul_assoc]
    have c4 : 2 * (2 * K - 1) * s = 2 * ((2 * K - 1) * s) := Int.mul_assoc 2 (2 * K - 1) s
    omega
  refine ⟨by omega, by omega, hcrit, by omega, by omega, by omega⟩

end BanachProjection
