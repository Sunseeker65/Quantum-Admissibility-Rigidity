module

public import Mathlib

@[expose] public section

/-!
# Quantum Admissibility Rigidity (QAR)
Version 0.1 — 2026-12-12
Stephan U. Breu / OpenAI GPT-6.2

Independent algebraic kernel. No SAP imports and no changes to SAP.

The analytic obligations are explicitly represented by `PoleModel`:
* a real-linear principal-part observation on a suitable vector space;
* integral normalized double-pole coefficients for admissible potentials;
* equality of all such coefficients for two admissible potentials implies
  that their difference belongs to the designated trivial subspace;
* trivial directions have zero observations.

The intended analytic instantiation uses meromorphic continuations of
finite-gap Schrödinger potentials, normalized double-pole coefficients,
finite-order theta functions and Hadamard factorization. That instantiation,
its SAP transfer, and its physical interpretation are NOT proved by this file.
All theorems below are conditional only on their displayed hypotheses.
No additional axioms, opaque proofs, sorry, or admitted lemmas are used.
-/

namespace QAR

/-- Normalized Laurent coefficient is an integer. -/
def Integral (x : ℝ) : Prop := ∃ n : ℤ, x = (n : ℝ)

/-- A ratio with no representation as a quotient of integers.
This is the elementary arithmetic form of irrationality needed here. -/
def NoIntRatio (r : ℝ) : Prop :=
  ∀ a b : ℤ, b ≠ 0 → r * (b : ℝ) ≠ (a : ℝ)

section Arithmetic

theorem integral_zero : Integral 0 := ⟨0, by norm_num⟩

theorem integral_add {x y : ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [ha, hb, Int.cast_add]

theorem integral_sub {x y : ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  rw [ha, hb, Int.cast_sub]

theorem integral_neg {x : ℝ} (hx : Integral x) : Integral (-x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨-a, by rw [ha, Int.cast_neg]⟩

theorem integral_mul {x y : ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by rw [ha, hb, Int.cast_mul]⟩

theorem integral_abs_ge_one {x : ℝ} (hx : Integral x) (hn : x ≠ 0) :
    1 ≤ |x| := by
  obtain ⟨a, ha⟩ := hx
  have hna : a ≠ 0 := by
    intro h
    apply hn
    rw [ha, h]
    norm_num
  rcases lt_or_gt_of_ne hna with hneg | hpos
  · have hz : a ≤ -1 := by omega
    have hr : (a : ℝ) ≤ -1 := by exact_mod_cast hz
    rw [ha, abs_of_nonpos (by linarith : (a : ℝ) ≤ 0)]
    linarith
  · have hz : 1 ≤ a := by omega
    have hr : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hz
    rw [ha, abs_of_nonneg (by linarith : 0 ≤ (a : ℝ))]
    exact hr

theorem integral_small_zero {x : ℝ} (hx : Integral x) (h : |x| < 1) :
    x = 0 := by
  by_contra hn
  exact (not_lt_of_ge (integral_abs_ge_one hx hn)) h

theorem integral_distinct_separated {x y : ℝ} (hx : Integral x)
    (hy : Integral y) (hne : x ≠ y) : 1 ≤ |x - y| :=
  integral_abs_ge_one (integral_sub hx hy) (sub_ne_zero.mpr hne)

/-- The integer obstruction behind the three-parameter theorem. -/
theorem integral_irrational_product_zero {r x : ℝ}
    (hr : NoIntRatio r) (hx : Integral x) (hp : Integral (r * x)) :
    x = 0 := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨a, ha⟩ := hp
  by_contra hn
  have hbne : b ≠ 0 := by
    intro h
    apply hn
    rw [hb, h]
    norm_num
  apply hr a b hbne
  calc
    r * (b : ℝ) = r * x := by rw [← hb]
    _ = (a : ℝ) := ha

/-- Three integer observations on an affine line with irrational ratio coincide. -/
theorem integral_affine_three {r x y z : ℝ}
    (hr : NoIntRatio r) (hx : Integral x) (hy : Integral y)
    (hz : Integral z) (hrel : z = (1 - r) * x + r * y) :
    x = y ∧ y = z := by
  have hp : Integral (r * (y - x)) := by
    have h : r * (y - x) = z - x := by rw [hrel]; ring
    rw [h]
    exact integral_sub hz hx
  have he := integral_irrational_product_zero hr (integral_sub hy hx) hp
  constructor <;> linarith [show z = x + r * (y - x) by rw [hrel]; ring,
    show r * (y - x) = 0 by rw [he, mul_zero]]

/-- Scalar affine observation at two distinct parameters. -/
theorem affine_observation_sub (u s x y : ℝ) :
    (u + x * s) - (u + y * s) = (x - y) * s := by ring

theorem affine_integral_difference {u s x y : ℝ}
    (hx : Integral (u + x * s)) (hy : Integral (u + y * s)) :
    Integral ((x - y) * s) := by
  rw [← affine_observation_sub u s x y]
  exact integral_sub hx hy

/-- Uniform separation of all admissible parameters detected by one pole. -/
theorem affine_integral_separation {u s x y : ℝ}
    (hs : s ≠ 0) (hxy : x ≠ y)
    (hx : Integral (u + x * s)) (hy : Integral (u + y * s)) :
    1 / |s| ≤ |x - y| := by
  have h := integral_abs_ge_one (affine_integral_difference hx hy)
    (mul_ne_zero (sub_ne_zero.mpr hxy) hs)
  rw [abs_mul] at h
  exact (div_le_iff₀ (abs_pos.mpr hs)).2 h

/-- Every admissible parameter lies in one explicit shifted integer grid. -/
theorem affine_integral_grid {u s x x0 : ℝ} (hs : s ≠ 0)
    (hx : Integral (u + x * s)) (h0 : Integral (u + x0 * s)) :
    ∃ n : ℤ, x = x0 + (n : ℝ) / s := by
  obtain ⟨n, hn⟩ := affine_integral_difference hx h0
  refine ⟨n, ?_⟩
  have h : x - x0 = (n : ℝ) / s := (eq_div_iff hs).2 hn
  linarith

/-- The integer coordinate of a parameter on the grid is unique. -/
theorem affine_grid_integer_unique {s x0 : ℝ} (hs : s ≠ 0)
    {m n : ℤ} (h : x0 + (m : ℝ) / s = x0 + (n : ℝ) / s) :
    m = n := by
  have hdiv : (m : ℝ) / s = (n : ℝ) / s := by linarith
  have hm : (m : ℝ) = (n : ℝ) := by
    calc
      (m : ℝ) = ((m : ℝ) / s) * s := by field_simp
      _ = ((n : ℝ) / s) * s := by rw [hdiv]
      _ = (n : ℝ) := by field_simp
  exact_mod_cast hm

/-- Small changes of an integer observation must leave it unchanged. -/
theorem affine_small_displacement {u s x y : ℝ}
    (hx : Integral (u + x * s)) (hy : Integral (u + y * s))
    (h : |(x - y) * s| < 1) : (x - y) * s = 0 :=
  integral_small_zero (affine_integral_difference hx hy) h

/-- A uniformly separated set cannot contain any nonempty open interval. -/
theorem separated_no_interval {A : ℝ → Prop} {ε a b : ℝ}
    (hε : 0 < ε) (hab : a < b)
    (hsep : ∀ x y : ℝ, A x → A y → x ≠ y → ε ≤ |x - y|) :
    ¬ (∀ x : ℝ, a < x → x < b → A x) := by
  intro hall
  let x : ℝ := (a + b) / 2
  let d : ℝ := min ((b - a) / 4) (ε / 2)
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by linarith) (by linarith)
  have hd1 : d ≤ (b - a) / 4 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  have hxa : a < x := by dsimp [x]; linarith
  have hxb : x < b := by dsimp [x]; linarith
  have hya : a < x + d := by linarith
  have hyb : x + d < b := by dsimp [x]; linarith
  have hne : x + d ≠ x := by linarith
  have hh := hsep (x + d) x (hall _ hya hyb) (hall _ hxa hxb) hne
  have he : x + d - x = d := by ring
  rw [he, abs_of_pos hd] at hh
  linarith

/-- Every admissible point of a uniformly separated set is isolated. -/
theorem separated_isolated {A : ℝ → Prop} {ε : ℝ} (_hε : 0 < ε)
    (hsep : ∀ x y : ℝ, A x → A y → x ≠ y → ε ≤ |x - y|)
    {x y : ℝ} (hx : A x) (hy : A y) (hnear : |y - x| < ε) : y = x := by
  by_contra hne
  exact (not_lt_of_ge (hsep y x hy hx hne)) hnear

end Arithmetic

section VectorModel

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- Explicit analytic interface, not an assertion that the finite-gap
instantiation has already been constructed. `trivial` is intended to be the
submodule of constant potentials. The observation uses normalized Laurent
coefficients (for V=-q the sign is reversed, which preserves integrality). -/
structure PoleModel (V ι : Type*) [AddCommGroup V] [Module ℝ V] where
  coefficient : V →ₗ[ℝ] (ι → ℝ)
  admissible : V → Prop
  trivial : Submodule ℝ V
  integral : ∀ v : V, admissible v → ∀ i : ι, Integral (coefficient v i)
  separates : ∀ v w : V, admissible v → admissible w →
    coefficient v = coefficient w → v - w ∈ trivial
  trivial_zero : ∀ v : V, v ∈ trivial → coefficient v = 0

/-- Affine family of potentials. -/
def affine (f g : V) (lam : ℝ) : V := f + lam • g

def Allowed (M : PoleModel V ι) (f g : V) (lam : ℝ) : Prop :=
  M.admissible (affine f g lam)

theorem affine_sub (f g : V) (x y : ℝ) :
    affine f g x - affine f g y = (x - y) • g := by
  rw [affine, affine, sub_smul]
  abel

theorem affine_coefficient (M : PoleModel V ι) (f g : V) (lam : ℝ) (i : ι) :
    M.coefficient (affine f g lam) i =
      M.coefficient f i + lam * M.coefficient g i := by
  simp [affine, map_add, map_smul, Pi.smul_apply, smul_eq_mul]

theorem allowed_integral (M : PoleModel V ι) {f g : V} {lam : ℝ}
    (h : Allowed M f g lam) (i : ι) :
    Integral (M.coefficient f i + lam * M.coefficient g i) := by
  rw [← affine_coefficient]
  exact M.integral _ h i

theorem trivial_of_nonzero_smul (K : Submodule ℝ V) {r : ℝ} {v : V}
    (hr : r ≠ 0) (h : r • v ∈ K) : v ∈ K := by
  have hh := K.smul_mem r⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using hh

theorem trivial_difference_iff (M : PoleModel V ι) {v w : V}
    (hv : M.admissible v) (hw : M.admissible w) :
    M.coefficient v = M.coefficient w ↔ v - w ∈ M.trivial := by
  constructor
  · exact M.separates v w hv hw
  · intro h
    have hh := M.trivial_zero _ h
    rw [map_sub] at hh
    exact sub_eq_zero.mp hh

theorem affine_direction_of_equal_coefficients (M : PoleModel V ι)
    {f g : V} {x y : ℝ} (hxy : x ≠ y)
    (hx : Allowed M f g x) (hy : Allowed M f g y)
    (h : M.coefficient (affine f g x) = M.coefficient (affine f g y)) :
    g ∈ M.trivial := by
  have hh := M.separates _ _ hx hy h
  rw [affine_sub] at hh
  exact trivial_of_nonzero_smul M.trivial (sub_ne_zero.mpr hxy) hh

/-- A nontrivial affine line with two admissible points has a detecting pole. -/
theorem detecting_coefficient (M : PoleModel V ι) {f g : V} {x y : ℝ}
    (hxy : x ≠ y) (hx : Allowed M f g x) (hy : Allowed M f g y)
    (hg : g ∉ M.trivial) : ∃ i : ι, M.coefficient g i ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply hg
  apply affine_direction_of_equal_coefficients M hxy hx hy
  funext i
  rw [affine_coefficient, affine_coefficient, hn i]
  simp

/-- G02: irrational three-point rigidity in the abstract pole model. -/
theorem three_parameter_rigidity (M : PoleModel V ι) {f g : V}
    {x0 x1 x2 : ℝ} (h01 : x1 ≠ x0)
    (hr : NoIntRatio ((x2 - x0) / (x1 - x0)))
    (h0 : Allowed M f g x0) (h1 : Allowed M f g x1)
    (h2 : Allowed M f g x2) : g ∈ M.trivial := by
  apply affine_direction_of_equal_coefficients M h01 h1 h0
  funext i
  let u := M.coefficient f i
  let s := M.coefficient g i
  let r := (x2 - x0) / (x1 - x0)
  have hden : x1 - x0 ≠ 0 := sub_ne_zero.mpr h01
  have hratio : r * (x1 - x0) = x2 - x0 := by
    dsimp [r]
    field_simp
  have hrel : u + x2 * s = (1 - r) * (u + x0 * s) + r * (u + x1 * s) := by
    calc
      u + x2 * s = u + x0 * s + (x2 - x0) * s := by ring
      _ = u + x0 * s + (r * (x1 - x0)) * s := by rw [hratio]
      _ = _ := by ring
  have hh := integral_affine_three hr (allowed_integral M h0 i)
    (allowed_integral M h1 i) (allowed_integral M h2 i) hrel
  rw [affine_coefficient, affine_coefficient]
  exact hh.1.symm

/-- G03: nontrivial directions impose a single explicit integer grid,
with a detecting observation independent of the remaining parameters. -/
theorem allowed_grid (M : PoleModel V ι) {f g : V} {x0 x1 : ℝ}
    (h01 : x0 ≠ x1) (h0 : Allowed M f g x0) (h1 : Allowed M f g x1)
    (hg : g ∉ M.trivial) :
    ∃ i : ι, M.coefficient g i ≠ 0 ∧
      ∀ x : ℝ, Allowed M f g x →
        ∃ n : ℤ, x = x0 + (n : ℝ) / M.coefficient g i := by
  obtain ⟨i, hi⟩ := detecting_coefficient M h01 h0 h1 hg
  exact ⟨i, hi, fun x hx => affine_integral_grid hi
    (allowed_integral M hx i) (allowed_integral M h0 i)⟩

/-- G03: uniform separation for any pair of admissible parameters on a
nontrivial line. The cases with zero or one allowed point are vacuous. -/
theorem allowed_uniform_separation (M : PoleModel V ι) {f g : V}
    (hg : g ∉ M.trivial) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ,
      Allowed M f g x → Allowed M f g y → x ≠ y → ε ≤ |x - y| := by
  classical
  by_cases h : ∃ x y : ℝ, Allowed M f g x ∧ Allowed M f g y ∧ x ≠ y
  · obtain ⟨x, y, hx, hy, hxy⟩ := h
    obtain ⟨i, hi⟩ := detecting_coefficient M hxy hx hy hg
    refine ⟨1 / |M.coefficient g i|, div_pos zero_lt_one (abs_pos.mpr hi), ?_⟩
    intro a b ha hb hab
    exact affine_integral_separation hi hab (allowed_integral M ha i)
      (allowed_integral M hb i)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x y hx hy hxy
    exact (h ⟨x, y, hx, hy, hxy⟩).elim

/-- G01: an admissible open interval forces the direction to be trivial. -/
theorem interval_rigidity (M : PoleModel V ι) {f g : V} {a b : ℝ}
    (hab : a < b) (hall : ∀ x : ℝ, a < x → x < b → Allowed M f g x) :
    g ∈ M.trivial := by
  by_contra hg
  obtain ⟨ε, hε, hsep⟩ := allowed_uniform_separation M (f := f) hg
  exact separated_no_interval hε hab hsep hall

/-- A nontrivial line has a uniform isolation radius. -/
theorem allowed_isolation (M : PoleModel V ι) {f g : V}
    (hg : g ∉ M.trivial) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ,
      Allowed M f g x → Allowed M f g y → |y - x| < ε → y = x := by
  obtain ⟨ε, hε, hsep⟩ := allowed_uniform_separation M (f := f) hg
  exact ⟨ε, hε, fun _ _ hx hy hnear => separated_isolated hε hsep hx hy hnear⟩

/-- Any sufficiently close pair with a uniform separation certificate agrees. -/
theorem allowed_pair_eq_of_close (M : PoleModel V ι) {f g : V}
    (hg : g ∉ M.trivial) :
    ∃ ε > (0 : ℝ), ∀ x y : ℝ,
      Allowed M f g x → Allowed M f g y → |x - y| < ε → x = y := by
  obtain ⟨ε, hε, hsep⟩ := allowed_uniform_separation M (f := f) hg
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy hn
  exact separated_isolated hε hsep hy hx hn

/-- A trivial direction leaves every pole observation unchanged. This does
not assert that admissibility itself is invariant under constant shifts. -/
theorem trivial_direction_coefficients (M : PoleModel V ι) {f g : V}
    (hg : g ∈ M.trivial) (x y : ℝ) :
    M.coefficient (affine f g x) = M.coefficient (affine f g y) := by
  have hz := M.trivial_zero g hg
  funext i
  rw [affine_coefficient, affine_coefficient, hz]
  simp

/-- G04: an arbitrary linear parameter map, not limited to finite dimension. -/
def family {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p : P) : V := f + T p

theorem family_line {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p d : P) (t : ℝ) :
    family f T (p + t • d) = affine (family f T p) (T d) t := by
  simp only [family, affine, map_add, map_smul, add_assoc]

/-- G04: every open admissible line segment in parameter space has a
trivial image direction, regardless of the dimension of that space. -/
theorem family_line_rigidity (M : PoleModel V ι)
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p d : P) {a b : ℝ} (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → M.admissible (family f T (p + t • d))) :
    T d ∈ M.trivial := by
  apply interval_rigidity M (f := family f T p) hab
  intro t ha hb
  unfold Allowed
  rw [← family_line f T p d t]
  exact h t ha hb

/-- Three points on any parameter-space line suffice under the same
arithmetic obstruction. -/
theorem family_three_parameter_rigidity (M : PoleModel V ι)
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p d : P) {x0 x1 x2 : ℝ}
    (h01 : x1 ≠ x0) (hr : NoIntRatio ((x2 - x0) / (x1 - x0)))
    (h0 : M.admissible (family f T (p + x0 • d)))
    (h1 : M.admissible (family f T (p + x1 • d)))
    (h2 : M.admissible (family f T (p + x2 • d))) : T d ∈ M.trivial := by
  apply three_parameter_rigidity M (f := family f T p) h01 hr
  · unfold Allowed
    rw [← family_line f T p d x0]
    exact h0
  · unfold Allowed
    rw [← family_line f T p d x1]
    exact h1
  · unfold Allowed
    rw [← family_line f T p d x2]
    exact h2

/-- If the entire segment between two parameter points is admissible,
the induced change of potential is trivial. -/
theorem family_segment_rigidity (M : PoleModel V ι)
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p q : P)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      M.admissible (family f T (p + t • (q - p)))) :
    T q - T p ∈ M.trivial := by
  have hh := family_line_rigidity M f T p (q - p) zero_lt_one h
  simpa only [map_sub] using hh

/-- Any nontrivial parameter-space direction permits only uniformly
separated admissible points on its affine line. -/
theorem family_line_separation (M : PoleModel V ι)
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : V) (T : P →ₗ[ℝ] V) (p d : P) (hd : T d ∉ M.trivial) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ,
      M.admissible (family f T (p + x • d)) →
      M.admissible (family f T (p + y • d)) →
      x ≠ y → ε ≤ |x - y| := by
  obtain ⟨ε, hε, hh⟩ := allowed_uniform_separation M (f := family f T p) hd
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy hxy
  have hx' : Allowed M (family f T p) (T d) x := by
    unfold Allowed
    rw [← family_line f T p d x]
    exact hx
  have hy' : Allowed M (family f T p) (T d) y := by
    unfold Allowed
    rw [← family_line f T p d y]
    exact hy
  exact hh x y hx' hy' hxy

end VectorModel

section PhysicalAlgebra

/-- Algebraic FLRW implication: constancy of the square of a positive
scale factor forces constancy of the scale factor. No field-theoretic
admissibility, metric realization, or Hadamard property is assumed here. -/
theorem positive_square_constant {X : Type*} (a : X → ℝ)
    (ha : ∀ x, 0 < a x) {c : ℝ} (hc : ∀ x, a x ^ 2 = c) :
    ∀ x y, a x = a y := by
  intro x y
  have hprod : (a x - a y) * (a x + a y) = 0 := by
    nlinarith [hc x, hc y]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith [ha x, ha y]

/-- Positive masses with equal squares coincide. -/
theorem positive_mass_square_injective {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : m ^ 2 = n ^ 2) : m = n := by
  have hp : (m - n) * (m + n) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp <;> linarith

/-- The mass-affine part of the reduced scalar mode coefficient. `curv`
stands for the fixed curvature term, and is not a metric construction. -/
def scalarMode {X : Type*} (a curv : X → ℝ) (m2 : ℝ) : X → ℝ :=
  fun t => curv t + m2 * a t ^ 2

theorem scalarMode_difference {X : Type*} (a curv : X → ℝ)
    (m2 n2 : ℝ) (t : X) :
    scalarMode a curv m2 t - scalarMode a curv n2 t =
      (m2 - n2) * a t ^ 2 := by
  unfold scalarMode
  ring

/-- If the difference of two distinct-mass-squared scalar mode coefficients
is constant, the positive scale factor is constant. -/
theorem scalarMode_constant_difference {X : Type*} (a curv : X → ℝ)
    (ha : ∀ t, 0 < a t) {m2 n2 c : ℝ} (hmn : m2 ≠ n2)
    (h : ∀ t, scalarMode a curv m2 t - scalarMode a curv n2 t = c) :
    ∀ x y, a x = a y := by
  apply positive_square_constant a ha (c := c / (m2 - n2))
  intro t
  apply (eq_div_iff (sub_ne_zero.mpr hmn)).2
  rw [mul_comm]
  rw [← scalarMode_difference a curv m2 n2 t]
  exact h t

/-- Conditional FLRW transfer through an explicit observation model on
functions. This is NOT the missing analytic SAP/finite-gap instantiation. -/
theorem scalarMode_interval_rigidity {X ι : Type*}
    (M : PoleModel (X → ℝ) ι) (a curv : X → ℝ) (ha : ∀ t, 0 < a t)
    (hconst : ∀ v : X → ℝ, v ∈ M.trivial → ∃ c : ℝ, ∀ t, v t = c)
    {lo hi : ℝ} (hlo : lo < hi)
    (hadm : ∀ x : ℝ, lo < x → x < hi → M.admissible (scalarMode a curv x)) :
    ∀ x y, a x = a y := by
  have hg : (fun t => a t ^ 2) ∈ M.trivial := by
    apply interval_rigidity M (f := curv) hlo
    intro x hx hy
    exact hadm x hx hy
  obtain ⟨c, hc⟩ := hconst _ hg
  exact positive_square_constant a ha hc

end PhysicalAlgebra

-- Dependency audit for the central results. Run with the pinned Mathlib
-- toolchain; the intended allowed set is propext, Classical.choice, Quot.sound.
#print axioms QAR.integral_affine_three
#print axioms QAR.affine_integral_separation
#print axioms QAR.affine_integral_grid
#print axioms QAR.separated_no_interval
#print axioms QAR.detecting_coefficient
#print axioms QAR.three_parameter_rigidity
#print axioms QAR.allowed_grid
#print axioms QAR.allowed_uniform_separation
#print axioms QAR.interval_rigidity
#print axioms QAR.allowed_isolation
#print axioms QAR.family_line_rigidity
#print axioms QAR.family_three_parameter_rigidity
#print axioms QAR.family_segment_rigidity
#print axioms QAR.family_line_separation
#print axioms QAR.scalarMode_constant_difference
#print axioms QAR.scalarMode_interval_rigidity

end QAR
