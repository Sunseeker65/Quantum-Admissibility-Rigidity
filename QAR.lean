module

public import Mathlib
public import SAP

@[expose] public section

/-!
# Quantum Admissibility Rigidity (QAR)
Version 0.1 — 2026-12-12
Stephan U. Breu / OpenAI GPT-6.2

Algebraic kernel and analytic extensions. SAP is imported unchanged.

The analytic obligations are explicitly represented by `PoleModel`:
* a real-linear principal-part observation on a suitable vector space;
* integral normalized double-pole coefficients for admissible potentials;
* equality of all such coefficients for two admissible potentials implies
  that their difference belongs to the designated trivial subspace;
* trivial directions have zero observations.

The intended analytic instantiation uses meromorphic continuations of
finite-gap Schrödinger potentials, normalized double-pole coefficients,
finite-order theta functions and Hadamard factorization. The theta-realization class is treated explicitly below. General finite-gap
theta realization from SAP admissibility remains an open formal obligation.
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


/-! ## QAR-A1: actual punctured complex limits and logarithmic jets.
The global theta representation and common-divisor factorization are still
external obligations. This section proves the local principal-part mechanism
and the three-point conclusion from explicit analytic certificates. -/
section ComplexPrincipalParts
open Filter Topology

/-- Actual normalized double-pole coefficient, independent of values at poles. -/
def PrincipalPart (v : ℂ → ℂ) (p : ℂ) (c : ℂ) : Prop :=
  Tendsto (fun z => (z-p)^2 * v z) (𝓝[≠] p) (𝓝 c)

theorem principalPart_unique {v : ℂ → ℂ} {p a b : ℂ}
    (ha : PrincipalPart v p a) (hb : PrincipalPart v p b) : a = b := by
  exact tendsto_nhds_unique ha hb

theorem principalPart_congr {v w : ℂ → ℂ} {p c : ℂ}
    (h : v =ᶠ[𝓝[≠] p] w) (hv : PrincipalPart v p c) : PrincipalPart w p c := by
  unfold PrincipalPart at *
  apply hv.congr'
  filter_upwards [h] with z hz
  rw [hz]

theorem principalPart_regular {v : ℂ → ℂ} {p : ℂ}
    (h : ContinuousAt v p) : PrincipalPart v p 0 := by
  have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
  have hz := (ht.sub (tendsto_const_nhds (x := p))).pow 2
  have hv : Tendsto v (𝓝[≠] p) (𝓝 (v p)) := h.mono_left nhdsWithin_le_nhds
  unfold PrincipalPart
  simpa using hz.mul hv

theorem principalPart_add {v w : ℂ → ℂ} {p a b : ℂ}
    (ha : PrincipalPart v p a) (hb : PrincipalPart w p b) :
    PrincipalPart (fun z => v z + w z) p (a+b) := by
  unfold PrincipalPart at *
  apply (ha.add hb).congr'
  filter_upwards with z
  ring

theorem principalPart_sub {v w : ℂ → ℂ} {p a b : ℂ}
    (ha : PrincipalPart v p a) (hb : PrincipalPart w p b) :
    PrincipalPart (fun z => v z - w z) p (a-b) := by
  unfold PrincipalPart at *
  apply (ha.sub hb).congr'
  filter_upwards with z
  ring

theorem principalPart_scale {v : ℂ → ℂ} {p a : ℂ} (r : ℂ)
    (ha : PrincipalPart v p a) : PrincipalPart (fun z => r*v z) p (r*a) := by
  unfold PrincipalPart at *
  apply ((tendsto_const_nhds (x := r)).mul ha).congr'
  filter_upwards with z
  ring

theorem principalPart_inverse_square (p c : ℂ) :
    PrincipalPart (fun z => c/(z-p)^2) p c := by
  unfold PrincipalPart
  apply (tendsto_const_nhds (x := c)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ p := by simpa using hz
  field_simp [sub_ne_zero.mpr hn]

theorem principalPart_local_form {v R : ℂ → ℂ} {p c : ℂ}
    (hR : ContinuousAt R p)
    (h : v =ᶠ[𝓝[≠] p] (fun z => c/(z-p)^2 + R z)) :
    PrincipalPart v p c := by
  apply principalPart_congr h.symm
  simpa using principalPart_add (principalPart_inverse_square p c) (principalPart_regular hR)

/-- The second logarithmic derivative, expressed without a branch of log. -/
noncomputable def logJet (u du ddu : ℂ) : ℂ := ddu/u - (du/u)^2

theorem logJet_product (u du ddu v dv ddv : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    logJet (u*v) (du*v+u*dv) (ddu*v+2*du*dv+u*ddv) =
      logJet u du ddu + logJet v dv ddv := by
  unfold logJet
  field_simp [hu,hv]
  ring

theorem logJet_monomial (w : ℂ) (hw : w ≠ 0) (n : ℕ) :
    logJet (w^n) ((n:ℂ)*w^n/w) ((n:ℂ)*((n:ℂ)-1)*w^n/w^2) =
      -(n:ℂ)/w^2 := by
  unfold logJet
  field_simp [hw, pow_ne_zero n hw]
  ring

theorem logJet_regular_continuous (u du ddu : ℂ → ℂ) (p : ℂ)
    (hu : ContinuousAt u p) (hd : ContinuousAt du p)
    (hdd : ContinuousAt ddu p) (hn : u p ≠ 0) :
    ContinuousAt (fun z => logJet (u z) (du z) (ddu z)) p := by
  unfold logJet
  exact (hdd.div hu hn).sub ((hd.div hu hn).pow 2)

/-- Actual local theta factor: theta = (z-p)^n u with u(p) nonzero.
The jet identities are supplied as germs; no global theta theorem is assumed
proved here. The resulting Laurent coefficient is derived, not postulated. -/
theorem theta_factor_principalPart (theta dt ddt u du ddu : ℂ → ℂ)
    (p C : ℂ) (n : ℕ) (hu : ContinuousAt u p) (hd : ContinuousAt du p)
    (hdd : ContinuousAt ddu p) (hn : u p ≠ 0)
    (h0 : theta =ᶠ[𝓝[≠] p] (fun z => (z-p)^n*u z))
    (h1 : dt =ᶠ[𝓝[≠] p] (fun z => (n:ℂ)*(z-p)^n/(z-p)*u z+(z-p)^n*du z))
    (h2 : ddt =ᶠ[𝓝[≠] p] (fun z => (n:ℂ)*((n:ℂ)-1)*(z-p)^n/(z-p)^2*u z+
      2*((n:ℂ)*(z-p)^n/(z-p))*du z+(z-p)^n*ddu z)) :
    PrincipalPart (fun z => -2*logJet (theta z) (dt z) (ddt z)+C) p (2*(n:ℂ)) := by
  apply principalPart_local_form (R := fun z => -2*logJet (u z) (du z) (ddu z)+C)
  · exact (continuousAt_const.mul (logJet_regular_continuous u du ddu p hu hd hdd hn)).add continuousAt_const
  · filter_upwards [h0,h1,h2,self_mem_nhdsWithin,
      (hu.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz0 hz1 hz2 hzp hzu
    have hzp' : z ≠ p := by simpa using hzp
    have hw : z-p ≠ 0 := sub_ne_zero.mpr hzp'
    rw [hz0,hz1,hz2,logJet_product _ _ _ _ _ _ (pow_ne_zero n hw) hzu,
      logJet_monomial _ hw n]
    ring

/-- The normalized real multiplicities at a given complex point agree for
three affine-related potentials with an irrational parameter ratio. -/
theorem principalPart_three_multiplicities (v0 v1 v2 : ℂ → ℂ) (p : ℂ)
    (r : ℝ) (hr : NoIntRatio r) (m0 m1 m2 : ℤ)
    (h0 : PrincipalPart v0 p (2*(m0:ℂ)))
    (h1 : PrincipalPart v1 p (2*(m1:ℂ)))
    (h2 : PrincipalPart v2 p (2*(m2:ℂ)))
    (hrel : v2 =ᶠ[𝓝[≠] p] (fun z => (1-(r:ℂ))*v0 z+(r:ℂ)*v1 z)) :
    m0 = m1 ∧ m1 = m2 := by
  have hh := principalPart_add (principalPart_scale (1-(r:ℂ)) h0)
    (principalPart_scale (r:ℂ) h1)
  have he := principalPart_unique h2 (principalPart_congr hrel.symm hh)
  have hre := congrArg Complex.re he
  simp [Complex.mul_re, Complex.sub_re] at hre
  have hreal : (m2:ℝ) = (1-r)*(m0:ℝ)+r*(m1:ℝ) := by linarith
  have hi := integral_affine_three hr (show Integral (m0:ℝ) from ⟨m0,rfl⟩)
    (show Integral (m1:ℝ) from ⟨m1,rfl⟩) (show Integral (m2:ℝ) from ⟨m2,rfl⟩) hreal
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

/-- Equal multiplicity functions follow from actual punctured limits. -/
theorem principalPart_three_divisors (v0 v1 v2 : ℂ → ℂ) (r : ℝ)
    (hr : NoIntRatio r) (m0 m1 m2 : ℂ → ℤ)
    (h0 : ∀ p, PrincipalPart v0 p (2*(m0 p:ℂ)))
    (h1 : ∀ p, PrincipalPart v1 p (2*(m1 p:ℂ)))
    (h2 : ∀ p, PrincipalPart v2 p (2*(m2 p:ℂ)))
    (hrel : ∀ p : ℂ, v2 =ᶠ[𝓝[≠] p] (fun z => (1-(r:ℂ))*v0 z+(r:ℂ)*v1 z)) :
    m0 = m1 ∧ m1 = m2 := by
  constructor
  · funext p
    exact (principalPart_three_multiplicities v0 v1 v2 p r hr _ _ _ (h0 p) (h1 p) (h2 p) (hrel p)).1
  · funext p
    exact (principalPart_three_multiplicities v0 v1 v2 p r hr _ _ _ (h0 p) (h1 p) (h2 p) (hrel p)).2

/-- The quadratic exponential quotient contributes only a constant to the
second logarithmic derivative. Here the exponential jet is explicit. -/
theorem logJet_quadratic_exponential (A B z E : ℂ) (hE : E ≠ 0) :
    logJet E ((2*A*z+B)*E) ((2*A+(2*A*z+B)^2)*E) = 2*A := by
  unfold logJet
  field_simp [hE]
  ring

end ComplexPrincipalParts


section LogarithmicDerivative
open Filter Topology

/-- The jet formula is the actual derivative of the logarithmic derivative. -/
theorem logJet_hasDerivAt (u du : ℂ → ℂ) (p ddu : ℂ)
    (hu : HasDerivAt u (du p) p) (hd : HasDerivAt du ddu p) (hn : u p ≠ 0) :
    HasDerivAt (fun z => du z/u z) (logJet (u p) (du p) ddu) p := by
  convert hd.div hu hn using 1
  unfold logJet
  field_simp [hn]

/-- The product identity transfers the quadratic exponential quotient to the
actual potential difference at every point with nonzero theta factors. -/
theorem theta_quadratic_quotient_difference (u du ddu E A B z C0 C1 : ℂ)
    (hu : u ≠ 0) (hE : E ≠ 0) :
    (-2*logJet (u*E) (du*E+u*((2*A*z+B)*E))
      (ddu*E+2*du*((2*A*z+B)*E)+u*((2*A+(2*A*z+B)^2)*E))+C1) -
    (-2*logJet u du ddu+C0) = C1-C0-4*A := by
  rw [logJet_product _ _ _ _ _ _ hu hE, logJet_quadratic_exponential _ _ _ _ hE]
  ring

end LogarithmicDerivative

section ActualMeromorphicTransfer
open Filter Topology

/-- SAP's existing meromorphic identity theorem transports the real affine
identity to every punctured complex germ, without evaluating poles. -/
theorem meromorphic_affine_germs (v0 v1 v2 : ℂ → ℂ) (r : ℝ)
    (hm0 : ∀ z, MeromorphicAt v0 z) (hm1 : ∀ z, MeromorphicAt v1 z)
    (hm2 : ∀ z, MeromorphicAt v2 z) (e : ℝ) (he : 0 < e)
    (hreal : ∀ t ∈ Set.Ioo 0 e,
      v2 (t:ℂ) = (1-(r:ℂ))*v0 (t:ℂ)+(r:ℂ)*v1 (t:ℂ)) :
    ∀ p : ℂ, v2 =ᶠ[𝓝[≠] p] (fun z => (1-(r:ℂ))*v0 z+(r:ℂ)*v1 z) := by
  apply LemScalar.h14_meromorphic_identity _ _ hm2 _ e he hreal
  intro z
  exact ((analyticAt_const.meromorphicAt).mul (hm0 z)).add
    ((analyticAt_const.meromorphicAt).mul (hm1 z))

/-- The actual meromorphic continuation and normalized Laurent limits imply
three-point equality of divisors. Existence of those continuations and the
finite-order theta factorization are still separate obligations. -/
theorem meromorphic_three_divisors (v0 v1 v2 : ℂ → ℂ) (r : ℝ)
    (hr : NoIntRatio r) (m0 m1 m2 : ℂ → ℤ)
    (hm0 : ∀ z, MeromorphicAt v0 z) (hm1 : ∀ z, MeromorphicAt v1 z)
    (hm2 : ∀ z, MeromorphicAt v2 z) (e : ℝ) (he : 0 < e)
    (hreal : ∀ t ∈ Set.Ioo 0 e,
      v2 (t:ℂ) = (1-(r:ℂ))*v0 (t:ℂ)+(r:ℂ)*v1 (t:ℂ))
    (h0 : ∀ p, PrincipalPart v0 p (2*(m0 p:ℂ)))
    (h1 : ∀ p, PrincipalPart v1 p (2*(m1 p:ℂ)))
    (h2 : ∀ p, PrincipalPart v2 p (2*(m2 p:ℂ))) :
    m0 = m1 ∧ m1 = m2 := by
  exact principalPart_three_divisors v0 v1 v2 r hr m0 m1 m2 h0 h1 h2
    (meromorphic_affine_germs v0 v1 v2 r hm0 hm1 hm2 e he hreal)

end ActualMeromorphicTransfer


/-! ## QAR-A2: entire-function division and quadratic-growth rigidity.

This block constructs the local analytic factors and their actual derivatives,
removes common zeros of entire functions, and studies the logarithm of the
zero-free quotient. The finite-gap-to-theta existence theorem is a separate
obligation. No theorem below assumes that existence without naming it.
-/
section EntireDivisorA2
open Filter Topology Set

/-- A nonzero entire function cannot have an identically zero germ. -/
theorem qar_entire_order_finite (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (p : ℂ) : analyticOrderAt f p ≠ ⊤ := by
  intro ht
  have he : f =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := analyticOrderAt_eq_top.mp ht
  have hh := SAP.hill_entire_eq_of_local_eq f (fun _ => (0:ℂ)) p hf
    (fun _ => analyticAt_const) he
  exact h0 (congrFun hh 0)

/-- Genuine analytic factorization at every complex point. -/
theorem qar_entire_local_factor (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (p : ℂ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      f =ᶠ[𝓝 p] (fun z => (z-p)^(analyticOrderNatAt f p) * u z) := by
  have hn := qar_entire_order_finite f hf h0 p
  have hcast : analyticOrderAt f p = (analyticOrderNatAt f p : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hn).symm
  obtain ⟨u,hu,hun,he⟩ := ((hf p).analyticOrderAt_eq_natCast).1 hcast
  refine ⟨u,hu,hun,?_⟩
  filter_upwards [he] with z hz
  simpa only [smul_eq_mul] using hz

/-- Nonzero entire functions have isolated zeros, including a nonzero centre. -/
theorem qar_entire_punctured_nonzero (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
  obtain ⟨u,hu,hun,he⟩ := qar_entire_local_factor f hf h0 p
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne hun).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hzu hzp
  have hne : z ≠ p := hzp
  rw [hz]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hzu

/-- The local order is zero precisely at regular nonzero values. -/
theorem qar_entire_order_zero_iff (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (p : ℂ) : analyticOrderNatAt f p = 0 ↔ f p ≠ 0 := by
  have hc : (analyticOrderNatAt f p : ℕ∞) = analyticOrderAt f p :=
    Nat.cast_analyticOrderNatAt (qar_entire_order_finite f hf h0 p)
  constructor
  · intro h
    have hz : analyticOrderAt f p = 0 := by simpa [h] using hc.symm
    exact ((hf p).analyticOrderAt_eq_zero).1 hz
  · intro h
    have hz := ((hf p).analyticOrderAt_eq_zero).2 h
    rw [← hc] at hz
    exact_mod_cast hz

/-- The removable local quotient when the two entire divisors agree. -/
theorem qar_common_order_local_quotient (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (p : ℂ)
    (hm : analyticOrderNatAt f p = analyticOrderNatAt g p) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U p ∧ U p ≠ 0 ∧
      g =ᶠ[𝓝 p] (fun z => f z * U z) := by
  obtain ⟨u,hu,hun,he⟩ := qar_entire_local_factor f hf hf0 p
  obtain ⟨v,hv,hvn,hvfac⟩ := qar_entire_local_factor g hg hg0 p
  refine ⟨fun z => v z/u z,hv.div hu hun,div_ne_zero hvn hun,?_⟩
  filter_upwards [he,hvfac,hu.continuousAt.eventually_ne hun] with z hz hz' hzu
  rw [hz',hz,← hm]
  field_simp [hzu]

/-- The analytic quotient is globally single-valued and never zero. The
values at common zeros are obtained from the analytic factors, not from
field division at zero. -/
theorem qar_common_order_entire_quotient (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hm : ∀ p, analyticOrderNatAt f p = analyticOrderNatAt g p) :
    ∃ U : ℂ → ℂ, (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, U z ≠ 0) ∧
      ∀ z, g z = f z * U z := by
  classical
  choose V hV hn he using fun p => qar_common_order_local_quotient f g hf hg hf0 hg0 p (hm p)
  refine ⟨fun z => V z z,?_,hn,fun z => (he z).self_of_nhds⟩
  intro p
  apply (hV p).congr
  have hi : ∀ᶠ z in 𝓝 p, z = p ∨ f z ≠ 0 := by
    have hh := qar_entire_punctured_nonzero f hf hf0 p
    rw [eventually_nhdsWithin_iff] at hh
    filter_upwards [hh] with z hz
    by_cases h : z=p
    · exact Or.inl h
    · exact Or.inr (hz h)
  filter_upwards [hi,he p] with z hz hz'
  rcases hz with h|h
  · subst z
    rfl
  · exact mul_left_cancel₀ h (hz'.symm.trans (he z).self_of_nhds)

/-- Uniqueness of the analytic quotient at the cancelled zeros as well. -/
theorem qar_entire_quotient_unique (f g U V : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hf0 : f 0 ≠ 0)
    (hU : ∀ z, AnalyticAt ℂ U z) (hV : ∀ z, AnalyticAt ℂ V z)
    (hu : ∀ z, g z = f z * U z) (hv : ∀ z, g z = f z * V z) : U = V := by
  apply SAP.hill_entire_cancel_nonzero f U V 0 (hf 0).continuousAt hf0 hU hV
  intro z
  exact (hu z).symm.trans (hv z)

/-- Entire quotient nonzero at every point, independently of the chosen factors. -/
theorem qar_entire_quotient_nonzero (f g U : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hm : ∀ p, analyticOrderNatAt f p = analyticOrderNatAt g p)
    (hU : ∀ z, AnalyticAt ℂ U z) (he : ∀ z, g z = f z * U z) :
    ∀ z, U z ≠ 0 := by
  obtain ⟨V,hV,hn,hv⟩ := qar_common_order_entire_quotient f g hf hg hf0 hg0 hm
  rw [qar_entire_quotient_unique f g U V hf hf0 hU hV he hv]
  exact hn

/-- Compact sets contain only finitely many zeros of a nonzero entire function. -/
theorem qar_entire_zeros_compact_finite (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    {z ∈ K | f z = 0}.Finite := by
  let S := {z : ℂ | f z ≠ 0}
  have hs : S ∈ Filter.codiscreteWithin K := by
    apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
    intro z _
    have hm : S ∈ 𝓝[≠] z := qar_entire_punctured_nonzero f hf h0 z
    obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
    refine ⟨U,hU,(Set.finite_singleton z).subset ?_⟩
    intro x hx
    by_contra hn
    exact hx.2.2 (hsub ⟨hx.1,hn⟩)
  have hfin := hK.finite_sdiff_of_mem_codiscreteWithin hs
  convert hfin using 1
  ext z
  simp [S]

/-- Cofinal circles avoiding the zeros of a given entire function. -/
theorem qar_entire_zero_free_circles (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) (M : ℝ) :
    ∃ R : ℝ, max 1 M ≤ R ∧ ∀ z : ℂ, ‖z‖ = R → f z ≠ 0 := by
  classical
  let B := max 1 M
  let Z := {z ∈ Metric.closedBall (0:ℂ) (B+1) | f z = 0}
  have hZ : Z.Finite := qar_entire_zeros_compact_finite f hf h0 _ (by exact isCompact_closedBall (0 : ℂ) (B+1))
  have hfin : (Norm.norm '' Z : Set ℝ).Finite := hZ.image _
  have hlt : B < B+1 := by linarith
  have hinf : (Set.Ioo B (B+1)).Infinite := by
    first | exact Set.Ioo_infinite hlt | exact Set.infinite_Ioo hlt | exact?
  have hnot : ¬ Set.Ioo B (B+1) ⊆ Norm.norm '' Z := fun hs => hinf (hfin.subset hs)
  obtain ⟨R,hR,hnotR⟩ := Set.not_subset.mp hnot
  refine ⟨R,hR.1.le,?_⟩
  intro z hz hzero
  apply hnotR
  refine ⟨z,?_,hz⟩
  exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right,hz] using hR.2.le,hzero⟩

end EntireDivisorA2

section ActualThetaA2
open Filter Topology Set

/-- The logarithmic jet of an entire theta function, using its actual
complex derivatives. -/
noncomputable def actualLogJet (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  logJet (f z) (deriv f z) (deriv (deriv f) z)

noncomputable def thetaPotential (f : ℂ → ℂ) (C : ℂ) (z : ℂ) : ℂ :=
  -2 * actualLogJet f z + C

theorem qar_actual_logJet_analytic (f : ℂ → ℂ) (p : ℂ)
    (hf : AnalyticAt ℂ f p) (hn : f p ≠ 0) :
    AnalyticAt ℂ (actualLogJet f) p := by
  unfold actualLogJet logJet
  exact (hf.deriv.deriv.div hf hn).sub ((hf.deriv.div hf hn).pow 2)

theorem qar_actual_logJet_product (f g : ℂ → ℂ) (p : ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hnf : f p ≠ 0) (hng : g p ≠ 0) :
    actualLogJet (fun z => f z*g z) p = actualLogJet f p + actualLogJet g p := by
  have h1 : deriv (fun z => f z*g z) p = deriv f p*g p+f p*deriv g p :=
    (hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv
  have he : deriv (fun z => f z*g z) =ᶠ[𝓝 p]
      (fun z => deriv f z*g z+f z*deriv g z) := by
    filter_upwards [(Complex.analyticAt_iff_eventually_differentiableAt).1 hf,
      (Complex.analyticAt_iff_eventually_differentiableAt).1 hg] with z hz hw
    exact (hz.hasDerivAt.mul hw.hasDerivAt).deriv
  have h2 := ((hf.deriv.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).add
      (hf.differentiableAt.hasDerivAt.mul hg.deriv.differentiableAt.hasDerivAt)).deriv
  have h2' : deriv (deriv (fun z => f z*g z)) p =
      deriv (deriv f) p*g p+2*deriv f p*deriv g p+f p*deriv (deriv g) p := by
    rw [he.deriv_eq]
    change deriv (deriv f * g + f * deriv g) p = _
    rw [h2]
    ring
  unfold actualLogJet
  rw [h1,h2']
  exact logJet_product _ _ _ _ _ _ hnf hng

/-- Actual first monomial jet away from the centre. -/
theorem qar_monomial_first_jet (p z : ℂ) (n : ℕ) (hz : z ≠ p) :
    HasDerivAt (fun w : ℂ => (w-p)^n) ((n:ℂ)*(z-p)^n/(z-p)) z := by
  have h := ((hasDerivAt_id z).sub_const p).pow n
  apply h.congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, id_eq, mul_one, pow_succ]
    field_simp [sub_ne_zero.mpr hz] <;> ring

/-- Actual logarithmic derivative of a monomial, including order zero. -/
theorem qar_monomial_log_deriv (p z : ℂ) (n : ℕ) (hz : z ≠ p) :
    deriv (fun w : ℂ => (w-p)^n) z / (z-p)^n = (n:ℂ)/(z-p) := by
  rw [(qar_monomial_first_jet p z n hz).deriv]
  field_simp [sub_ne_zero.mpr hz,pow_ne_zero n (sub_ne_zero.mpr hz)]

/-- Differentiate the logarithmic derivative of a monomial without choosing
any branch of the logarithm. -/
theorem qar_monomial_actual_logJet (p z : ℂ) (n : ℕ) (hz : z ≠ p) :
    actualLogJet (fun w : ℂ => (w-p)^n) z = -(n:ℂ)/(z-p)^2 := by
  let f : ℂ → ℂ := fun w => (w-p)^n
  have ha : AnalyticAt ℂ f z := (analyticAt_id.sub analyticAt_const).pow n
  have hn : f z ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hz)
  have he : (fun w => deriv f w/f w) =ᶠ[𝓝 z] (fun w => (n:ℂ)/(w-p)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact qar_monomial_log_deriv p w n hw
  have h1 := logJet_hasDerivAt f (deriv f) z (deriv (deriv f) z)
    ha.differentiableAt.hasDerivAt ha.deriv.differentiableAt.hasDerivAt hn
  have h2 := (hasDerivAt_const z (n:ℂ)).div ((hasDerivAt_id z).sub_const p) (sub_ne_zero.mpr hz)
  have h2' : HasDerivAt (fun w : ℂ => (n:ℂ)/(w-p)) (-(n:ℂ)/(z-p)^2) z := by
    change HasDerivAt (fun w : ℂ => (n:ℂ)/(w-p)) _ z at h2
    simpa using h2
  exact (h1.congr_of_eventuallyEq he.symm).unique h2'

/-- The actual second logarithmic derivative respects equality of analytic germs. -/
theorem qar_actual_logJet_congr {f g : ℂ → ℂ} {p : ℂ}
    (he : f =ᶠ[𝓝 p] g) : actualLogJet f =ᶠ[𝓝 p] actualLogJet g := by
  filter_upwards [he,he.deriv,he.deriv.deriv] with z h0 h1 h2
  simp only [actualLogJet,h0,h1,h2]

/-- The full local Laurent form is derived from the actual analytic function
and its analytic order. There is no simple-pole remainder. -/
theorem qar_theta_actual_local_form (f : ℂ → ℂ) (C p : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (h0 : f 0 ≠ 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R p ∧
      thetaPotential f C =ᶠ[𝓝[≠] p]
        (fun z => 2*(analyticOrderNatAt f p:ℂ)/(z-p)^2+R z) := by
  obtain ⟨u,hu,hn,he⟩ := qar_entire_local_factor f hf h0 p
  let n := analyticOrderNatAt f p
  let m : ℂ → ℂ := fun z => (z-p)^n
  refine ⟨fun z => -2*actualLogJet u z+C,?_,?_⟩
  · exact (analyticAt_const.mul (qar_actual_logJet_analytic u p hu hn)).add analyticAt_const
  · have he' : f =ᶠ[𝓝 p] (fun z => m z*u z) := he
    have hjet := qar_actual_logJet_congr he'
    have hua : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ u z := by
      first | exact hu.eventually_analyticAt | exact?
    filter_upwards [hjet.filter_mono nhdsWithin_le_nhds,
      hua.filter_mono nhdsWithin_le_nhds,
      (hu.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzu hnu hzp
    have hne : z ≠ p := hzp
    have hm : AnalyticAt ℂ m z := (analyticAt_id.sub analyticAt_const).pow n
    have hmn : m z ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hne)
    unfold thetaPotential
    rw [hz,qar_actual_logJet_product m u z hm hzu hmn hnu]
    have hh : actualLogJet m z = -(n:ℂ)/(z-p)^2 := qar_monomial_actual_logJet p z n hne
    rw [hh]
    change -2*(-(n:ℂ)/(z-p)^2+actualLogJet u z)+C = _
    ring

/-- Actual principal part from the analytic order, with all derivatives constructed. -/
theorem qar_theta_actual_principalPart (f : ℂ → ℂ) (C p : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (h0 : f 0 ≠ 0) :
    PrincipalPart (thetaPotential f C) p (2*(analyticOrderNatAt f p:ℂ)) := by
  obtain ⟨R,hR,he⟩ := qar_theta_actual_local_form f C p hf h0
  exact principalPart_local_form hR.continuousAt he

/-- The actual theta potential is meromorphic everywhere. -/
theorem qar_theta_actual_meromorphic (f : ℂ → ℂ) (C : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (p : ℂ) : MeromorphicAt (thetaPotential f C) p := by
  unfold thetaPotential actualLogJet logJet
  exact ((analyticAt_const.meromorphicAt.mul
    (((hf p).deriv.deriv.meromorphicAt.div (hf p).meromorphicAt).sub
      (((hf p).deriv.meromorphicAt.div (hf p).meromorphicAt).pow 2))).add
      analyticAt_const.meromorphicAt)

/-- Equality of actual local Laurent coefficients for irrational affine triples. -/
theorem qar_theta_actual_three_orders (f0 f1 f2 : ℂ → ℂ) (C0 C1 C2 : ℂ)
    (h0 : ∀ z, AnalyticAt ℂ f0 z) (h1 : ∀ z, AnalyticAt ℂ f1 z)
    (h2 : ∀ z, AnalyticAt ℂ f2 z) (hn0 : f0 0 ≠ 0) (hn1 : f1 0 ≠ 0) (hn2 : f2 0 ≠ 0)
    (r : ℝ) (hr : NoIntRatio r) (e : ℝ) (he : 0 < e)
    (hreal : ∀ t ∈ Set.Ioo 0 e, thetaPotential f2 C2 (t:ℂ) =
       (1-(r:ℂ))*thetaPotential f0 C0 (t:ℂ)+(r:ℂ)*thetaPotential f1 C1 (t:ℂ)) :
    (∀ p, analyticOrderNatAt f0 p = analyticOrderNatAt f1 p) ∧
    (∀ p, analyticOrderNatAt f1 p = analyticOrderNatAt f2 p) := by
  have hg := meromorphic_affine_germs (thetaPotential f0 C0) (thetaPotential f1 C1)
    (thetaPotential f2 C2) r (qar_theta_actual_meromorphic f0 C0 h0)
    (qar_theta_actual_meromorphic f1 C1 h1) (qar_theta_actual_meromorphic f2 C2 h2) e he hreal
  have hh (p : ℂ) := principalPart_three_multiplicities (thetaPotential f0 C0)
    (thetaPotential f1 C1) (thetaPotential f2 C2) p r hr
    (analyticOrderNatAt f0 p : ℤ) (analyticOrderNatAt f1 p : ℤ) (analyticOrderNatAt f2 p : ℤ)
    (by simpa using qar_theta_actual_principalPart f0 C0 p h0 hn0)
    (by simpa using qar_theta_actual_principalPart f1 C1 p h1 hn1)
    (by simpa using qar_theta_actual_principalPart f2 C2 p h2 hn2) (hg p)
  exact ⟨fun p => by exact_mod_cast (hh p).1,fun p => by exact_mod_cast (hh p).2⟩

end ActualThetaA2

section EntireLogarithmA2
open Filter Topology Set

/-- A continuous lift through the exponential is automatically holomorphic
when the lifted function is holomorphic. Use the actual local inverse of exp. -/
theorem qar_continuous_log_analytic (U H : ℂ → ℂ)
    (hU : ∀ z, AnalyticAt ℂ U z) (hH : Continuous H)
    (he : ∀ z, Complex.exp (H z) = U z) : ∀ z, AnalyticAt ℂ H z := by
  have hd : Differentiable ℂ H := by
    intro z
    have hE := Complex.hasStrictDerivAt_exp (H z)
    let A := hE.localInverse Complex.exp (Complex.exp (H z)) (H z) (Complex.exp_ne_zero _)
    have hA : HasStrictDerivAt A (Complex.exp (H z))⁻¹ (Complex.exp (H z)) :=
      hE.to_localInverse (Complex.exp_ne_zero _)
    have ha : ∀ᶠ w in 𝓝 (H z), A (Complex.exp w) = w :=
      hE.eventually_left_inverse (Complex.exp_ne_zero _)
    have hb : (fun w => A (U w)) =ᶠ[𝓝 z] H := by
      have hch : ContinuousAt H z := hH.continuousAt
      have ht := hch ha
      filter_upwards [ht] with w hw
      change A (Complex.exp (H w)) = H w at hw
      rw [he w] at hw
      exact hw
    have hc : DifferentiableAt ℂ A (U z) := by
      rw [← he z]
      exact hA.hasDerivAt.differentiableAt
    exact ((hc.comp z (hU z).differentiableAt).hasDerivAt.congr_of_eventuallyEq hb.symm).differentiableAt
  exact hd.analyticAt

/-- Global holomorphic logarithm of an arbitrary zero-free entire function. -/
theorem qar_zero_free_entire_log (U : ℂ → ℂ) (hU : ∀ z, AnalyticAt ℂ U z)
    (hn : ∀ z, U z ≠ 0) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ z, Complex.exp (H z) = U z := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    letI : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace (show (Set.univ : Set ℂ).Nonempty from ⟨0, Set.mem_univ 0⟩)
    exact SimplyConnectedSpace.ofContractible (Set.univ : Set ℂ)
  have hzero : (0:ℂ) ∉ U '' (Set.univ : Set ℂ) := by
    rintro ⟨z,_,hz⟩
    exact hn z hz
  obtain ⟨H,hH,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hc.continuousOn hzero
  have hH' : Continuous H := continuousOn_univ.mp hH
  have he' : ∀ z, Complex.exp (H z) = U z := fun z => he (Set.mem_univ z)
  exact ⟨H,qar_continuous_log_analytic U H hU hH' he',he'⟩

/-- Equal entire divisors admit a globally holomorphic logarithmic ratio. -/
theorem qar_common_order_log_ratio (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hm : ∀ p, analyticOrderNatAt f p = analyticOrderNatAt g p) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ z, g z = f z * Complex.exp (H z) := by
  obtain ⟨U,hU,hn,he⟩ := qar_common_order_entire_quotient f g hf hg hf0 hg0 hm
  obtain ⟨H,hH,hExp⟩ := qar_zero_free_entire_log U hU hn
  exact ⟨H,hH,fun z => by rw [hExp z]; exact he z⟩

/-- The exact real part of the logarithmic ratio. -/
theorem qar_log_ratio_real (f g H : ℂ → ℂ) (z : ℂ)
    (he : g z = f z * Complex.exp (H z)) (hn : f z ≠ 0) :
    (H z).re = Real.log ‖g z‖ - Real.log ‖f z‖ := by
  rw [he,norm_mul,Complex.norm_exp,Real.log_mul (norm_ne_zero_iff.mpr hn) (Real.exp_ne_zero _),Real.log_exp]
  ring

end EntireLogarithmA2

section EntireGrowthA2
open Filter Topology Set Metric Polynomial

/-- Exact quadratic exponential type. This is the growth needed for the
one-dimensional restriction of a Riemann theta function. -/
def QuadraticEntireGrowth (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ Real.exp (C*(1+‖z‖^2))

theorem qar_quadratic_log_bound (f : ℂ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ z, ‖f z‖ ≤ Real.exp (C*(1+‖z‖^2))) (z : ℂ) :
    Real.log ‖f z‖ ≤ C*(1+‖z‖^2) := by
  by_cases hz : f z=0
  · simp [hz]
    positivity
  · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).2 (hg z)

/-- Nonnegative Jensen contribution for an entire function on a positive-radius disk. -/
theorem qar_jensen_term_nonneg (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (hf0 : f 0 ≠ 0) (R : ℝ) (hR : 0 < R) (z : ℂ) :
    0 ≤ (MeromorphicOn.divisor f (closedBall (0:ℂ) |R|) z : ℝ) *
      Real.log (R * ‖(0:ℂ)-z‖⁻¹) := by
  have ha : AnalyticOnNhd ℂ f (closedBall (0:ℂ) |R|) := fun x _ => hf x
  by_cases hz : z ∈ closedBall (0:ℂ) |R|
  · by_cases hzero : z=0
    · subst z
      simp
    · apply mul_nonneg
      · have hd : 0 ≤ MeromorphicOn.divisor f (closedBall (0:ℂ) |R|) z := by
          exact (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha) z
        exact_mod_cast hd
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
        have hle : ‖z‖ ≤ R := by simpa [mem_closedBall,dist_zero_right,abs_of_pos hR] using hz
        apply Real.log_nonneg
        rw [zero_sub,norm_neg,← div_eq_mul_inv,le_div_iff₀ hzn]
        simpa using hle
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    simp

/-- Jensen lower bound for the actual circle mean; no lower bound on pointwise
modulus of theta is postulated. -/
theorem qar_jensen_log_lower (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (hf0 : f 0 ≠ 0) (R : ℝ) (hR : 0 < R) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  have ha : AnalyticOnNhd ℂ f (closedBall (0:ℂ) |R|) := fun z _ => hf z
  rw [ha.circleAverage_log_norm hf0]
  have hsum : 0 ≤ ∑ᶠ z : ℂ, (MeromorphicOn.divisor f (closedBall (0:ℂ) |R|) z : ℝ) *
      Real.log (R * ‖(0:ℂ)-z‖⁻¹) := by
    exact finsum_nonneg (fun z => qar_jensen_term_nonneg f hf hf0 R hR z)
  linarith

/-- A useful two-sided boundary estimate for logarithmic ratios. -/
theorem qar_abs_log_difference (a b M : ℝ) (ha : a ≤ M) (hb : b ≤ M) :
    |a-b| ≤ 2*M-a-b := by
  rw [abs_le]
  constructor <;> linarith

/-- Integrability of the logarithm of the modulus follows from analyticity,
even on circles that contain zeros. -/
theorem qar_entire_log_circleIntegrable (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (R : ℝ) : CircleIntegrable (fun z => Real.log ‖f z‖) 0 R := by
  have ha : AnalyticOnNhd ℂ f (sphere (0:ℂ) |R|) := fun z _ => hf z
  exact ha.meromorphicOn.circleIntegrable_log_norm

/-- Jensen plus the two upper bounds controls the L1 circle mean of the real
part of the logarithmic ratio. This removes the need for a pointwise lower
modulus estimate on the entire functions. -/
theorem qar_log_ratio_circle_L1 (f g H : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (he : ∀ z, g z=f z*Complex.exp (H z))
    (R M : ℝ) (hR : 0 < R) (hn : ∀ z : ℂ, ‖z‖=R → f z ≠ 0)
    (hbf : ∀ z : ℂ, ‖z‖=R → Real.log ‖f z‖ ≤ M)
    (hbg : ∀ z : ℂ, ‖z‖=R → Real.log ‖g z‖ ≤ M) :
    Real.circleAverage (fun z => |(H z).re|) 0 R ≤
      2*M-Real.log ‖f 0‖-Real.log ‖g 0‖ := by
  let A : ℂ → ℝ := fun z => Real.log ‖f z‖
  let B : ℂ → ℝ := fun z => Real.log ‖g z‖
  let D : ℂ → ℝ := fun z => |(H z).re|
  let C : ℂ → ℝ := fun _ => 2*M
  have hA : CircleIntegrable A 0 R := qar_entire_log_circleIntegrable f hf R
  have hB : CircleIntegrable B 0 R := qar_entire_log_circleIntegrable g hg R
  have hC : CircleIntegrable C 0 R := by
    unfold C
    exact (continuous_const : Continuous (fun _ : ℂ => 2*M)).continuousOn.circleIntegrable' 
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt
  have hD : CircleIntegrable D 0 R := (continuous_abs.comp (Complex.continuous_re.comp hcont)).continuousOn.circleIntegrable'
  have hineq : ∀ z ∈ sphere (0:ℂ) |R|, D z ≤ (C-A-B) z := by
    intro z hz
    have hz' : ‖z‖=R := by simpa [mem_sphere,dist_zero_right,abs_of_pos hR] using hz
    change |(H z).re| ≤ 2*M-A z-B z
    rw [qar_log_ratio_real f g H z (he z) (hn z hz')]
    have ha := hbf z hz'
    have hb := hbg z hz'
    change A z ≤ M at ha
    change B z ≤ M at hb
    change |B z-A z| ≤ 2*M-A z-B z
    simpa only [sub_right_comm] using qar_abs_log_difference (B z) (A z) M hb ha
  have hh := Real.circleAverage_mono hD ((hC.sub hA).sub hB) hineq
  rw [Real.circleAverage_sub (hC.sub hA) hB,Real.circleAverage_sub hC hA] at hh
  have hcval : Real.circleAverage C 0 R=2*M := Real.circleAverage_const _ _ _
  rw [hcval] at hh
  have hja := qar_jensen_log_lower f hf hf0 R hR
  have hjb := qar_jensen_log_lower g hg hg0 R hR
  change Real.log ‖f 0‖ ≤ Real.circleAverage A 0 R at hja
  change Real.log ‖g 0‖ ≤ Real.circleAverage B 0 R at hjb
  change Real.circleAverage D 0 R ≤ _
  linarith

/-- On the inner half-disk the Poisson kernel is nonnegative and at most 3. -/
theorem qar_poisson_half_bound (R : ℝ) (hR : 0 < R) (w z : ℂ)
    (hw : ‖w‖ ≤ R/2) (hz : z ∈ sphere (0:ℂ) |R|) :
    0 ≤ (herglotzRieszKernel 0 w z).re ∧ (herglotzRieszKernel 0 w z).re ≤ 3 := by
  have hwb : w ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    linarith
  have hzs : z ∈ sphere (0:ℂ) R := by simpa [abs_of_pos hR] using hz
  have hl := le_re_herglotzRieszKernel hzs hwb
  have hu := re_herglotzRieszKernel_le hzs hwb
  rw [← herglotzRieszKernel_def] at hl hu
  simp only [sub_zero] at hl hu
  constructor
  · apply le_trans _ hl
    exact div_nonneg (by linarith) (by positivity)
  · apply le_trans hu
    exact (div_le_iff₀ (by linarith : 0 < R-‖w‖)).2 (by linarith)

/-- Poisson propagates the boundary L1 estimate into a pointwise bound on
the real part of an entire logarithm. -/
theorem qar_poisson_real_from_L1 (H : ℂ → ℂ) (hH : ∀ z, AnalyticAt ℂ H z)
    (R : ℝ) (hR : 0 < R) (w : ℂ) (hw : ‖w‖ ≤ R/2) :
    (H w).re ≤ 3*Real.circleAverage (fun z => |(H z).re|) 0 R := by
  let F : ℂ → ℝ := fun z => (H z).re
  let D : ℂ → ℝ := fun z => |F z|
  let K : ℂ → ℝ := Complex.re ∘ herglotzRieszKernel 0 w
  have hwb : w ∈ ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; linarith
  have hws : w ∉ sphere (0:ℂ) |R| := by
    intro h
    have hh : ‖w‖=R := by simpa [mem_sphere,dist_zero_right,abs_of_pos hR] using h
    linarith
  have hF : Continuous F := Complex.continuous_re.comp
    (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt)
  have hD : Continuous D := continuous_abs.comp hF
  have hK : ContinuousOn K (sphere (0:ℂ) |R|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hws)
  have hKF : CircleIntegrable (K • F) 0 R :=
    (hK.smul hF.continuousOn).circleIntegrable'
  have h3D : CircleIntegrable ((3:ℝ) • D) 0 R := (hD.const_smul (3:ℝ)).continuousOn.circleIntegrable'
  have hineq : ∀ z ∈ sphere (0:ℂ) |R|, (K • F) z ≤ ((3:ℝ) • D) z := by
    intro z hz
    obtain ⟨hk0,hk3⟩ := qar_poisson_half_bound R hR w z hw hz
    change 0 ≤ K z at hk0
    change K z ≤ 3 at hk3
    change K z*F z ≤ 3*|F z|
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk0).trans
      (mul_le_mul_of_nonneg_right hk3 (abs_nonneg _))
  have hh := Real.circleAverage_mono hKF h3D hineq
  have hhar : InnerProductSpace.HarmonicOnNhd F (closedBall (0:ℂ) R) :=
    fun z _ => (hH z).harmonicAt_re
  have hP : Real.circleAverage (K • F) 0 R=F w :=
    hhar.circleAverage_re_herglotzRieszKernel_smul hwb
  rw [hP,Real.circleAverage_smul] at hh
  exact hh

/-- Borel-Carathéodory on the half-disk with an explicit linear bound. -/
theorem qar_borel_half (H : ℂ → ℂ) (hH : ∀ z, AnalyticAt ℂ H z)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hRe : ∀ z, ‖z‖ < R → (H z).re ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R/2) : ‖H z‖ ≤ 2*M+3*‖H 0‖ := by
  have hzb : z ∈ ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; linarith
  have hdiff : DifferentiableOn ℂ H (ball (0:ℂ) R) :=
    fun w _ => (hH w).differentiableAt.differentiableWithinAt
  have hmap : Set.MapsTo H (ball (0:ℂ) R) {w | w.re ≤ M} := by
    intro w hw
    apply hRe w
    simpa [mem_ball,dist_zero_right] using hw
  have hb := Complex.borelCaratheodory hM hdiff hmap hR hzb
  have hden : 0 < R-‖z‖ := by linarith
  have h1 : 2*M*‖z‖/(R-‖z‖) ≤ 2*M := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hM.le (show 0 ≤ R-2*‖z‖ by linarith)]
  have h2 : ‖H 0‖*(R+‖z‖)/(R-‖z‖) ≤ 3*‖H 0‖ := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (norm_nonneg (H 0)) (show 0 ≤ R-2*‖z‖ by linarith)]
  linarith

/-- For entire functions of quadratic exponential growth, a global logarithmic
ratio satisfies a quadratic power bound on cofinal circles. -/
theorem qar_log_ratio_cofinal_growth (f g H : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (he : ∀ z, g z=f z*Complex.exp (H z))
    (hgf : QuadraticEntireGrowth f) (hgg : QuadraticEntireGrowth g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧
      ∀ z : ℂ, ‖z‖=r → ‖H z‖ ≤ C*r^2 := by
  obtain ⟨Cf,hCf,hfB⟩ := hgf
  obtain ⟨Cg,hCg,hgB⟩ := hgg
  let C := Cf+Cg
  let D := |Real.log ‖f 0‖|+|Real.log ‖g 0‖|
  have hC : 0 ≤ C := add_nonneg hCf hCg
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨204*C+6*D+2+3*‖H 0‖,by positivity,?_⟩
  intro M
  obtain ⟨R,hR,hn⟩ := qar_entire_zero_free_circles f hf hf0 (4*max 1 M)
  have hR4 : 4*max 1 M ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith [le_max_left (1:ℝ) M]
  let r := R/4
  have hr : max 1 M ≤ r := by dsimp [r]; linarith
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  let B := C*(1+R^2)
  have hB : 0 ≤ B := mul_nonneg hC (by positivity)
  have hbf : ∀ z : ℂ, ‖z‖=R → Real.log ‖f z‖ ≤ B := by
    intro z hz
    have hh := qar_quadratic_log_bound f Cf hCf hfB z
    rw [hz] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  have hbg : ∀ z : ℂ, ‖z‖=R → Real.log ‖g z‖ ≤ B := by
    intro z hz
    have hh := qar_quadratic_log_bound g Cg hCg hgB z
    rw [hz] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  have hL := qar_log_ratio_circle_L1 f g H hf hg hH hf0 hg0 he R B hRpos hn hbf hbg
  have hL' : Real.circleAverage (fun z => |(H z).re|) 0 R ≤ 2*B+D := by
    dsimp [D]
    linarith [neg_le_abs (Real.log ‖f 0‖),neg_le_abs (Real.log ‖g 0‖)]
  let A := 6*B+3*D+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hRe : ∀ w : ℂ, ‖w‖ < R/2 → (H w).re ≤ A := by
    intro w hw
    have hp := qar_poisson_real_from_L1 H hH R hRpos w hw.le
    dsimp [A]
    linarith
  refine ⟨r,hr,?_⟩
  intro z hz
  have hhalf : ‖z‖ ≤ (R/2)/2 := by rw [hz]; dsimp [r]; linarith
  have hb := qar_borel_half H hH (R/2) A (by positivity) hA hRe z hhalf
  have hRr : R=4*r := by dsimp [r]; ring
  have hrsq : 1 ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  have hB' : B ≤ 17*C*r^2 := by
    dsimp [B]
    rw [hRr]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hrsq)]
  have hD' : D ≤ D*r^2 := by nlinarith [mul_nonneg hD (sub_nonneg.mpr hrsq)]
  have hN' : ‖H 0‖ ≤ ‖H 0‖*r^2 := by nlinarith [mul_nonneg (norm_nonneg (H 0)) (sub_nonneg.mpr hrsq)]
  dsimp only [A] at hb
  nlinarith

end EntireGrowthA2

section GlobalThetaA2
open Filter Topology Set Metric

/-- Degree-zero cofinal growth gives constancy by maximum modulus and Liouville. -/
theorem qar_entire_cofinal_constant (F : ℂ → ℂ) (hF : ∀ z, AnalyticAt ℂ F z)
    (C : ℝ) (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧
      ∀ z : ℂ, ‖z‖=r → ‖F z‖ ≤ C) : ∀ z, F z=F 0 := by
  have hb (z : ℂ) : ‖F z‖ ≤ C := by
    obtain ⟨r,hr,hs⟩ := hg (‖z‖+1)
    have hd : DiffContOnCl ℂ F (Metric.ball (0:ℂ) r) :=
      (show DifferentiableOn ℂ F (closure (Metric.ball (0:ℂ) r)) from
        fun a _ => (hF a).differentiableAt.differentiableWithinAt).diffContOnCl
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
    · intro a ha
      change a ∈ closure (Metric.ball (0:ℂ) r) \ interior (Metric.ball (0:ℂ) r) at ha
      have hsub : closure (Metric.ball (0:ℂ) r) ⊆ Metric.closedBall (0:ℂ) r :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      have hle : ‖a‖ ≤ r := by
        have h := hsub ha.1
        simpa only [Metric.mem_closedBall,dist_zero_right] using h
      have hge : r ≤ ‖a‖ := by
        apply le_of_not_gt
        intro h
        apply ha.2
        rw [Metric.isOpen_ball.interior_eq]
        simpa only [Metric.mem_ball,dist_zero_right] using h
      exact hs a (le_antisymm hle hge)
    · apply subset_closure
      rw [Metric.mem_ball,dist_zero_right]
      have h := (le_max_right 1 (‖z‖+1)).trans hr
      linarith
  have hbd : Bornology.IsBounded (Set.range F) := by
    have hball : Bornology.IsBounded (Metric.closedBall (0:ℂ) C) := Metric.isBounded_closedBall
    apply hball.subset
    rintro _ ⟨z,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb z
  have hd : Differentiable ℂ F := fun z => (hF z).differentiableAt
  exact fun z => hd.apply_eq_apply_of_bounded hbd z 0

/-- Taking a divided difference lowers a cofinal growth exponent by one. -/
theorem qar_dslope_cofinal_growth (n : ℕ) (f : ℂ → ℂ) (C : ℝ)
    (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧
      ∀ z : ℂ, ‖z‖=r → ‖f z‖≤C*r^(n+1)) :
    ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧ ∀ z : ℂ, ‖z‖=r →
      ‖dslope f 0 z‖≤(C+‖f 0‖)*r^n := by
  have he (z : ℂ) : f z-f 0=z*dslope f 0 z := by
    simpa [smul_eq_mul] using (sub_smul_dslope f 0 z).symm
  intro M
  obtain ⟨r,hr,hs⟩ := hg M
  refine ⟨r,hr,?_⟩
  intro z hz
  have hr1 : 1≤r := (le_max_left _ _).trans hr
  have hr0 : 0<r := by linarith
  have hh := norm_sub_le (f z) (f 0)
  rw [he,norm_mul,hz] at hh
  have hp : 1≤r^(n+1) := one_le_pow₀ hr1
  have hc := mul_le_mul_of_nonneg_left hp (norm_nonneg (f 0))
  apply (le_of_mul_le_mul_left _ hr0)
  calc
    r*‖dslope f 0 z‖ ≤ ‖f z‖+‖f 0‖ := hh
    _ ≤ C*r^(n+1)+‖f 0‖ := add_le_add_left (hs z hz) _
    _ ≤ C*r^(n+1)+‖f 0‖*r^(n+1) := by linarith only [hc]
    _ = r*((C+‖f 0‖)*r^n) := by rw [pow_succ]; ring

/-- Quadratic growth on cofinal circles yields an actual quadratic polynomial. -/
theorem qar_entire_quadratic_of_cofinal (H : ℂ → ℂ) (hH : ∀ z, AnalyticAt ℂ H z)
    (C : ℝ) (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧
      ∀ z : ℂ, ‖z‖=r → ‖H z‖≤C*r^2) :
    ∃ a b c : ℂ, ∀ z, H z=a*z^2+b*z+c := by
  let G := dslope H 0
  let F := dslope G 0
  have hG : ∀ z, AnalyticAt ℂ G z := SAP.hill_entire_dslope H hH 0
  have hF : ∀ z, AnalyticAt ℂ F z := SAP.hill_entire_dslope G hG 0
  have hg1 := qar_dslope_cofinal_growth 1 H C hg
  have hg0 := qar_dslope_cofinal_growth 0 G (C+‖H 0‖) hg1
  have hgF : ∀ M : ℝ, ∃ r : ℝ, max 1 M ≤ r ∧ ∀ z : ℂ, ‖z‖=r →
      ‖F z‖ ≤ C+‖H 0‖+‖G 0‖ := by
    simpa only [pow_zero,mul_one] using hg0
  have hconst := qar_entire_cofinal_constant F hF _ hgF
  refine ⟨F 0,G 0,H 0,?_⟩
  intro z
  have h1 : H z-H 0=z*G z := by
    simpa [G,smul_eq_mul] using (sub_smul_dslope H 0 z).symm
  have h2 : G z-G 0=z*F z := by
    simpa [F,smul_eq_mul] using (sub_smul_dslope G 0 z).symm
  rw [hconst z] at h2
  calc
    H z = H 0+z*G z := by linear_combination h1
    _ = F 0*z^2+G 0*z+H 0 := by linear_combination z*h2

/-- Hadamard quotient rigidity for entire functions of quadratic exponential growth.
This proof uses Jensen, Poisson and Borel-Carathéodory rather than canonical products. -/
theorem qar_common_order_quadratic_quotient (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (ho : ∀ z, analyticOrderNatAt f z=analyticOrderNatAt g z)
    (hgf : QuadraticEntireGrowth f) (hgg : QuadraticEntireGrowth g) :
    ∃ a b c : ℂ, ∀ z, g z=f z*Complex.exp (a*z^2+b*z+c) := by
  obtain ⟨H,hH,he⟩ := qar_common_order_log_ratio f g hf hg hf0 hg0 ho
  obtain ⟨C,_,hC⟩ := qar_log_ratio_cofinal_growth f g H hf hg hH hf0 hg0 he hgf hgg
  obtain ⟨a,b,c,hq⟩ := qar_entire_quadratic_of_cofinal H hH C hC
  exact ⟨a,b,c,fun z => by rw [he z,hq z]⟩

/-- The actual logarithmic jet of an exponential is the second derivative of its exponent. -/
theorem qar_exp_actual_logJet (H : ℂ → ℂ) (hH : ∀ w, AnalyticAt ℂ H w) (z : ℂ) :
    actualLogJet (fun w => Complex.exp (H w)) z=deriv (deriv H) z := by
  let E : ℂ → ℂ := fun w => Complex.exp (H w)
  have h1 (w : ℂ) : deriv E w=E w*deriv H w :=
    ((Complex.hasDerivAt_exp (H w)).comp w (hH w).differentiableAt.hasDerivAt).deriv
  have hfun : deriv E = fun w => E w*deriv H w := funext h1
  have h2 : deriv (deriv E) z=(E z*deriv H z)*deriv H z+E z*deriv (deriv H) z := by
    rw [hfun]
    exact (((Complex.hasDerivAt_exp (H z)).comp z (hH z).differentiableAt.hasDerivAt).mul
      (hH z).deriv.differentiableAt.hasDerivAt).deriv
  change logJet (E z) (deriv E z) (deriv (deriv E) z)=_
  rw [h2,h1]
  unfold logJet
  have hn : E z ≠ 0 := Complex.exp_ne_zero _
  field_simp [hn] <;> ring

theorem qar_quadratic_first_deriv (a b c z : ℂ) :
    deriv (fun w : ℂ => a*w^2+b*w+c) z=2*a*z+b := by
  have h := ((((hasDerivAt_id z).pow 2).const_mul a).add
      ((hasDerivAt_id z).const_mul b)).add_const c
  convert h.deriv using 1 <;> simp <;> ring

theorem qar_quadratic_second_deriv (a b c z : ℂ) :
    deriv (deriv (fun w : ℂ => a*w^2+b*w+c)) z=2*a := by
  rw [show deriv (fun w : ℂ => a*w^2+b*w+c) = fun w => 2*a*w+b from
    funext (qar_quadratic_first_deriv a b c)]
  simpa using (((hasDerivAt_id z).const_mul (2*a)).add_const b).deriv

/-- Equal divisors of quadratic-growth entire theta functions force equal
potentials modulo an additive constant, away from the common zeros. -/
theorem qar_theta_common_order_difference (f g : ℂ → ℂ) (C0 C1 : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (ho : ∀ z, analyticOrderNatAt f z=analyticOrderNatAt g z)
    (hgf : QuadraticEntireGrowth f) (hgg : QuadraticEntireGrowth g) :
    ∃ c : ℂ, ∀ z, f z ≠ 0 → thetaPotential g C1 z-thetaPotential f C0 z=c := by
  obtain ⟨a,b,c,he⟩ := qar_common_order_quadratic_quotient f g hf hg hf0 hg0 ho hgf hgg
  let H : ℂ → ℂ := fun w => a*w^2+b*w+c
  let E : ℂ → ℂ := fun w => Complex.exp (H w)
  have hH (w : ℂ) : AnalyticAt ℂ H w :=
    ((analyticAt_const.mul (analyticAt_id.pow 2)).add (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  have hE (w : ℂ) : AnalyticAt ℂ E w := by
    apply Differentiable.analyticAt (f := E)
    intro z
    exact ((Complex.hasDerivAt_exp (H z)).comp z (hH z).differentiableAt.hasDerivAt).differentiableAt
  have hEq : g = fun w => f w*E w := funext he
  refine ⟨C1-C0-4*a,?_⟩
  intro z hz
  have hj := qar_actual_logJet_product f E z (hf z) (hE z) hz (Complex.exp_ne_zero _)
  have hjE : actualLogJet E z=2*a :=
    (qar_exp_actual_logJet H hH z).trans (qar_quadratic_second_deriv a b c z)
  unfold thetaPotential
  rw [hEq,hj,hjE]
  ring

/-- Irrational affine triples in the quadratic-growth theta class are rigid. -/
theorem qar_theta_irrational_affine_three (f0 f1 f2 : ℂ → ℂ) (C0 C1 C2 : ℂ)
    (h0 : ∀ z, AnalyticAt ℂ f0 z) (h1 : ∀ z, AnalyticAt ℂ f1 z)
    (h2 : ∀ z, AnalyticAt ℂ f2 z) (hn0 : f0 0 ≠ 0) (hn1 : f1 0 ≠ 0) (hn2 : f2 0 ≠ 0)
    (hg0 : QuadraticEntireGrowth f0) (hg1 : QuadraticEntireGrowth f1)
    (r : ℝ) (hr : NoIntRatio r) (e : ℝ) (he : 0 < e)
    (hreal : ∀ t ∈ Set.Ioo 0 e, thetaPotential f2 C2 (t:ℂ) =
      (1-(r:ℂ))*thetaPotential f0 C0 (t:ℂ)+(r:ℂ)*thetaPotential f1 C1 (t:ℂ)) :
    ∃ c : ℂ, ∀ z, f0 z ≠ 0 → thetaPotential f1 C1 z-thetaPotential f0 C0 z=c := by
  have ho := qar_theta_actual_three_orders f0 f1 f2 C0 C1 C2 h0 h1 h2 hn0 hn1 hn2 r hr e he hreal
  exact qar_theta_common_order_difference f0 f1 C0 C1 h0 h1 hn0 hn1 ho.1 hg0 hg1

/-- Explicit real-potential realization class. The remaining finite-gap
representation theorem must establish membership from SAP admissibility. -/
def ThetaRealizable (q : ℝ → ℝ) : Prop :=
  ∃ (f : ℂ → ℂ) (C : ℂ), (∀ z, AnalyticAt ℂ f z) ∧ QuadraticEntireGrowth f ∧
    (∀ t : ℝ, f (t:ℂ) ≠ 0) ∧ (∀ t : ℝ, thetaPotential f C (t:ℂ)=-(q t:ℂ))

/-- Real affine parameter rigidity, with no abstract PoleModel assumption. -/
theorem qar_theta_real_three_parameter_rigidity (f g : ℝ → ℝ) (x0 x1 x2 : ℝ)
    (hne : x1 ≠ x0) (hr : NoIntRatio ((x2-x0)/(x1-x0)))
    (h0 : ThetaRealizable (fun t => f t+x0*g t))
    (h1 : ThetaRealizable (fun t => f t+x1*g t))
    (h2 : ThetaRealizable (fun t => f t+x2*g t)) : ∀ t, g t=g 0 := by
  obtain ⟨F0,C0,ha0,hg0,hn0,he0⟩ := h0
  obtain ⟨F1,C1,ha1,hg1,hn1,he1⟩ := h1
  obtain ⟨F2,C2,ha2,_,hn2,he2⟩ := h2
  let r := (x2-x0)/(x1-x0)
  have hrel : r*(x1-x0)=x2-x0 := by
    dsimp [r]
    field_simp [sub_ne_zero.mpr hne]
  have hre : ∀ t ∈ Set.Ioo (0:ℝ) 1, thetaPotential F2 C2 (t:ℂ) =
      (1-(r:ℂ))*thetaPotential F0 C0 (t:ℂ)+(r:ℂ)*thetaPotential F1 C1 (t:ℂ) := by
    intro t _
    rw [he0,he1,he2]
    push_cast
    have hc : (r:ℂ)*((x1:ℂ)-(x0:ℂ))=(x2:ℂ)-(x0:ℂ) := by exact_mod_cast hrel
    linear_combination (g t:ℂ)*hc
  obtain ⟨d,hd⟩ := qar_theta_irrational_affine_three F0 F1 F2 C0 C1 C2 ha0 ha1 ha2
    (by simpa using hn0 0) (by simpa using hn1 0) (by simpa using hn2 0)
    hg0 hg1 r hr 1 one_pos hre
  intro t
  have ht := hd (t:ℂ) (hn0 t)
  rw [he1,he0] at ht
  have hz' := hd ((0:ℝ):ℂ) (hn0 0)
  rw [he1,he0] at hz'
  have hrt := congrArg Complex.re ht
  have hrz := congrArg Complex.re hz'
  simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hrt hrz
  have hp : (x1-x0)*(g t-g 0)=0 := by nlinarith [hrt,hrz]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))

end GlobalThetaA2


/-! ## A2 continuation: direct rigidity and parameter geometry in the theta class.
The only outstanding spectral bridge is the existence of a quadratic-growth
entire theta representative for every SAP-admissible potential. -/
section ThetaParameterGeometryA2
open Filter Topology Set

/-- Even without irrationality, actual local orders interpolate affinely. -/
theorem qar_theta_affine_order_identity (F0 F1 F2 : ℂ → ℂ) (C0 C1 C2 : ℂ)
    (h0 : ∀ z, AnalyticAt ℂ F0 z) (h1 : ∀ z, AnalyticAt ℂ F1 z)
    (h2 : ∀ z, AnalyticAt ℂ F2 z) (hn0 : F0 0 ≠ 0) (hn1 : F1 0 ≠ 0)
    (hn2 : F2 0 ≠ 0) (r : ℝ)
    (hre : ∀ t ∈ Set.Ioo (0:ℝ) 1, thetaPotential F2 C2 (t:ℂ) =
      (1-(r:ℂ))*thetaPotential F0 C0 (t:ℂ)+(r:ℂ)*thetaPotential F1 C1 (t:ℂ))
    (p : ℂ) : (analyticOrderNatAt F2 p : ℝ) =
      (1-r)*(analyticOrderNatAt F0 p : ℝ)+r*(analyticOrderNatAt F1 p : ℝ) := by
  have hg := meromorphic_affine_germs (thetaPotential F0 C0) (thetaPotential F1 C1)
    (thetaPotential F2 C2) r (qar_theta_actual_meromorphic F0 C0 h0)
    (qar_theta_actual_meromorphic F1 C1 h1) (qar_theta_actual_meromorphic F2 C2 h2)
    1 one_pos hre p
  have hp := principalPart_add
    (principalPart_scale (1-(r:ℂ)) (qar_theta_actual_principalPart F0 C0 p h0 hn0))
    (principalPart_scale (r:ℂ) (qar_theta_actual_principalPart F1 C1 p h1 hn1))
  have he := principalPart_unique (qar_theta_actual_principalPart F2 C2 p h2 hn2)
    (principalPart_congr hg.symm hp)
  have h := congrArg Complex.re he
  simp [Complex.mul_re, Complex.sub_re] at h
  linarith

/-- The real affine identity transports to any third theta representative. -/
theorem qar_theta_affine_real_identity (f g : ℝ → ℝ) (x0 x1 x : ℝ)
    (hne : x1 ≠ x0) (F0 F1 F : ℂ → ℂ) (C0 C1 C : ℂ)
    (h0 : ∀ t : ℝ, thetaPotential F0 C0 (t:ℂ)=-(f t+x0*g t:ℂ))
    (h1 : ∀ t : ℝ, thetaPotential F1 C1 (t:ℂ)=-(f t+x1*g t:ℂ))
    (hx : ∀ t : ℝ, thetaPotential F C (t:ℂ)=-(f t+x*g t:ℂ)) :
    ∀ t : ℝ, thetaPotential F C (t:ℂ) =
      (1-(((x-x0)/(x1-x0):ℝ):ℂ))*thetaPotential F0 C0 (t:ℂ)+
      (((x-x0)/(x1-x0):ℝ):ℂ)*thetaPotential F1 C1 (t:ℂ) := by
  intro t
  rw [h0,h1,hx]
  push_cast
  have hrel : ((x-x0)/(x1-x0))*(x1-x0)=x-x0 := by
    field_simp [sub_ne_zero.mpr hne]
  have hc : (((x-x0)/(x1-x0):ℝ):ℂ)*((x1:ℂ)-(x0:ℂ))=(x:ℂ)-(x0:ℂ) := by
    exact_mod_cast hrel
  push_cast at hc
  linear_combination (g t:ℂ)*hc

/-- Equality of all orders of two representatives forces the real affine
 direction to be constant, without using an abstract pole model. -/
theorem qar_theta_equal_orders_direction_constant (f g : ℝ → ℝ) (x0 x1 : ℝ)
    (hne : x1 ≠ x0) (F0 F1 : ℂ → ℂ) (C0 C1 : ℂ)
    (ha0 : ∀ z, AnalyticAt ℂ F0 z) (ha1 : ∀ z, AnalyticAt ℂ F1 z)
    (hg0 : QuadraticEntireGrowth F0) (hg1 : QuadraticEntireGrowth F1)
    (hn0 : ∀ t : ℝ, F0 (t:ℂ) ≠ 0) (hn1 : ∀ t : ℝ, F1 (t:ℂ) ≠ 0)
    (he0 : ∀ t : ℝ, thetaPotential F0 C0 (t:ℂ)=-(f t+x0*g t:ℂ))
    (he1 : ∀ t : ℝ, thetaPotential F1 C1 (t:ℂ)=-(f t+x1*g t:ℂ))
    (ho : ∀ p, analyticOrderNatAt F0 p=analyticOrderNatAt F1 p) : ∀ t, g t=g 0 := by
  obtain ⟨d,hd⟩ := qar_theta_common_order_difference F0 F1 C0 C1 ha0 ha1
    (by simpa using hn0 0) (by simpa using hn1 0) ho hg0 hg1
  intro t
  have ht := hd (t:ℂ) (hn0 t)
  rw [he1,he0] at ht
  have hz := hd ((0:ℝ):ℂ) (hn0 0)
  rw [he1,he0] at hz
  have hrt := congrArg Complex.re ht
  have hrz := congrArg Complex.re hz
  simp [Complex.sub_re,Complex.neg_re,Complex.mul_re] at hrt hrz
  have hp : (x1-x0)*(g t-g 0)=0 := by nlinarith [hrt,hrz]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))

/-- If the real direction is nonconstant, two distinct allowed parameters
 already determine a nonzero slope in the integer local order. -/
theorem qar_theta_detecting_order (f g : ℝ → ℝ) (x0 x1 : ℝ)
    (hne : x1 ≠ x0) (F0 F1 : ℂ → ℂ) (C0 C1 : ℂ)
    (ha0 : ∀ z, AnalyticAt ℂ F0 z) (ha1 : ∀ z, AnalyticAt ℂ F1 z)
    (hg0 : QuadraticEntireGrowth F0) (hg1 : QuadraticEntireGrowth F1)
    (hn0 : ∀ t : ℝ, F0 (t:ℂ) ≠ 0) (hn1 : ∀ t : ℝ, F1 (t:ℂ) ≠ 0)
    (he0 : ∀ t : ℝ, thetaPotential F0 C0 (t:ℂ)=-(f t+x0*g t:ℂ))
    (he1 : ∀ t : ℝ, thetaPotential F1 C1 (t:ℂ)=-(f t+x1*g t:ℂ))
    (hg : ¬ ∀ t, g t=g 0) : ∃ p, analyticOrderNatAt F0 p ≠ analyticOrderNatAt F1 p := by
  classical
  by_contra h
  apply hg
  apply qar_theta_equal_orders_direction_constant f g x0 x1 hne F0 F1 C0 C1
    ha0 ha1 hg0 hg1 hn0 hn1 he0 he1
  intro p
  by_contra hp
  exact h ⟨p,hp⟩

/-- The parameter lattice is derived from actual meromorphic functions and
 their integer zero orders, rather than assumed as a PoleModel field. -/
theorem qar_theta_parameter_lattice (f g : ℝ → ℝ) (x0 x1 : ℝ)
    (hne : x1 ≠ x0) (h0 : ThetaRealizable (fun t => f t+x0*g t))
    (h1 : ThetaRealizable (fun t => f t+x1*g t)) (hg : ¬ ∀ t, g t=g 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℝ, ThetaRealizable (fun t => f t+x*g t) →
      Integral ((x-x0)*s) := by
  obtain ⟨F0,C0,ha0,hg0,hn0,he0⟩ := h0
  obtain ⟨F1,C1,ha1,hg1,hn1,he1⟩ := h1
  have he0' : ∀ t : ℝ, thetaPotential F0 C0 (t:ℂ)=-(f t+x0*g t:ℂ) := by
    intro t; simpa using he0 t
  have he1' : ∀ t : ℝ, thetaPotential F1 C1 (t:ℂ)=-(f t+x1*g t:ℂ) := by
    intro t; simpa using he1 t
  obtain ⟨p,hp⟩ := qar_theta_detecting_order f g x0 x1 hne F0 F1 C0 C1
    ha0 ha1 hg0 hg1 hn0 hn1 he0' he1' hg
  let m0 : ℝ := analyticOrderNatAt F0 p
  let m1 : ℝ := analyticOrderNatAt F1 p
  let s := (m1-m0)/(x1-x0)
  have hm : m1 ≠ m0 := by
    intro h
    apply hp
    change (analyticOrderNatAt F1 p : ℝ) = (analyticOrderNatAt F0 p : ℝ) at h
    exact_mod_cast h.symm
  refine ⟨s,div_ne_zero (sub_ne_zero.mpr hm) (sub_ne_zero.mpr hne),?_⟩
  intro x hx
  obtain ⟨F,C,ha,_,hn,he⟩ := hx
  have he' : ∀ t : ℝ, thetaPotential F C (t:ℂ)=-(f t+x*g t:ℂ) := by
    intro t; simpa using he t
  let r := (x-x0)/(x1-x0)
  have hre := qar_theta_affine_real_identity f g x0 x1 x hne F0 F1 F C0 C1 C he0' he1' he'
  have hor := qar_theta_affine_order_identity F0 F1 F C0 C1 C ha0 ha1 ha
    (by simpa using hn0 0) (by simpa using hn1 0) (by simpa using hn 0) r
    (fun t _ => hre t) p
  have hrel : (x-x0)*s=(analyticOrderNatAt F p:ℝ)-m0 := by
    change (analyticOrderNatAt F p:ℝ)=(1-r)*m0+r*m1 at hor
    calc
      (x-x0)*s=r*(m1-m0) := by dsimp [s,r]; ring
      _ = (analyticOrderNatAt F p:ℝ)-m0 := by linarith [hor]
  rw [hrel]
  apply integral_sub
  · exact ⟨(analyticOrderNatAt F p:ℤ),by norm_cast⟩
  · exact ⟨(analyticOrderNatAt F0 p:ℤ),by dsimp [m0]; norm_cast⟩

/-- Explicit shifted integer grid for the entire allowed set. -/
theorem qar_theta_parameter_grid (f g : ℝ → ℝ) (x0 x1 : ℝ)
    (hne : x1 ≠ x0) (h0 : ThetaRealizable (fun t => f t+x0*g t))
    (h1 : ThetaRealizable (fun t => f t+x1*g t)) (hg : ¬ ∀ t, g t=g 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℝ, ThetaRealizable (fun t => f t+x*g t) →
      ∃ n : ℤ, x=x0+(n:ℝ)/s := by
  obtain ⟨s,hs,hgrid⟩ := qar_theta_parameter_lattice f g x0 x1 hne h0 h1 hg
  refine ⟨s,hs,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := hgrid x hx
  refine ⟨n,?_⟩
  have h := (eq_div_iff hs).2 hn
  linarith

/-- Nonconstant directions have uniformly separated allowed parameters. -/
theorem qar_theta_parameter_separation (f g : ℝ → ℝ) (hg : ¬ ∀ t, g t=g 0) :
    ∃ e : ℝ, 0<e ∧ ∀ x y : ℝ, ThetaRealizable (fun t => f t+x*g t) →
      ThetaRealizable (fun t => f t+y*g t) → x ≠ y → e ≤ |x-y| := by
  classical
  by_cases h : ∃ x y : ℝ, ThetaRealizable (fun t => f t+x*g t) ∧
    ThetaRealizable (fun t => f t+y*g t) ∧ y ≠ x
  · obtain ⟨x0,x1,h0,h1,hne⟩ := h
    obtain ⟨s,hs,hgrid⟩ := qar_theta_parameter_lattice f g x0 x1 hne h0 h1 hg
    refine ⟨1/|s|,div_pos zero_lt_one (abs_pos.mpr hs),?_⟩
    intro x y hx hy hxy
    have hi := integral_sub (hgrid x hx) (hgrid y hy)
    have he : (x-x0)*s-(y-x0)*s=(x-y)*s := by ring
    rw [he] at hi
    have hh := integral_abs_ge_one hi (mul_ne_zero (sub_ne_zero.mpr hxy) hs)
    rw [abs_mul] at hh
    exact (div_le_iff₀ (abs_pos.mpr hs)).2 hh
  · refine ⟨1,one_pos,?_⟩
    intro x y hx hy hxy
    exact (h ⟨x,y,hx,hy,Ne.symm hxy⟩).elim

/-- G01 for the actual theta class. -/
theorem qar_theta_interval_rigidity (f g : ℝ → ℝ) {lo hi : ℝ} (hlt : lo<hi)
    (h : ∀ x : ℝ, lo<x → x<hi → ThetaRealizable (fun t => f t+x*g t)) :
    ∀ t, g t=g 0 := by
  by_contra hg
  obtain ⟨e,he,hsep⟩ := qar_theta_parameter_separation f g hg
  exact separated_no_interval (A := fun x => ThetaRealizable (fun t => f t+x*g t)) he hlt hsep h

/-- G03: each allowed point has a uniform isolation neighbourhood. -/
theorem qar_theta_parameter_isolation (f g : ℝ → ℝ) (hg : ¬ ∀ t, g t=g 0) :
    ∃ e : ℝ, 0<e ∧ ∀ x y : ℝ, ThetaRealizable (fun t => f t+x*g t) →
      ThetaRealizable (fun t => f t+y*g t) → |x-y|<e → x=y := by
  obtain ⟨e,he,hsep⟩ := qar_theta_parameter_separation f g hg
  refine ⟨e,he,?_⟩
  intro x y hx hy hn
  by_contra hne
  exact (not_lt_of_ge (hsep x y hx hy hne)) hn

/-- G05: three squared masses with irrational spacing force a constant scale. -/
theorem qar_theta_scalar_three (a curv : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (x0 x1 x2 : ℝ) (hne : x1 ≠ x0) (hr : NoIntRatio ((x2-x0)/(x1-x0)))
    (h0 : ThetaRealizable (scalarMode a curv x0))
    (h1 : ThetaRealizable (scalarMode a curv x1))
    (h2 : ThetaRealizable (scalarMode a curv x2)) : ∀ s t, a s=a t := by
  apply positive_square_constant a ha (c := a 0 ^ 2)
  exact qar_theta_real_three_parameter_rigidity curv (fun t => a t ^ 2) x0 x1 x2 hne hr h0 h1 h2

/-- G05: an interval of squared masses in the theta class forces a constant scale. -/
theorem qar_theta_scalar_interval (a curv : ℝ → ℝ) (ha : ∀ t, 0<a t)
    {lo hi : ℝ} (hlt : lo<hi)
    (h : ∀ x : ℝ, lo<x → x<hi → ThetaRealizable (scalarMode a curv x)) :
    ∀ s t, a s=a t := by
  apply positive_square_constant a ha (c := a 0 ^ 2)
  exact qar_theta_interval_rigidity curv (fun t => a t ^ 2) hlt h

/-- Nonconstant positive scale factors admit only separated squared masses. -/
theorem qar_theta_scalar_separation (a curv : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (hn : ¬ ∀ s t, a s=a t) :
    ∃ e : ℝ, 0<e ∧ ∀ x y : ℝ, ThetaRealizable (scalarMode a curv x) →
      ThetaRealizable (scalarMode a curv y) → x ≠ y → e ≤ |x-y| := by
  have hg : ¬ ∀ t, a t ^ 2=a 0 ^ 2 := by
    intro h
    exact hn (positive_square_constant a ha h)
  exact qar_theta_parameter_separation curv (fun t => a t ^ 2) hg

/-- The sole global spectral representation obligation, isolated without
 introducing an axiom or assuming the desired rigidity conclusion. -/
def SAPThetaRepresentation (L : ℝ) (hL : 0<L) : Prop :=
  ∀ (q : ℝ → ℝ) (hc : Continuous q) (hp : Function.Periodic q L),
    SAP.HillSAPCanonicalPure hL hc hp → ThetaRealizable q

/-- Direct SAP-to-theta transfer for a family, using the canonical SAP predicate. -/
theorem qar_sap_theta_family (L : ℝ) (hL : 0<L) (bridge : SAPThetaRepresentation L hL)
    (q : ℝ → ℝ → ℝ) (A : ℝ → Prop)
    (h : ∀ x, A x → ∃ (hc : Continuous (q x)) (hp : Function.Periodic (q x) L),
      SAP.HillSAPCanonicalPure hL hc hp) :
    ∀ x, A x → ThetaRealizable (q x) := by
  intro x hx
  obtain ⟨hc,hp,ha⟩ := h x hx
  exact bridge (q x) hc hp ha

/-- G01 directly from canonical SAP once the global representation is proved. -/
theorem qar_sap_theta_interval (L : ℝ) (hL : 0<L) (bridge : SAPThetaRepresentation L hL)
    (f g : ℝ → ℝ) {lo hi : ℝ} (hlt : lo<hi)
    (h : ∀ x : ℝ, lo<x → x<hi → ∃ (hc : Continuous (fun t => f t+x*g t))
      (hp : Function.Periodic (fun t => f t+x*g t) L), SAP.HillSAPCanonicalPure hL hc hp) :
    ∀ t, g t=g 0 := by
  apply qar_theta_interval_rigidity f g hlt
  intro x hx hy
  obtain ⟨hc,hp,hq⟩ := h x hx hy
  exact bridge _ hc hp hq

/-- G05 directly from canonical SAP and a mass interval. -/
theorem qar_sap_theta_scalar_interval (L : ℝ) (hL : 0<L) (bridge : SAPThetaRepresentation L hL)
    (a curv : ℝ → ℝ) (ha : ∀ t, 0<a t) {lo hi : ℝ} (hlt : lo<hi)
    (h : ∀ x : ℝ, lo<x → x<hi → ∃ (hc : Continuous (scalarMode a curv x))
      (hp : Function.Periodic (scalarMode a curv x) L), SAP.HillSAPCanonicalPure hL hc hp) :
    ∀ s t, a s=a t := by
  apply qar_theta_scalar_interval a curv ha hlt
  intro x hx hy
  obtain ⟨hc,hp,hq⟩ := h x hx hy
  exact bridge _ hc hp hq

/-- G02 directly from canonical SAP with three irrationally spaced parameters. -/
theorem qar_sap_theta_three (L : ℝ) (hL : 0<L) (bridge : SAPThetaRepresentation L hL)
    (f g : ℝ → ℝ) (x0 x1 x2 : ℝ) (hne : x1 ≠ x0)
    (hr : NoIntRatio ((x2-x0)/(x1-x0)))
    (h0 : ∃ (hc : Continuous (fun t => f t+x0*g t))
      (hp : Function.Periodic (fun t => f t+x0*g t) L), SAP.HillSAPCanonicalPure hL hc hp)
    (h1 : ∃ (hc : Continuous (fun t => f t+x1*g t))
      (hp : Function.Periodic (fun t => f t+x1*g t) L), SAP.HillSAPCanonicalPure hL hc hp)
    (h2 : ∃ (hc : Continuous (fun t => f t+x2*g t))
      (hp : Function.Periodic (fun t => f t+x2*g t) L), SAP.HillSAPCanonicalPure hL hc hp) :
    ∀ t, g t=g 0 := by
  obtain ⟨hc0,hp0,hq0⟩ := h0
  obtain ⟨hc1,hp1,hq1⟩ := h1
  obtain ⟨hc2,hp2,hq2⟩ := h2
  exact qar_theta_real_three_parameter_rigidity f g x0 x1 x2 hne hr
    (bridge _ hc0 hp0 hq0) (bridge _ hc1 hp1 hq1) (bridge _ hc2 hp2 hq2)

end ThetaParameterGeometryA2


/-! A3 transfer foundation. Selected EBP package T/U local order proofs,
periodicity and trace rigidity, and FHT leading-coefficient recursion.
Adapted from the supplied EBP and FHT snapshots. The global finite-gap
representation, chart reachability and full field equivalence remain open. -/
section CrossProjectA3
open Filter Topology Set
open scoped Topology BigOperators

theorem qar_ebp_t_analytic_factor_order (f h : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) (hn : h 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), f s=s^n*h s) :
    analyticOrderAt f 0 = (n:ENat) := by
  apply (hf.analyticOrderAt_eq_natCast).2
  exact ⟨h,hh,hn,by simpa [smul_eq_mul] using he⟩

theorem qar_ebp_t_analytic_to_meromorphic_order (f : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (ho : analyticOrderAt f 0 = (n:ENat)) :
    meromorphicOrderAt f 0 = ((n:ℤ):WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq,ho,ENat.map_coe]

theorem qar_ebp_t_analytic_unit_order (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    meromorphicOrderAt f 0 = 0 := by
  apply (meromorphicOrderAt_eq_int_iff (n := 0) hf.meromorphicAt).2
  exact ⟨f,hf,hn,by simp⟩

/-- Actual analytic time coordinate: a zero of order n in its derivative
produces a zero of order n+1 in the centered time map. -/
theorem qar_ebp_t_time_order_from_derivative (tau : ℂ → ℂ) (n : ℕ)
    (ht : AnalyticAt ℂ tau 0)
    (hd : analyticOrderAt (deriv tau) 0 = (n:ENat)) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  calc
    _ = analyticOrderAt (deriv tau) 0 + 1 := ht.analyticOrderAt_deriv_add_one.symm
    _ = _ := by simp [hd]

/-- A weighted time derivative, with an analytic nonvanishing denominator,
determines the time ramification directly from the collision coordinate. -/
theorem qar_ebp_t_time_order_from_weighted_derivative (W D tau : ℂ → ℂ) (c : ℂ) (n : ℕ)
    (hW : AnalyticAt ℂ W 0) (hD : AnalyticAt ℂ D 0) (ht : AnalyticAt ℂ tau 0)
    (hD0 : D 0 ≠ 0) (hc : c ≠ 0)
    (ho : analyticOrderAt W 0 = (n:ENat))
    (he : ∀ᶠ s in 𝓝 (0:ℂ), D s*deriv tau s=c*W s) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  obtain ⟨q,hq,hq0,hfac⟩ := (hW.analyticOrderAt_eq_natCast).1 ho
  let A : ℂ → ℂ := fun s => c*q s/D s
  have hA : AnalyticAt ℂ A 0 := (analyticAt_const.mul hq).div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero (mul_ne_zero hc hq0) hD0
  apply qar_ebp_t_time_order_from_derivative tau n ht
  apply qar_ebp_t_analytic_factor_order (deriv tau) A n ht.deriv hA hA0
  filter_upwards [he,hfac,hD.continuousAt.eventually_ne hD0] with s hs hf hn
  have hf' : W s=s^n*q s := by simpa [smul_eq_mul] using hf
  rw [hf'] at hs
  change deriv tau s=s^n*(c*q s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  linear_combination hs

/-- The ordinary chart W=s has analytic order one. -/
theorem qar_ebp_t_ordinary_coordinate_order :
    analyticOrderAt (fun s : ℂ => s) 0 = (1:ENat) := by
  apply qar_ebp_t_analytic_factor_order (fun s : ℂ => s) (fun _ : ℂ => 1) 1
    analyticAt_id analyticAt_const one_ne_zero
  filter_upwards with s
  simp

/-- At a stationary collision z=s the conic identities give a genuine
analytic factor of order two, not just an assigned integer order. -/
theorem qar_ebp_t_stationary_coordinate_order (g d u0 : ℂ) (u W : ℂ → ℂ)
    (hg : g ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (huv : u 0=u0) (hW0 : W 0=0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2) :
    analyticOrderAt W 0 = (2:ENat) := by
  let D : ℂ → ℂ := fun s => W s+d*(u s+u0)
  let N : ℂ → ℂ := fun s => 2*g*d*(u s+u0)
  have hD : AnalyticAt ℂ D 0 := hW.add (analyticAt_const.mul (hu.add analyticAt_const))
  have hN : AnalyticAt ℂ N 0 := analyticAt_const.mul (hu.add analyticAt_const)
  have hsum : u0+u0 ≠ 0 := by
    intro h
    apply hu0
    linear_combination h/2
  have hD0 : D 0 ≠ 0 := by
    change W 0+d*(u 0+u0) ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero hd hsum
  have hN0 : N 0 ≠ 0 := by
    change 2*g*d*(u 0+u0) ≠ 0
    rw [huv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) hd) hsum
  let A : ℂ → ℂ := fun s => N s/D s
  have hA : AnalyticAt ℂ A 0 := hN.div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero hN0 hD0
  apply qar_ebp_t_analytic_factor_order W A 2 hW hA hA0
  filter_upwards [he,hs,hD.continuousAt.eventually_ne hD0] with s hf hj hn
  change W s=s^2*(N s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  dsimp [D,N]
  linear_combination hf+d*(u s+u0)*hj

noncomputable def qar_ebp_tCurvePotential (g d C : ℂ) (u W : ℂ → ℂ) : ℂ → ℂ :=
  fun s => (u s*W s+d*u s^2-2*g*C)/(g*W s)

/-- The curve potential is genuinely meromorphic in the curve chart and
has order minus the order of W; the numerator is an analytic unit. -/
theorem qar_ebp_t_curve_potential_order (g d C : ℂ) (u W : ℂ → ℂ) (n : ℕ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (ho : analyticOrderAt W 0 = (n:ENat)) :
    MeromorphicAt (qar_ebp_tCurvePotential g d C u W) 0 ∧
      meromorphicOrderAt (qar_ebp_tCurvePotential g d C u W) 0 = ((-(n:ℤ)):WithTop ℤ) := by
  let A : ℂ → ℂ := fun s => u s*W s+d*u s^2-2*g*C
  let D : ℂ → ℂ := fun s => g*W s
  have hA : AnalyticAt ℂ A 0 :=
    ((hu.mul hW).add (analyticAt_const.mul (hu.pow 2))).sub analyticAt_const
  have hG : AnalyticAt ℂ (fun _ : ℂ => g) 0 := analyticAt_const
  have hD : AnalyticAt ℂ D 0 := hG.mul hW
  have hAeq : A 0=2*g*C := by
    change u 0*W 0+d*u 0^2-2*g*C=2*g*C
    rw [hW0]
    linear_combination hc
  have hA0 : A 0 ≠ 0 := by
    rw [hAeq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hAo := qar_ebp_t_analytic_unit_order A hA hA0
  have hGo := qar_ebp_t_analytic_unit_order (fun _ : ℂ => g) hG hg
  have hWo := qar_ebp_t_analytic_to_meromorphic_order W n hW ho
  have hDo : meromorphicOrderAt D 0 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (fun s => g*W s) 0 = _
    rw [fun_meromorphicOrderAt_mul hG.meromorphicAt hW.meromorphicAt,hGo,hWo,zero_add]
  constructor
  · exact hA.meromorphicAt.fun_div hD.meromorphicAt
  · change meromorphicOrderAt (fun s => A s/D s) 0 = _
    have he : (0:WithTop ℤ)-((n:ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ) := by
      change ((0-(n:ℤ):ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ)
      simp
    rw [fun_meromorphicOrderAt_div hA.meromorphicAt hD.meromorphicAt,hAo,hDo,he]

/-- The actual order-composition theorem for meromorphic functions gives
an obstruction to descent through a ramified analytic time map. -/
theorem qar_ebp_t_ramified_meromorphic_obstruction (V tau : ℂ → ℂ) (k : ℕ) (p : ℤ)
    (hk : k ≠ 0) (hdiv : ¬ ∃ j : ℤ, j*(k:ℤ) = -p)
    (ht : AnalyticAt ℂ tau 0)
    (hto : analyticOrderAt (fun s => tau s-tau 0) 0 = (k:ENat))
    (hVo : meromorphicOrderAt V 0 = ((-p):WithTop ℤ)) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧ (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] V := by
  rintro ⟨F,hF,he⟩
  have hnc : ¬ Filter.EventuallyConst tau (𝓝 (0:ℂ)) := by
    intro hc
    have hh := eventuallyConst_iff_analyticOrderAt_sub_eq_top.mp hc
    rw [hto] at hh
    exact ENat.coe_ne_top k hh
  have hh := hF.meromorphicOrderAt_comp ht hnc
  rw [meromorphicOrderAt_congr he,hVo,hto] at hh
  have hmap : ENat.map (Nat.cast : ℕ → ℤ) (k:ENat)=((k:ℤ):WithTop ℤ) := rfl
  rw [hmap] at hh
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk
  have hk'' : ((k:ℤ):WithTop ℤ) ≠ 0 := by
    intro h
    exact hk' (WithTop.coe_injective h)
  have hfinite : meromorphicOrderAt F (tau 0) ≠ ⊤ := by
    intro htop
    rw [htop,WithTop.top_mul hk''] at hh
    exact WithTop.coe_ne_top hh
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hfinite
  rw [← hj,← WithTop.coe_mul] at hh
  exact hdiv ⟨j,(WithTop.coe_injective hh).symm⟩

/-- Ordinary collision: explicit analytic chart W=s and the weighted time
identity imply failure of meromorphic descent. -/
theorem qar_ebp_t_ordinary_collision_no_meromorphic (g d C : ℂ) (u z tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] qar_ebp_tCurvePotential g d C u (fun s => s) := by
  let D : ℂ → ℂ := fun s => 2*d*u s^2*z s
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul (hu.pow 2)).mul hz
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (pow_ne_zero 2 hu0)) hz0
  have hW : AnalyticAt ℂ (fun s : ℂ => s) 0 := analyticAt_id
  have hto := qar_ebp_t_time_order_from_weighted_derivative (fun s : ℂ => s) D tau 1 1
    hW hD ht hD0 one_ne_zero qar_ebp_t_ordinary_coordinate_order (by simpa [D] using he)
  have hp := (qar_ebp_t_curve_potential_order g d C u (fun s => s) 1 hg hC hu hW rfl hc
    qar_ebp_t_ordinary_coordinate_order).2
  apply qar_ebp_t_ramified_meromorphic_obstruction _ tau 2 1 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega

/-- Stationary collision: z=s, W has order two and the time map order three.
The exceptional stationary point is not an escape from the analytic no-go. -/
theorem qar_ebp_t_stationary_collision_no_meromorphic (g d C u0 : ℂ) (u W tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0) (ht : AnalyticAt ℂ tau 0)
    (huv : u 0=u0) (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2)
    (hj : ∀ᶠ s in 𝓝 (0:ℂ), (W s+d*u s)*u s*deriv tau s=2*g*W s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] qar_ebp_tCurvePotential g d C u W := by
  have hWo := qar_ebp_t_stationary_coordinate_order g d u0 u W hg hd hu0 hu hW huv hW0 he hs
  let D : ℂ → ℂ := fun s => (W s+d*u s)*u s
  have hD : AnalyticAt ℂ D 0 := (hW.add (analyticAt_const.mul hu)).mul hu
  have hD0 : D 0 ≠ 0 := by
    change (W 0+d*u 0)*u 0 ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero (mul_ne_zero hd hu0) hu0
  have hto := qar_ebp_t_time_order_from_weighted_derivative W D tau (2*g) 2 hW hD ht hD0
    (mul_ne_zero (by norm_num) hg) hWo hj
  have hp := (qar_ebp_t_curve_potential_order g d C u W 2 hg hC hu hW hW0 hc hWo).2
  apply qar_ebp_t_ramified_meromorphic_obstruction _ tau 3 2 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega


noncomputable def qar_ebp_uTimeD (D V : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => V
  | n+1 => fun s => deriv (qar_ebp_uTimeD D V n) s / D s

/-- All iterated time derivatives have the predicted exact pole orders.
Here D is the derivative of the time map in the chosen curve coordinate. -/
theorem qar_ebp_u_iterated_time_derivative_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (n : ℕ) :
    MeromorphicAt (qar_ebp_uTimeD D V n) 0 ∧
      meromorphicOrderAt (qar_ebp_uTimeD D V n) 0 = ((-p-(n:ℤ)*k:ℤ):WithTop ℤ) := by
  induction n with
  | zero => simpa [qar_ebp_uTimeD] using And.intro hV hVo
  | succ n ih =>
    have hneg : -p-(n:ℤ)*k < 0 := by
      have h := mul_nonneg (show 0 ≤ (n:ℤ) by positivity) hk.le
      linarith
    have hn : ((-p-(n:ℤ)*k:ℤ):ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt hneg)
    have hder := meromorphicOrderAt_deriv_eq_sub_one
      (f := qar_ebp_uTimeD D V n) (x := (0:ℂ)) (n := -p-(n:ℤ)*k) hn ih.2
    have hmd := ih.1.deriv
    constructor
    · exact hmd.fun_div hD
    · change meromorphicOrderAt (fun s => deriv (qar_ebp_uTimeD D V n) s/D s) 0 = _
      rw [fun_meromorphicOrderAt_div hmd hD,hder,hDo]
      change (((-p-(n:ℤ)*k-1)-(k-1):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      push_cast
      ring

/-- A differential monomial indexed by a list of derivative orders. -/
noncomputable def qar_ebp_uMonomial (D V : ℂ → ℂ) : List ℕ → ℂ → ℂ
  | [] => fun _ => 1
  | j::js => fun s => qar_ebp_uTimeD D V j s*qar_ebp_uMonomial D V js s

/-- The pole order of every actual differential monomial is the sum of
its constituent pole orders, including the empty constant monomial. -/
theorem qar_ebp_u_differential_monomial_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (js : List ℕ) :
    MeromorphicAt (qar_ebp_uMonomial D V js) 0 ∧
      meromorphicOrderAt (qar_ebp_uMonomial D V js) 0 =
        ((-(js.length:ℤ)*p-(js.sum:ℤ)*k:ℤ):WithTop ℤ) := by
  induction js with
  | nil =>
    have h : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    have ho := qar_ebp_t_analytic_unit_order (fun _ : ℂ => (1:ℂ)) h one_ne_zero
    constructor
    · exact h.meromorphicAt
    · simpa [qar_ebp_uMonomial] using ho
  | cons j js ih =>
    obtain ⟨hm,ho⟩ := qar_ebp_u_iterated_time_derivative_order D V k p hk hp hD hV hDo hVo j
    constructor
    · exact hm.fun_mul ih.1
    · change meromorphicOrderAt (fun s => qar_ebp_uTimeD D V j s*qar_ebp_uMonomial D V js s) 0 = _
      rw [fun_meromorphicOrderAt_mul hm ih.1,ho,ih.2]
      change (((-p-(j:ℤ)*k)+(-(js.length:ℤ)*p-(js.sum:ℤ)*k):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      ring


noncomputable def qar_fht_lead (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => ((2*(j:ℝ)+1)/(2*(j:ℝ)+2)) *
      (q*((j:ℝ)+1)^2-1) * qar_fht_lead q j

theorem qar_fht_lead_step (q : ℝ) (j : ℕ) :
    qar_fht_lead q (j+1) = ((2*(j:ℝ)+1)/(2*(j:ℝ)+2)) *
      (q*((j:ℝ)+1)^2-1) * qar_fht_lead q j := rfl

theorem qar_fht_lead_factor_nonzero (j : ℕ) :
    (2*(j:ℝ)+1)/(2*(j:ℝ)+2) ≠ 0 := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  exact div_ne_zero (by linarith) (by linarith)

theorem qar_fht_lead_zero_iff (q : ℝ) (n : ℕ) :
    qar_fht_lead q n = 0 ↔ ∃ j : ℕ, j < n ∧ q*((j:ℝ)+1)^2 = 1 := by
  induction n with
  | zero => simp [qar_fht_lead]
  | succ n ih =>
    rw [qar_fht_lead_step]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact (qar_fht_lead_factor_nonzero n h).elim
        · exact ⟨n, by omega, by linarith⟩
      · obtain ⟨j, hj, hq⟩ := ih.mp h
        exact ⟨j, by omega, hq⟩
    · rintro ⟨j, hj, hq⟩
      by_cases he : j = n
      · subst j
        have hz : q*((n:ℝ)+1)^2-1 = 0 := by linarith
        rw [hz, mul_zero, zero_mul]
      · have hh : j < n := by omega
        rw [ih.mpr ⟨j, hh, hq⟩, mul_zero]

theorem qar_fht_lead_at_quantized_index (n : ℕ) :
    qar_fht_lead (1/((n:ℝ)+1)^2) (n+1) = 0 := by
  apply (qar_fht_lead_zero_iff _ _).2
  refine ⟨n, by omega, ?_⟩
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hd : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  field_simp

theorem qar_fht_lead_before_quantized_index (j n : ℕ) (h : j ≤ n) :
    qar_fht_lead (1/((n:ℝ)+1)^2) j ≠ 0 := by
  intro hz
  obtain ⟨i, hi, he⟩ := (qar_fht_lead_zero_iff _ _).1 hz
  have hin : i < n := by omega
  have hc : (i:ℝ) < (n:ℝ) := by exact_mod_cast hin
  have h0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  have h1 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hd : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  have he' : ((i:ℝ)+1)^2 = ((n:ℝ)+1)^2 := by
    calc
      ((i:ℝ)+1)^2 = ((n:ℝ)+1)^2 * (1/((n:ℝ)+1)^2 * ((i:ℝ)+1)^2) := by field_simp
      _ = ((n:ℝ)+1)^2 := by rw [he, mul_one]
  have hp := mul_pos (show 0 < (n:ℝ)-(i:ℝ) by linarith)
    (show 0 < (n:ℝ)+(i:ℝ)+2 by linarith)
  nlinarith


theorem qar_ebp_n_periodic_attains_extrema (a : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic a T) (hc : Continuous a) :
    ∃ s t : ℝ, (∀ x, a s ≤ a x) ∧ (∀ x, a x ≤ a t) := by
  have hne : (Set.Icc (0:ℝ) T).Nonempty := ⟨0,le_rfl,hT.le⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨s,t,?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact hs ⟨hy.1,hy.2.le⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact ht ⟨hy.1,hy.2.le⟩

theorem qar_ebp_n_periodic_primitive_nonnegative (F f : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic F T) (hc : Continuous f)
    (hd : ∀ t, HasDerivAt F (f t) t) (hn : ∀ t, 0 ≤ f t) : ∀ t, f t=0 := by
  intro t
  have hlt : t < t+T := by linarith
  have hi : (∫ x in t..t+T, f x)=F (t+T)-F t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable t (t+T))
  rw [hp t,sub_self] at hi
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hn t) (Ne.symm hne)
  have hI := intervalIntegral.integral_pos hlt hc.continuousOn
    (fun x _ => hn x) ⟨t,⟨le_rfl,hlt.le⟩,hpos⟩
  rw [hi] at hI
  exact (lt_irrefl 0) hI

theorem qar_ebp_p_periodic_derivative_profile (f df : ℝ → ℝ) (T : ℝ)
    (hp : Function.Periodic f T) (hd : ∀ t, HasDerivAt f (df t) t) :
    Function.Periodic df T := by
  intro t
  have hc := (hd (t+T)).comp t ((hasDerivAt_id t).add_const T)
  have hc' : HasDerivAt (fun x => f (x+T)) (df (t+T)) t := by
    simpa [Function.comp_def] using hc
  have he : (fun x => f (x+T)) = f := funext hp
  rw [he] at hc'
  exact hc'.unique (hd t)


noncomputable def qar_ebp_anomaly (B C l a : ℝ) : ℝ := B*(C^2/a^8-l^2)
noncomputable def qar_ebp_traceResidual (g B C l L a : ℝ) : ℝ := 12*l+4*L-g*qar_ebp_anomaly B C l a

theorem qar_ebp_anomaly_strict_decrease (B C l a b : ℝ) (hB : 0 < B) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) : qar_ebp_anomaly B C l b < qar_ebp_anomaly B C l a := by
  have hb : 0 < b := lt_trans ha hab
  have hp : a^8 < b^8 := by gcongr
  have hpos : 0 < C^2 := sq_pos_of_ne_zero hC
  have hd : C^2/b^8 < C^2/a^8 := by
    apply (div_lt_div_iff₀ (by positivity : 0 < b^8) (by positivity : 0 < a^8)).2
    exact mul_lt_mul_of_pos_left hp hpos
  unfold qar_ebp_anomaly
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hd _) hB

theorem qar_ebp_anomaly_injective_positive (B C l a b : ℝ) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (h : qar_ebp_anomaly B C l a = qar_ebp_anomaly B C l b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := qar_ebp_anomaly_strict_decrease (-B) C l a b (by linarith) hC ha hab
      have hnEq : qar_ebp_anomaly (-B) C l a = qar_ebp_anomaly (-B) C l b := by
        calc
          qar_ebp_anomaly (-B) C l a = -qar_ebp_anomaly B C l a := by unfold qar_ebp_anomaly; ring
          _ = -qar_ebp_anomaly B C l b := by rw [h]
          _ = qar_ebp_anomaly (-B) C l b := by unfold qar_ebp_anomaly; ring
      linarith
    · exact (ne_of_lt (qar_ebp_anomaly_strict_decrease B C l a b hp hC ha hab)) h.symm
  · exact hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := qar_ebp_anomaly_strict_decrease (-B) C l b a (by linarith) hC hb hab
      have hnEq : qar_ebp_anomaly (-B) C l a = qar_ebp_anomaly (-B) C l b := by
        calc
          qar_ebp_anomaly (-B) C l a = -qar_ebp_anomaly B C l a := by unfold qar_ebp_anomaly; ring
          _ = -qar_ebp_anomaly B C l b := by rw [h]
          _ = qar_ebp_anomaly (-B) C l b := by unfold qar_ebp_anomaly; ring
      linarith
    · exact (ne_of_lt (qar_ebp_anomaly_strict_decrease B C l b a hp hC hb hab)) h

theorem qar_ebp_two_point_obstruction (g B C l L a b : ℝ) (hg : g ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h1 : qar_ebp_traceResidual g B C l L a = 0) (h2 : qar_ebp_traceResidual g B C l L b = 0) : False := by
  unfold qar_ebp_traceResidual at h1 h2
  have hm : g*qar_ebp_anomaly B C l a = g*qar_ebp_anomaly B C l b := by linarith
  have he : qar_ebp_anomaly B C l a = qar_ebp_anomaly B C l b := by
    have hz : g*(qar_ebp_anomaly B C l a-qar_ebp_anomaly B C l b)=0 := by rw [mul_sub, hm, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)
  exact hab (qar_ebp_anomaly_injective_positive B C l a b hB hC ha hb he)

theorem qar_ebp_elliptic_backreaction_obstruction (g B C l L : ℝ) (a : ℝ → ℝ) (s : Set ℝ)
    (hg : g ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : ∀ t ∈ s, 0 < a t)
    (hv : ∃ t ∈ s, ∃ u ∈ s, a t ≠ a u) :
    ¬ ∀ t ∈ s, qar_ebp_traceResidual g B C l L (a t) = 0 := by
  intro h
  obtain ⟨t, ht, u, hu, htu⟩ := hv
  exact qar_ebp_two_point_obstruction g B C l L (a t) (a u) hg hB hC (ha t ht) (ha u hu) htu (h t ht) (h u hu)



/-- A theta-realizable real potential admits a globally meromorphic extension. -/
theorem qar_theta_global_meromorphic_extension (q : ℝ → ℝ) (h : ThetaRealizable q) :
    ∃ F : ℂ → ℂ, (∀ p, MeromorphicAt F p) ∧
      (∀ t : ℝ, F (t:ℂ) = -(q t:ℂ)) := by
  obtain ⟨f,C,ha,_,_,he⟩ := h
  exact ⟨thetaPotential f C, qar_theta_actual_meromorphic f C ha, he⟩

/-- The EBP ordinary ramification obstruction rules out a theta potential
as the descending function in that chart, irrespective of global growth. -/
theorem qar_ebp_ordinary_excludes_theta (g d C : ℂ) (u z tau f : ℂ → ℂ) (A : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s)
    (hf : ∀ p, AnalyticAt ℂ f p) :
    ¬ (thetaPotential f A ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] qar_ebp_tCurvePotential g d C u (fun s => s) := by
  intro h
  exact qar_ebp_t_ordinary_collision_no_meromorphic g d C u z tau hg hC hd hu0 hz0 hu hz ht hc he
    ⟨thetaPotential f A, qar_theta_actual_meromorphic f A hf (tau 0), h⟩

/-- A terminating FHT leading coefficient selects a reciprocal square. -/
theorem qar_fht_termination_reciprocal_square (q : ℝ) (n : ℕ)
    (h : qar_fht_lead q n = 0) : ∃ j : ℕ, j < n ∧ q = 1/((j:ℝ)+1)^2 := by
  obtain ⟨j,hj,he⟩ := (qar_fht_lead_zero_iff q n).mp h
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hd : ((j:ℝ)+1)^2 ≠ 0 := by positivity
  exact ⟨j,hj,(eq_div_iff hd).2 he⟩

/-- Conversely a reciprocal-square coupling has a first terminating leading index. -/
theorem qar_fht_first_termination (j : ℕ) :
    qar_fht_lead (1/((j:ℝ)+1)^2) (j+1) = 0 ∧
      ∀ i ≤ j, qar_fht_lead (1/((j:ℝ)+1)^2) i ≠ 0 := by
  exact ⟨qar_fht_lead_at_quantized_index j, fun i hi => qar_fht_lead_before_quantized_index i j hi⟩

/-- Termination excludes zero and negative coupling. -/
theorem qar_fht_termination_positive (q : ℝ) (n : ℕ) (h : qar_fht_lead q n = 0) : 0 < q := by
  obtain ⟨j,_,rfl⟩ := qar_fht_termination_reciprocal_square q n h
  positivity

/-- All terminating leading couplings are at most one. -/
theorem qar_fht_termination_le_one (q : ℝ) (n : ℕ) (h : qar_fht_lead q n = 0) : q ≤ 1 := by
  obtain ⟨j,_,rfl⟩ := qar_fht_termination_reciprocal_square q n h
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  apply (div_le_iff₀ (by positivity : 0 < ((j:ℝ)+1)^2)).2
  nlinarith [sq_nonneg (j:ℝ)]

/-- Stationary collisions also exclude descent of any entire-theta potential. -/
theorem qar_ebp_stationary_excludes_theta (g d C u0 : ℂ) (u W tau f : ℂ → ℂ) (A : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0) (ht : AnalyticAt ℂ tau 0)
    (huv : u 0=u0) (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2)
    (hj : ∀ᶠ s in 𝓝 (0:ℂ), (W s+d*u s)*u s*deriv tau s=2*g*W s)
    (hf : ∀ p, AnalyticAt ℂ f p) :
    ¬ (thetaPotential f A ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] qar_ebp_tCurvePotential g d C u W := by
  intro h
  exact qar_ebp_t_stationary_collision_no_meromorphic g d C u0 u W tau hg hC hd hu0 hu hW ht huv hW0 hc he hs hj
    ⟨thetaPotential f A, qar_theta_actual_meromorphic f A hf (tau 0), h⟩

end CrossProjectA3

end QAR
