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
    exact Set.Ioo_infinite hlt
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
    field_simp [sub_ne_zero.mpr hz]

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
      exact hu.eventually_analyticAt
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
    let : ContractibleSpace (Set.univ : Set ℂ) :=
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
    (_hf0 : f 0 ≠ 0) (R : ℝ) (hR : 0 < R) (z : ℂ) :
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
  field_simp [hn]; ring

theorem qar_quadratic_first_deriv (a b c z : ℂ) :
    deriv (fun w : ℂ => a*w^2+b*w+c) z=2*a*z+b := by
  have h := ((((hasDerivAt_id z).pow 2).const_mul a).add
      ((hasDerivAt_id z).const_mul b)).add_const c
  convert h.deriv using 1 <;> simp ; ring

theorem qar_quadratic_second_deriv (a b c z : ℂ) :
    deriv (deriv (fun w : ℂ => a*w^2+b*w+c)) z=2*a := by
  rw [show deriv (fun w : ℂ => a*w^2+b*w+c) = fun w => 2*a*w+b from
    funext (qar_quadratic_first_deriv a b c)]
  simp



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
  simp [Complex.neg_re,Complex.mul_re] at hrt hrz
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
  rw [hf.meromorphicOrderAt_eq,ho,ENat.map_natCast]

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
    exact ENat.natCast_ne_top k hh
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


/-! A4: EBP's all-order differential polynomial and Lenard coefficient machinery.
The selected declarations are transferred from the supplied EBP source,
without importing EBP or changing the verified A3 declarations. -/
section EBPAlgebraA4
open Filter Topology
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def agActual (V : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => V
  | n+1 => deriv (agActual V n)

noncomputable def agActualMon (V : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [] => fun _ => 1
  | j::js => fun r => agActual V j r*agActualMon V js r

abbrev ajPoly := List (ℂ × List ℕ)

def ajDMon : List ℕ → List (List ℕ)
  | [] => []
  | j :: js => ((j+1) :: js) :: (ajDMon js).map (fun ks => j :: ks)

noncomputable def ajDiff (p : ajPoly) : ajPoly :=
  p.flatMap (fun x => (ajDMon x.2).map (fun js => (x.1,js)))

noncomputable def ajProd (p q : ajPoly) : ajPoly :=
  p.flatMap (fun x => q.map (fun y => (x.1*y.1,x.2++y.2)))

noncomputable def ajScale (c : ℂ) (p : ajPoly) : ajPoly :=
  p.map (fun x => (c*x.1,x.2))

def ajGrade (k m : ℕ) (p : ajPoly) : Prop :=
  ∀ x ∈ p, k ≤ x.2.length ∧ 2*x.2.length+x.2.sum=m

theorem aj_dmon_stats (js ks : List ℕ) (h : ks ∈ ajDMon js) :
    ks.length=js.length ∧ ks.sum=js.sum+1 := by
  induction js generalizing ks with
  | nil => simp [ajDMon] at h
  | cons j js ih =>
    simp only [ajDMon,List.mem_cons,List.mem_map] at h
    rcases h with h | ⟨ls,hl,rfl⟩
    · subst ks
      constructor
      · rfl
      · change (j+1)+js.sum=j+js.sum+1
        omega
    · obtain ⟨h₁,h₂⟩ := ih ls hl
      simp only [List.length_cons,List.sum_cons]
      omega

theorem aj_grade_append (k m : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade k m q) : ajGrade k m (p++q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

theorem aj_grade_weaken (k l m : ℕ) (p : ajPoly) (hkl : k≤l)
    (hp : ajGrade l m p) : ajGrade k m p := by
  intro x hx
  exact ⟨le_trans hkl (hp x hx).1,(hp x hx).2⟩

theorem aj_grade_scale (k m : ℕ) (c : ℂ) (p : ajPoly)
    (hp : ajGrade k m p) : ajGrade k m (ajScale c p) := by
  intro x hx
  unfold ajScale at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hp y hy

theorem aj_grade_prod (k l m n : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade l n q) :
    ajGrade (k+l) (m+n) (ajProd p q) := by
  intro x hx
  unfold ajProd at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  obtain ⟨hz₁,hz₂⟩ := hq z hz
  change k+l ≤ (y.2++z.2).length ∧ 2*(y.2++z.2).length+(y.2++z.2).sum=m+n
  rw [List.length_append,List.sum_append]
  omega

theorem aj_grade_diff (k m : ℕ) (p : ajPoly) (hp : ajGrade k m p) :
    ajGrade k (m+1) (ajDiff p) := by
  intro x hx
  unfold ajDiff at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨js,hjs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hs⟩ := aj_dmon_stats y.2 js hjs
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  change k≤js.length ∧ 2*js.length+js.sum=m+1
  omega

theorem aj_grade_flatMap (k m : ℕ) (is : List ℕ) (f : ℕ → ajPoly)
    (h : ∀ i ∈ is, ajGrade k m (f i)) : ajGrade k m (is.flatMap f) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  exact h i hi x hx

theorem aj_diff_cons_linear (c : ℂ) (j : ℕ) (p : ajPoly) :
    ajDiff ((c,[j])::p)=(c,[j+1])::ajDiff p := by
  rfl

theorem aj_grade_linear (j : ℕ) (c : ℂ) : ajGrade 1 (j+2) [(c,[j])] := by
  intro x hx
  have h : x=(c,[j]) := by simpa using hx
  subst x
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  omega

noncomputable def ajV : ajPoly := [(1,[0])]

noncomputable def ajRest (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  (ajScale (-4) (ajProd ajV (f (n+1))) ++
  (List.range n).flatMap (fun i =>
    (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
    ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i))))) ++
    ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i)))))) ++
  (List.range (n+1)).flatMap (fun i =>
    ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i))))

noncomputable def ajStep (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  ajDiff (ajDiff (f (n+1))) ++ ajRest n f

noncomputable def ajGD : ℕ → ajPoly
  | 0 => [(1,[])]
  | 1 => [(-2,[0])]
  | n+2 => ajStep n (fun i => if _h : i<n+2 then ajGD i else [])
termination_by n => n
decreasing_by omega

theorem aj_rest_grade (n : ℕ) (f : ℕ → ajPoly)
    (hf : ∀ i, 0 < i → i≤n+1 → ajGrade 1 (2*i) (f i)) :
    ajGrade 2 (2*(n+2)) (ajRest n f) := by
  have hV : ajGrade 1 2 ajV := by simpa [ajV] using aj_grade_linear 0 (1:ℂ)
  unfold ajRest
  apply aj_grade_append
  · apply aj_grade_append
    · apply aj_grade_scale
      have h := aj_grade_prod 1 1 2 (2*(n+1)) ajV (f (n+1)) hV (hf _ (by omega) (by omega))
      convert h using 1 ; omega
    · apply aj_grade_flatMap
      intro i hi
      have hin := List.mem_range.mp hi
      have h₁ := hf (i+1) (by omega) (by omega)
      have h₂ := hf (n-i) (by omega) (by omega)
      have hd₁ := aj_grade_diff _ _ _ h₁
      have hd₂ := aj_grade_diff _ _ _ h₂
      have hdd₂ := aj_grade_diff _ _ _ hd₂
      apply aj_grade_append
      · apply aj_grade_append
        · have h := aj_grade_prod _ _ _ _ _ _ h₁ hdd₂
          convert h using 1 ; omega
        · apply aj_grade_scale
          have h := aj_grade_prod _ _ _ _ _ _ hd₁ hd₂
          convert h using 1 ; omega
      · apply aj_grade_scale
        have hp := aj_grade_prod _ _ _ _ _ _ h₁ h₂
        have h := aj_grade_prod _ _ _ _ _ _ hV hp
        have h' := aj_grade_weaken 2 3 _ _ (by omega) h
        convert h' using 1 ; omega
  · apply aj_grade_flatMap
    intro i hi
    have hin := List.mem_range.mp hi
    apply aj_grade_scale
    have h := aj_grade_prod _ _ _ _ _ _ (hf (i+1) (by omega) (by omega))
      (hf (n+1-i) (by omega) (by omega))
    convert h using 1 ; omega

theorem aj_gd_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajGD n=(-2,[2*n-2])::p ∧ ajGrade 2 (2*n) p := by
  revert hn
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn
  by_cases h1 : n=1
  · subst n
    refine ⟨[],?_,?_⟩
    · simp [ajGD]
    · intro x hx
      simp at hx
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
    let f : ℕ → ajPoly := fun i => if _h : i<k+2 then ajGD i else []
    have hfn (i : ℕ) (hi : i≤k+1) : f i=ajGD i := by
      have he : i<k+2 := by omega
      simp [f,he]
    have hf (i : ℕ) (hi : 0 < i) (hil : i≤k+1) : ajGrade 1 (2*i) (f i) := by
      obtain ⟨p,hp,hg⟩ := ih i (by omega) hi
      rw [hfn i hil,hp]
      have hh := aj_grade_linear (2*i-2) (-2:ℂ)
      have hl : 2*i-2+2=2*i := by omega
      rw [hl] at hh
      exact aj_grade_append _ _ [(-2,[2*i-2])] p hh (aj_grade_weaken 1 2 _ _ (by omega) hg)
    obtain ⟨p,hp,hg⟩ := ih (k+1) (by omega) (by omega)
    refine ⟨ajDiff (ajDiff p) ++ ajRest k f,?_,?_⟩
    · rw [ajGD]
      change ajStep k f = _
      unfold ajStep
      rw [hfn (k+1) (by omega),hp,aj_diff_cons_linear,aj_diff_cons_linear]
      have he : 2*(k+1)-2+1+1=2*(k+2)-2 := by omega
      simp only [List.cons_append,he]
    · apply aj_grade_append
      · have h := aj_grade_diff _ _ _ (aj_grade_diff _ _ _ hg)
        convert h using 1
      · exact aj_rest_grade k f hf

theorem aj_gd_flow_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajDiff (ajGD n)=(-2,[2*n-1])::p ∧ ajGrade 2 (2*n+1) p := by
  obtain ⟨p,hp,hg⟩ := aj_gd_normal n hn
  refine ⟨ajDiff p,?_,aj_grade_diff _ _ _ hg⟩
  rw [hp,aj_diff_cons_linear]
  have he : 2*n-2+1=2*n-1 := by omega
  rw [he]

theorem aj_nonlinear_flow_weight (n : ℕ) (p : ajPoly)
    (hg : ajGrade 2 (2*n+1) p) (x : ℂ × List ℕ) (hx : x∈p) :
    2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1) := by
  obtain ⟨h₁,h₂⟩ := hg x hx
  exact ⟨h₁,by omega⟩

theorem aj_lower_flow_weight (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (x : ℂ × List ℕ) (hx : x∈ajDiff (ajGD m)) :
    (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
    (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal m hm
  rw [hp] at hx
  rcases List.mem_cons.mp hx with h | h
  · subst x
    left
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨True.intro, by omega⟩
  · right
    obtain ⟨h₁,h₂⟩ := hg x h
    exact ⟨h₁,by omega⟩

noncomputable def ajValue (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) : ℂ :=
  (p.map (fun x => x.1*agActualMon V x.2 r)).sum

noncomputable def ajStationary (n : ℕ) (c : ℕ → ℂ) : ajPoly :=
  ajDiff (ajGD n) ++ (List.range (n-1)).flatMap
    (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1))))

theorem aj_value_cons (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (x::p) r=x.1*agActualMon V x.2 r+ajValue V p r := by
  rfl

theorem aj_value_fin (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V p r=∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
  induction p with
  | nil => simp [ajValue]
  | cons x p ih =>
    rw [aj_value_cons]
    simp only [List.length_cons,Fin.sum_univ_succ]
    change x.1*agActualMon V x.2 r+ajValue V p r=
      x.1*agActualMon V x.2 r+∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r
    rw [ih]

theorem aj_stationary_normal (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) :
    ∃ p : ajPoly, ajStationary n c=(-2,[2*n-1])::p ∧
      ∀ x∈p, (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
        (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal n hn
  refine ⟨p++(List.range (n-1)).flatMap (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1)))),?_,?_⟩
  · unfold ajStationary
    rw [hp]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inr (aj_nonlinear_flow_weight n p hg x h)
    · obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
      unfold ajScale at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hin := List.mem_range.mp hi
      exact aj_lower_flow_weight (i+1) n (by omega) (by omega) y hy

theorem aj_list_sum_mul {α : Type*} (xs : List α) (f : α → ℂ) (c : ℂ) :
    (xs.map (fun x => c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem aj_monomial_derivative (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (js : List ℕ) :
    HasDerivAt (agActualMon V js)
      (((ajDMon js).map (fun ks => agActualMon V ks r)).sum) r := by
  induction js with
  | nil =>
    exact hasDerivAt_const r (1:ℂ)
  | cons j js ih =>
    have hd : HasDerivAt (agActual V j) (agActual V (j+1) r) r := (h j).hasDerivAt
    have hm := hd.mul ih
    have he : agActual V j*agActualMon V js=agActualMon V (j::js) := by funext x; rfl
    rw [he] at hm
    apply hm.congr_deriv
    change agActual V (j+1) r*agActualMon V js r+
      agActual V j r*((ajDMon js).map (fun ks => agActualMon V ks r)).sum=
      agActual V (j+1) r*agActualMon V js r+
      (((ajDMon js).map (fun ks => j::ks)).map (fun ks => agActualMon V ks r)).sum
    rw [List.map_map]
    change _=agActual V (j+1) r*agActualMon V js r+
      ((ajDMon js).map (fun ks => agActual V j r*agActualMon V ks r)).sum
    rw [aj_list_sum_mul]

theorem aj_value_append (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (p++q) r=ajValue V p r+ajValue V q r := by
  unfold ajValue
  rw [List.map_append,List.sum_append]

theorem aj_value_diff (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (p : ajPoly) :
    HasDerivAt (fun x => ajValue V p x) (ajValue V (ajDiff p) r) r := by
  induction p with
  | nil => exact hasDerivAt_const r (0:ℂ)
  | cons x p ih =>
    have hd := ((aj_monomial_derivative V r h x.2).const_mul x.1).add ih
    have he : (fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)=
        (fun r => ajValue V (x::p) r) := by
      funext y
      rfl
    change HasDerivAt ((fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)) _ r at hd
    rw [he] at hd
    apply hd.congr_deriv
    have hf : ajDiff (x::p)=(ajDMon x.2).map (fun js => (x.1,js))++ajDiff p := by rfl
    rw [hf,aj_value_append]
    have hscale : ajValue V ((ajDMon x.2).map (fun js => (x.1,js))) r=
        x.1*((ajDMon x.2).map (fun ks => agActualMon V ks r)).sum := by
      unfold ajValue
      rw [List.map_map]
      exact aj_list_sum_mul _ _ _
    rw [hscale]

theorem ao_resolvent_cancellation {A : Type*} [CommRing A]
    (q R R1 R2 R3 V V1 : A) (hR : IsUnit R) (h2 : IsUnit (2:A))
    (hd : 2*R*R1=q*(2*R1*R2+2*R*R3-2*R1*R2-4*V1*R^2-8*V*R*R1)) :
    R1=q*(R3-4*V*R1-2*V1*R) := by
  have h : (2*R)*(R1-q*(R3-4*V*R1-2*V1*R))=0 := by
    linear_combination hd
  have hu := h2.mul hR
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at h
  have he := congrArg (fun x : A => (↑(u⁻¹):A)*x) h
  exact sub_eq_zero.mp (by simpa [← mul_assoc] using he)

theorem ao_lax_commutator_jet (f f1 f2 f3 V V1 ψ ψ1 ψ2 ψ3 : ℂ) :
    -(f2*ψ1+2*f1*ψ2+f*ψ3-(f3*ψ+2*f2*ψ1+f1*ψ2)/2)
      +V*(f*ψ1-f1*ψ/2)
      -(f*(-ψ3+V1*ψ+V*ψ1)-f1*(-ψ2+V*ψ)/2)
    = -2*f1*ψ2+(f3/2-f*V1)*ψ := by ring

theorem ao_lax_eigenfunction_reduction (f f1 f3 V V1 E ψ ψ2 : ℂ)
    (h : ψ2=(V-E)*ψ) :
    -2*f1*ψ2+(f3/2-f*V1)*ψ =
      ((f3-4*V*f1-2*V1*f)/2+2*E*f1)*ψ := by
  rw [h]; ring

theorem ao_lenard_lax_step (f f1 f3 V V1 next E : ℂ)
    (h : next=f3-4*V*f1-2*V1*f) :
    (f3/2-f*V1)-2*f1*(V-E)=next/2+2*E*f1 := by rw [h]; ring

theorem ao_lax_telescoping (n : ℕ) (E : ℂ) (d : ℕ → ℂ) (h0 : d 0=0) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j))=d n/2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range n, (-(4*E))^(n+1-1-j)*(d (j+1)/2+2*E*d j))=
        (-(4*E))*(∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : n+1-1-j=(n-1-j)+1 := by omega
      rw [he,pow_succ]; ring
    rw [hsum,ih]
    rw [show n+1-1-n=0 by omega,pow_zero,one_mul]; ring

theorem ao_monomial_append (V : ℝ → ℂ) (xs ys : List ℕ) (r : ℝ) :
    agActualMon V (xs++ys) r=agActualMon V xs r*agActualMon V ys r := by
  induction xs with
  | nil => simp [agActualMon]
  | cons j js ih =>
    change agActual V j r*agActualMon V (js++ys) r=
      (agActual V j r*agActualMon V js r)*agActualMon V ys r
    rw [ih,mul_assoc]

theorem ao_value_scale (V : ℝ → ℂ) (c : ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V (ajScale c p) r=c*ajValue V p r := by
  induction p with
  | nil => simp [ajValue,ajScale]
  | cons x p ih =>
    change ajValue V ((c*x.1,x.2)::ajScale c p) r=c*ajValue V (x::p) r
    rw [aj_value_cons,aj_value_cons,ih]; ring

theorem ao_value_map_prod (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (p.map (fun y => (x.1*y.1,x.2++y.2))) r=
      (x.1*agActualMon V x.2 r)*ajValue V p r := by
  induction p with
  | nil => simp [ajValue]
  | cons y p ih =>
    rw [List.map_cons,aj_value_cons,aj_value_cons,ih,ao_monomial_append]; ring

theorem ao_value_prod (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (ajProd p q) r=ajValue V p r*ajValue V q r := by
  induction p with
  | nil => simp [ajValue,ajProd]
  | cons x p ih =>
    change ajValue V ((q.map (fun y => (x.1*y.1,x.2++y.2)))++ajProd p q) r=
      ajValue V (x::p) r*ajValue V q r
    rw [aj_value_append,ao_value_map_prod,ih,aj_value_cons]; ring

theorem ao_value_flat_range (V : ℝ → ℂ) (f : ℕ → ajPoly) (n : ℕ) (r : ℝ) :
    ajValue V ((List.range n).flatMap f) r=∑ i ∈ Finset.range n, ajValue V (f i) r := by
  induction n with
  | zero => simp [ajValue]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,aj_value_append,ih,Finset.sum_range_succ]

noncomputable def aoIter (j : ℕ) (p : ajPoly) : ajPoly :=
  match j with
  | 0 => p
  | j+1 => ajDiff (aoIter j p)

noncomputable def aoF (V : ℝ → ℂ) (j n : ℕ) (r : ℝ) : ℂ := ajValue V (aoIter j (ajGD n)) r

theorem ao_f_derivative (V : ℝ → ℂ) (j n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (aoF V j n) (aoF V (j+1) n r) r :=
  aj_value_diff V r h (aoIter j (ajGD n))

theorem ao_f_initial (V : ℝ → ℂ) (r : ℝ) :
    aoF V 0 0 r=1 ∧ aoF V 1 0 r=0 ∧ aoF V 2 0 r=0 ∧ aoF V 3 0 r=0 ∧
    aoF V 0 1 r=-2*V r := by
  simp [aoF,aoIter,ajGD,ajDiff,ajDMon,ajValue,agActualMon,agActual]

noncomputable def aoConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), f i*g (n-i)

theorem ao_conv_split (f g : ℕ → ℂ) (n : ℕ) :
    aoConv f g (n+1)=f 0*g (n+1)+(∑ i ∈ Finset.range n, f (i+1)*g (n-i))+
      f (n+1)*g 0 := by
  unfold aoConv
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have he : (∑ i ∈ Finset.range n, f (i+1)*g (n+1-(i+1)))=
      ∑ i ∈ Finset.range n, f (i+1)*g (n-i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+1-(i+1)=n-i by omega]
  rw [he]
  simp only [Nat.sub_zero,Nat.sub_self]
  ring

set_option maxHeartbeats 4000000 in
theorem ao_evaluated_step (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoF V 0 (n+2) r=aoF V 2 (n+1) r-4*V r*aoF V 0 (n+1) r+
    (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r))-
    (∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r)/2 := by
  let f : ℕ → ajPoly := fun i => if i<n+2 then ajGD i else []
  have hf (i : ℕ) (hi : i<n+2) : f i=ajGD i := by simp [f,hi]
  have hV : ajValue V ajV r=V r := by simp [ajV,ajValue,agActualMon,agActual]
  change ajValue V (ajGD (n+2)) r=_
  rw [ajGD]
  change ajValue V (ajStep n f) r=_
  unfold ajStep ajRest
  rw [aj_value_append,aj_value_append,aj_value_append,ao_value_scale,ao_value_prod,hV,hf (n+1) (by omega),
    ao_value_flat_range,ao_value_flat_range]
  have hsum : (∑ i ∈ Finset.range n, ajValue V
      (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
       ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i)))) ++
       ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i))))) r)=
      ∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [aj_value_append,ao_value_scale,ao_value_prod,hV,hf (i+1) (by omega),hf (n-i) (by omega),aoF,aoIter]
    ring
  have hsum₂ : (∑ i ∈ Finset.range (n+1), ajValue V
      (ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i)))) r)=
      (-(1:ℂ)/2)*(∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ao_value_scale,ao_value_prod,hf (i+1) (by omega),hf (n+1-i) (by omega)]
    rfl
  rw [hsum,hsum₂]
  simp only [aoF,aoIter]
  ring

theorem ao_resolvent_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) (n+1)=
      2*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 2 i r) n-
      aoConv (fun i => aoF V 1 i r) (fun i => aoF V 1 i r) n-
      4*V r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n := by
  obtain ⟨h0,h1,h2,_,h01⟩ := ao_f_initial V r
  cases n with
  | zero => simp [aoConv,Finset.sum_range_succ,h0,h1,h2,h01]; ring
  | succ n =>
    rw [ao_conv_split,ao_conv_split,ao_conv_split,ao_conv_split]
    simp only [h0,h1,h2,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    have h := ao_evaluated_step V r n
    have hsum : (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)) =
      (∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 2 (n-i) r)-
      (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2-
      2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
      have hB : (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r/2)=
          (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2 := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      have hC : (∑ i ∈ Finset.range n, 2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)=
          2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hB,hC]
    rw [hsum] at h
    linear_combination 2*h

theorem ao_conv_derivative (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (fun t => aoConv (fun i => aoF V j i t) (fun i => aoF V k i t) n)
      (aoConv (fun i => aoF V (j+1) i r) (fun i => aoF V k i r) n+
       aoConv (fun i => aoF V j i r) (fun i => aoF V (k+1) i r) n) r := by
  unfold aoConv
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (ao_f_derivative V j i r h).mul (ao_f_derivative V k (n-i) r h)

noncomputable def aoSeries (V : ℝ → ℂ) (j : ℕ) (r : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun i => aoF V j i r)

theorem ao_series_conv (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ) :
    PowerSeries.coeff n (aoSeries V j r*aoSeries V k r)=
      aoConv (fun i => aoF V j i r) (fun i => aoF V k i r) n := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [aoSeries,aoConv]

theorem ao_differentiated_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) (n+1)+
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) (n+1)=
    2*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 3 i r) n)-
    (aoConv (fun i => aoF V 2 i r) (fun i => aoF V 1 i r) n+
       aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n)-
    (4*agActual V 1 r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n+
     4*V r*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) n)) := by
  have hv : HasDerivAt V (agActual V 1 r) r := (h 0).hasDerivAt
  have hl := ao_conv_derivative V 0 0 (n+1) r h
  have hr := (((ao_conv_derivative V 0 2 n r h).const_mul 2).sub
    (ao_conv_derivative V 1 1 n r h)).sub
      ((hv.const_mul 4).mul (ao_conv_derivative V 0 0 n r h))
  have he : (fun t => aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) (n+1))=
      (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) :=
    funext (fun t => ao_resolvent_coeff V t n)
  change HasDerivAt (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) _ r at hr
  rw [← he] at hr
  exact hl.unique hr

theorem ao_differentiated_series (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoSeries V 1 r*aoSeries V 0 r+aoSeries V 0 r*aoSeries V 1 r=
      PowerSeries.X*(PowerSeries.C (2:ℂ)*(aoSeries V 1 r*aoSeries V 2 r+
        aoSeries V 0 r*aoSeries V 3 r)-
        (aoSeries V 2 r*aoSeries V 1 r+aoSeries V 1 r*aoSeries V 2 r)-
        (PowerSeries.C (4*agActual V 1 r)*(aoSeries V 0 r*aoSeries V 0 r)+
        PowerSeries.C (4*V r)*(aoSeries V 1 r*aoSeries V 0 r+
          aoSeries V 0 r*aoSeries V 1 r))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have h0 := ao_f_initial V r
    simp [map_add,ao_series_conv,aoConv,h0.1,h0.2.1]
  | succ n =>
    simpa only [map_add,map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
      ao_series_conv] using ao_differentiated_coeff V r n h

set_option maxHeartbeats 4000000 in
theorem ao_lenard_all_orders (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) (n : ℕ) :
    aoF V 1 (n+1) r=aoF V 3 n r-4*V r*aoF V 1 n r-2*agActual V 1 r*aoF V 0 n r := by
  let R := aoSeries V 0 r
  let R1 := aoSeries V 1 r
  let R3 := aoSeries V 3 r
  let W : PowerSeries ℂ := PowerSeries.C (V r)
  let W1 : PowerSeries ℂ := PowerSeries.C (agActual V 1 r)
  have hd := ao_differentiated_series V r h
  have h4 : PowerSeries.C (4*V r)=4*W := by simp only [W,map_mul,map_ofNat]
  have h4' : PowerSeries.C (4*agActual V 1 r)=4*W1 := by simp only [W1,map_mul,map_ofNat]
  have h2 : PowerSeries.C (2:ℂ)=(2:PowerSeries ℂ) := by simp only [map_ofNat]
  rw [h4,h4',h2] at hd
  have he : (2*R)*(R1-PowerSeries.X*(R3-4*W*R1-2*W1*R))=0 := by
    dsimp [R,R1,R3,W,W1]
    linear_combination hd
  have hR0 : R≠0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    have hf := (ao_f_initial V r).1
    simp [R,aoSeries,hf] at hc
  have htwo : (2:PowerSeries ℂ) ≠ 0 := by
    rw [← h2]
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp at hc
  have hr : R1=PowerSeries.X*(R3-4*W*R1-2*W1*R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero htwo hR0))
  have hcoef := congrArg (PowerSeries.coeff (n+1)) hr
  have hw4 : 4*W=PowerSeries.C (4*V r) := h4.symm
  have hw2 : 2*W1=PowerSeries.C (2*agActual V 1 r) := by simp only [W1,map_mul,map_ofNat]
  rw [hw4,hw2] at hcoef
  simpa only [R,R1,R3,aoSeries,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,
    map_sub,PowerSeries.coeff_C_mul,mul_assoc] using hcoef

theorem ao_actual_lax_telescoping (V : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) t) (n : ℕ) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*
      (aoF V 3 j t/2-aoF V 0 j t*agActual V 1 t-
        2*aoF V 1 j t*(V t-E)))=aoF V 1 n t/2 := by
  rw [← ao_lax_telescoping n E (fun j => aoF V 1 j t) (ao_f_initial V t).2.1]
  apply Finset.sum_congr rfl
  intro j _
  rw [ao_lenard_all_orders V t h j]
  ring

theorem ao_operator_telescoping {A : Type*} [Ring A] (L : A) (d : ℕ → A)
    (h0 : d 0=0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))=d n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n+1-1-j))=
        (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))*(-4*L) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n+1-1-j=(n-1-j)+1 by omega,pow_succ]
      exact (mul_assoc _ _ _).symm
    rw [he,ih,show n+1-1-n=0 by omega,pow_zero,mul_one]
    noncomm_ring

theorem ao_operator_power_commute {A : Type*} [Ring A] (L : A) (n : ℕ) :
    (-4*L)^n*L=L*(-4*L)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (-4*L)^n*(-4*L)*L = (-4*L)^n*L*(-4*L) := by noncomm_ring
      _ = L*((-4*L)^n*(-4*L)) := by rw [ih,mul_assoc]

theorem ao_operator_lax_sum {A : Type*} [Ring A] (L : A) (P d : ℕ → A)
    (h0 : d 0=0) (n : ℕ)
    (h : ∀ j<n, L*P j-P j*L=d (j+1)+4*d j*L) :
    L*(∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))-
      (∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))*L=d n := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← ao_operator_telescoping L d h0 n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← h j (Finset.mem_range.mp hj),mul_assoc,ao_operator_power_commute L (n-1-j),sub_mul]
  noncomm_ring

abbrev atSmooth (f : ℝ → ℂ) : Prop := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f

theorem at_jet_derivative (f : ℝ → ℂ) (n : ℕ) (t : ℝ)
    (h : DifferentiableAt ℝ (agActual f n) t) :
    HasDerivAt (agActual f n) (agActual f (n+1) t) t := h.hasDerivAt

theorem at_smooth_deriv (f : ℝ → ℂ) (hf : atSmooth f) : atSmooth (deriv f) := by
  exact (contDiff_infty_iff_deriv.mp hf).2

theorem at_smooth_actual (f : ℝ → ℂ) (hf : atSmooth f) (n : ℕ) : atSmooth (agActual f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact at_smooth_deriv _ ih

theorem at_smooth_all_jets (f : ℝ → ℂ) (hf : atSmooth f) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (agActual f n) t :=
  ((contDiff_infty_iff_deriv.mp (at_smooth_actual f hf n)).1 t)

theorem ax30_stationary_sum (V : ℝ → ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ajValue V (ajStationary n c) t = aoF V 1 n t+
      ∑ i ∈ Finset.range (n-1), c (i+1)*aoF V 1 (i+1) t := by
  unfold ajStationary
  rw [aj_value_append,ao_value_flat_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact ao_value_scale V (c (i+1)) (ajDiff (ajGD (i+1))) t

noncomputable def ax32Mix (V : ℝ → ℂ) (c : ℕ → ℂ) (j n : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), c (n-i)*aoF V j i t

theorem ax32_mix_derivative (V : ℝ → ℂ) (c : ℕ → ℂ) (j n : ℕ) (t : ℝ)
    (hV : atSmooth V) : HasDerivAt (ax32Mix V c j n) (ax32Mix V c (j+1) n t) t := by
  unfold ax32Mix
  apply HasDerivAt.fun_sum
  intro i _
  exact (ao_f_derivative V j i t (fun k => at_smooth_all_jets V hV k t)).const_mul _

theorem ax32_mix_initial (V : ℝ → ℂ) (c : ℕ → ℂ) (t : ℝ) :
    ax32Mix V c 0 0 t=c 0 := by
  simp [ax32Mix,(ao_f_initial V t).1]

theorem ax32_mix_lenard (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (t : ℝ)
    (hV : atSmooth V) :
    ax32Mix V c 1 (n+1) t=ax32Mix V c 3 n t-4*V t*ax32Mix V c 1 n t-
      2*agActual V 1 t*ax32Mix V c 0 n t := by
  unfold ax32Mix
  rw [Finset.sum_range_succ']
  rw [(ao_f_initial V t).2.1,mul_zero,add_zero]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n+1-(i+1)=n-i by omega,
    ao_lenard_all_orders V t (fun k => at_smooth_all_jets V hV k t) i]
  ring

theorem ax32_mix_congr (V : ℝ → ℂ) (c d : ℕ → ℂ) (j n : ℕ) (t : ℝ)
    (h : ∀ k≤n, c k=d k) : ax32Mix V c j n t=ax32Mix V d j n t := by
  unfold ax32Mix
  apply Finset.sum_congr rfl
  intro i _
  rw [h (n-i) (Nat.sub_le _ _)]

theorem ax32_mix_update (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (a : ℂ) (t : ℝ) :
    ax32Mix V (Function.update c n (c n+a)) 0 n t=ax32Mix V c 0 n t+a := by
  unfold ax32Mix
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [Nat.sub_zero,Function.update_self,(ao_f_initial V t).1,mul_one]
  have he : (∑ i ∈ Finset.range n, Function.update c n (c n+a) (n-(i+1))*aoF V 0 (i+1) t)=
      ∑ i ∈ Finset.range n, c (n-(i+1))*aoF V 0 (i+1) t := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn := Finset.mem_range.mp hi
    rw [Function.update_of_ne (show n-(i+1)≠n by omega)]
  rw [he]
  ring

def ax32Chain (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) : Prop :=
  (∀ t, F 0 t=1) ∧ (∀ k≤N, atSmooth (F k)) ∧
    ∀ k<N, ∀ t, agActual (F (k+1)) 1 t=agActual (F k) 3 t-
      4*V t*agActual (F k) 1 t-2*agActual V 1 t*F k t

theorem ax32_mix_jets (V : ℝ → ℂ) (c : ℕ → ℂ) (n j : ℕ) (hV : atSmooth V) :
    agActual (ax32Mix V c 0 n) j=ax32Mix V c j n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change deriv (agActual (ax32Mix V c 0 n) j)=_
    rw [ih]
    funext t
    exact (ax32_mix_derivative V c j n t hV).deriv

theorem ax32_chain_normalization (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hV : atSmooth V) (hF : ax32Chain V F N) :
    ∃ c : ℕ → ℂ, c 0=1 ∧ ∀ k≤N, F k=ax32Mix V c 0 k := by
  induction N with
  | zero =>
    refine ⟨fun _ => 1,rfl,?_⟩
    intro k hk
    have he : k=0 := by omega
    subst k
    funext t
    rw [ax32_mix_initial,hF.1]
  | succ N ih =>
    have hp : ax32Chain V F N := ⟨hF.1,fun k hk => hF.2.1 k (by omega),
      fun k hk => hF.2.2 k (by omega)⟩
    obtain ⟨c,hc,hrep⟩ := ih hp
    have hprev := hrep N le_rfl
    have hd (t : ℝ) : HasDerivAt (fun r => F (N+1) r-ax32Mix V c 0 (N+1) r) 0 t := by
      have hrec := hF.2.2 N (by omega) t
      rw [hprev,ax32_mix_jets V c N 3 hV,ax32_mix_jets V c N 1 hV] at hrec
      have he := ax32_mix_lenard V c N t hV
      have hder := at_jet_derivative (F (N+1)) 0 t (at_smooth_all_jets _ (hF.2.1 _ le_rfl) 0 t)
      apply (hder.sub (ax32_mix_derivative V c 0 (N+1) t hV)).congr_deriv
      change agActual (F (N+1)) 1 t-ax32Mix V c 1 (N+1) t=0
      rw [hrec,he]
      ring
    let a := F (N+1) 0-ax32Mix V c 0 (N+1) 0
    have ha (t : ℝ) : F (N+1) t-ax32Mix V c 0 (N+1) t=a :=
      is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
    let d := Function.update c (N+1) (c (N+1)+a)
    refine ⟨d,?_,?_⟩
    · dsimp [d]
      rw [Function.update_of_ne (by omega : 0≠N+1),hc]
    · intro k hk
      by_cases he : k=N+1
      · subst k
        funext t
        dsimp only [d]
        rw [ax32_mix_update]
        linear_combination ha t
      · have hk' : k≤N := by omega
        rw [hrep k hk']
        funext t
        apply ax32_mix_congr
        intro i hi
        dsimp [d]
        rw [Function.update_of_ne (by omega : i≠N+1)]

theorem ax32_mix_stationary (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (hn : 0<n)
    (hc : c 0=1) (t : ℝ) : ax32Mix V c 1 n t=ajValue V (ajStationary n (fun i => c (n-i))) t := by
  rw [ax30_stationary_sum]
  unfold ax32Mix
  rw [Finset.sum_range_succ, Nat.sub_self,hc,one_mul]
  have hnEq : n = (n-1)+1 := by omega
  have hs : (∑ i ∈ Finset.range n, c (n-i)*aoF V 1 i t) =
      (∑ i ∈ Finset.range (n-1), c (n-(i+1))*aoF V 1 (i+1) t) := by
    conv_lhs => rw [show Finset.range n = Finset.range ((n-1)+1) by rw [← hnEq], Finset.sum_range_succ']
    rw [(ao_f_initial V t).2.1,mul_zero,add_zero]
  rw [hs]
  ring

theorem ax32_chain_terminal_stationary (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (n : ℕ)
    (hn : 0<n) (hV : atSmooth V) (hF : ax32Chain V F n)
    (hz : ∀ t, agActual (F n) 1 t=0) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary n c) t=0 := by
  obtain ⟨c,hc,hr⟩ := ax32_chain_normalization V F n hV hF
  refine ⟨fun i => c (n-i),fun t => ?_⟩
  rw [← ax32_mix_stationary V c n hn hc t,← ax32_mix_jets V c n 1 hV,← hr n le_rfl]
  exact hz t

end EBPAlgebraA4

/-! A4: algebraic double-cover obstruction transferred from EBP. -/
section EBPCoverA4
open Filter Topology
open scoped BigOperators
set_option maxHeartbeats 4000000

theorem r_complex_centered (g L C K u z : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) :
    (2*g*(z^2+K)-u)^2=(1-4*g*L)*u^2-4*g*C := by
  linear_combination 4*g*hf

theorem r_collision_nonzero_discriminant (g L C u : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C) :
    u ≠ 0 ∧ 1-4*g*L ≠ 0 := by
  have hn : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  constructor
  · intro hu
    apply hn
    rw [hu] at h
    simpa using h.symm
  · intro hd
    apply hn
    rw [hd] at h
    simpa using h.symm

theorem r_complex_tensor_centered (g L C K u z du dz V : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) (hn : z ≠ 0)
    (hd : du=2*u*z) (hz : dz=V-z^2-K)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) :
    (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C := by
  rw [hd,hz] at ht
  have h : (2*z)*((2*g*(z^2+K)-u)*V-2*g*(z^2+K)^2+2*L*u^2)=0 := by
    linear_combination ht
  have hv := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  linear_combination g*hv+2*g*hf

theorem s_collision_opposite_nonstationary (g K u : ℂ) (hu : u ≠ 0) :
    u ≠ 2*g*K ∨ -u ≠ 2*g*K := by
  by_cases h : u=2*g*K
  · right
    intro hneg
    apply hu
    linear_combination (h-hneg)/2
  · exact Or.inl h

theorem u_ordinary_complex_collision_exists (g L C K : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : 1-4*g*L ≠ 0) :
    ∃ u z : ℂ, u ≠ 0 ∧ z ≠ 0 ∧
      g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0 ∧ 2*g*(z^2+K)-u=0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (4*g*C/(1-4*g*L)) (n := 2) (by norm_num)
  have hrc : (1-4*g*L)*r^2=4*g*C := by
    rw [hr,← mul_div_assoc,mul_div_cancel_left₀ _ hd]
  have hr0 := (r_collision_nonzero_discriminant g L C r hg hC hrc).1
  have hx : ∃ u : ℂ, (1-4*g*L)*u^2=4*g*C ∧ u ≠ 0 ∧ u ≠ 2*g*K := by
    rcases s_collision_opposite_nonstationary g K r hr0 with h | h
    · exact ⟨r,hrc,hr0,h⟩
    · refine ⟨-r,?_,neg_ne_zero.mpr hr0,h⟩
      simpa using hrc
  obtain ⟨u,hu,hu0,huK⟩ := hx
  have hg2 : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u/(2*g)-K) (n := 2) (by norm_num)
  have hW : 2*g*(z^2+K)-u=0 := by
    rw [hz,sub_add_cancel,← mul_div_assoc,mul_div_cancel_left₀ u hg2,sub_self]
  have hz0 : z ≠ 0 := by
    intro h
    apply huK
    rw [h] at hW
    linear_combination -hW
  refine ⟨u,z,hu0,hz0,?_,hW⟩
  have h : 4*g*(g*(z^2+K)^2-u*(z^2+K)+L*u^2+C)=0 := by
    linear_combination (2*g*(z^2+K)-u)*hW-hu
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg)

theorem v_conic_parameter_product (b g C u W : ℂ)
    (h : W^2=b^2*u^2-4*g*C) : (W+b*u)*(b*u-W)=4*g*C := by
  linear_combination -h

theorem v_conic_parameter_nonzero (b g C u W : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (h : W^2=b^2*u^2-4*g*C) : W+b*u ≠ 0 := by
  intro hz
  have he := v_conic_parameter_product b g C u W h
  rw [hz,zero_mul] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hg) hC) he.symm

theorem v_conic_parameter_inverse (b g C u W t : ℂ)
    (hb : b ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) :
    u=(t+4*g*C/t)/(2*b) ∧ W=(t-4*g*C/t)/2 := by
  have hp : t*(b*u-W)=4*g*C := by
    rw [he]
    exact v_conic_parameter_product b g C u W h
  have hq : 4*g*C/t=b*u-W := by
    apply (div_eq_iff ht).2
    linear_combination -hp
  rw [hq,he]
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hb)).2
    ring
  · apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    ring

theorem v_double_cover_equation (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    z^2=(b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K := by
  obtain ⟨hu,hw⟩ := v_conic_parameter_inverse b g C u W t hb ht he h
  have h1 : 2*g*(z^2+K)=W+u := by linear_combination -hz
  rw [hu,hw] at h1
  have heq : 2*g*((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K+K)=
      (t-4*g*C/t)/2+(t+4*g*C/t)/(2*b) := by
    field_simp
    ring
  have hp : 2*g*(z^2-((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K))=0 := by
    linear_combination h1-heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hg))

theorem v_cover_pole_coefficient_nonzero (b g C : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) :
    (b+1)/(4*g*b) ≠ 0 ∨ (1-b)*C/b ≠ 0 := by
  by_cases h : b+1=0
  · right
    apply div_ne_zero _ hb
    apply mul_ne_zero _ hC
    intro he
    have hf : (2:ℂ)=0 := by linear_combination h+he
    norm_num at hf
  · exact Or.inl (div_ne_zero h (mul_ne_zero (mul_ne_zero (by norm_num) hg) hb))

noncomputable def aaCoverNumerator (A B K : ℂ) : Polynomial ℂ :=
  Polynomial.monomial 2 A + Polynomial.monomial 1 (-K) + Polynomial.C B

theorem aa_cover_numerator_eval (A B K t : ℂ) :
    (aaCoverNumerator A B K).eval t = A*t^2-K*t+B := by
  simp only [aaCoverNumerator, Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_C, pow_one]
  ring

theorem aa_cover_numerator_degree (A B K : ℂ) (hA : A ≠ 0) :
    (aaCoverNumerator A B K).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold aaCoverNumerator
    have h2 : (Polynomial.monomial 2 A).natDegree ≤ 2 := by
      exact Polynomial.natDegree_monomial_le _
    have h1 : (Polynomial.monomial 1 (-K)).natDegree ≤ 1 := by
      exact Polynomial.natDegree_monomial_le _
    have h0 : (Polynomial.C B).natDegree ≤ 0 := by simp
    have h21 := Polynomial.natDegree_add_le_of_le h2 h1
    have h210 := Polynomial.natDegree_add_le_of_le h21 h0
    simpa using h210
  · simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hA

theorem aa_cover_numerator_trailing (A B K : ℂ) (hB : B ≠ 0) :
    (aaCoverNumerator A B K).natTrailingDegree = 0 := by
  apply Polynomial.natTrailingDegree_eq_zero.mpr
  right
  simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hB

theorem aa_cover_numerator_nonzero (A B K : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    aaCoverNumerator A B K ≠ 0 := by
  intro hz
  rcases h with hA | hB
  · have hd := aa_cover_numerator_degree A B K hA
    rw [hz, Polynomial.natDegree_zero] at hd
    omega
  · have hc := congrArg (fun P : Polynomial ℂ => P.coeff 0) hz
    exact hB (by simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hc)

theorem aa_cover_norm_trivial (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (he : Polynomial.X * P^2 = aaCoverNumerator A B K * Q^2) : P=0 ∧ Q=0 := by
  have hN := aa_cover_numerator_nonzero A B K h
  by_cases hQ : Q=0
  · refine ⟨?_,hQ⟩
    by_contra hP
    have hn := mul_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0) (pow_ne_zero 2 hP)
    apply hn
    simpa [hQ] using he
  · have hP : P ≠ 0 := by
      intro hp
      apply mul_ne_zero hN (pow_ne_zero 2 hQ)
      simpa [hp] using he.symm
    exfalso
    rcases h with hA | hB
    · have hd := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natDegree_mul hN (pow_ne_zero 2 hQ), Polynomial.natDegree_X,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        aa_cover_numerator_degree A B K hA] at hd
      omega
    · have hd := congrArg Polynomial.natTrailingDegree he
      rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natTrailingDegree_mul hN (pow_ne_zero 2 hQ),
        Polynomial.natTrailingDegree_X, aa_cover_numerator_trailing A B K hB] at hd
      rw [pow_two, pow_two, Polynomial.natTrailingDegree_mul hP hP,
        Polynomial.natTrailingDegree_mul hQ hQ] at hd
      omega

theorem aa_global_cover_identity (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite) : P=0 ∧ Q=0 := by
  let R := Polynomial.X*P^2-aaCoverNumerator A B K*Q^2
  have hr : {t : ℂ | R.IsRoot t}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨z,hz,he⟩ := ht
    change R.eval t=0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hp : P.eval t = -(z*Q.eval t) := by linear_combination he
    rw [hp, ← hz]
    ring
  have hR := Polynomial.eq_zero_of_infinite_isRoot R hr
  exact aa_cover_norm_trivial A B K P Q h (sub_eq_zero.mp hR)

theorem aa_base_time_jet (b u W t z du dW dt : ℂ)
    (ht : t=W+b*u) (hdu : du=2*u*z)
    (hW : W*dW=b^2*u*du) (hdt : dt=dW+b*du) :
    W*dt=2*b*u*z*t := by
  rw [hdt,ht]
  linear_combination hW + (W+b*u)*b*hdu

abbrev agPair := Polynomial ℂ × Polynomial ℂ

noncomputable def agEval (F : agPair) (t w : ℂ) : ℂ := F.1.eval t+w*F.2.eval t

noncomputable def agScale (H : Polynomial ℂ) (F : agPair) : agPair := (H*F.1,H*F.2)

noncomputable def agMul (M : Polynomial ℂ) (F G : agPair) : agPair :=
  (F.1*G.1+M*F.2*G.2,F.1*G.2+F.2*G.1)

noncomputable def agDelta (M S R : Polynomial ℂ) (F : agPair) : agPair :=
  (S*M*F.2.derivative+R*F.2,S*F.1.derivative)

noncomputable def agNext (M H S R : Polynomial ℂ) (n : ℕ) (F : agPair) : agPair :=
  agScale H (agDelta M S R F) -
    agScale (Polynomial.C (2*(n:ℂ)+1)) (agMul M (0,H.derivative*S) F)

noncomputable def agNum (M H S R : Polynomial ℂ) (F : agPair) : ℕ → agPair
  | 0 => F
  | n+1 => agNext M H S R n (agNum M H S R F n)

noncomputable def agMon (M H S R : Polynomial ℂ) (F : agPair) : List ℕ → agPair
  | [] => (1,0)
  | j::js => agMul M (agNum M H S R F j) (agMon M H S R F js)

def agWeight (js : List ℕ) : ℕ := js.length+2*js.sum

theorem ag_eval_add (F G : agPair) (t w : ℂ) :
    agEval (F+G) t w=agEval F t w+agEval G t w := by
  change (F.1+G.1).eval t+w*(F.2+G.2).eval t=_
  simp only [Polynomial.eval_add,agEval]
  ring

theorem ag_eval_sub (F G : agPair) (t w : ℂ) :
    agEval (F-G) t w=agEval F t w-agEval G t w := by
  change (F.1-G.1).eval t+w*(F.2-G.2).eval t=_
  simp only [Polynomial.eval_sub,agEval]
  ring

theorem ag_eval_scale (H : Polynomial ℂ) (F : agPair) (t w : ℂ) :
    agEval (agScale H F) t w=H.eval t*agEval F t w := by
  simp only [agEval,agScale,Polynomial.eval_mul]
  ring

theorem ag_eval_mul (M : Polynomial ℂ) (F G : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) :
    agEval (agMul M F G) t w=agEval F t w*agEval G t w := by
  simp only [agEval,agMul,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination -(F.2.eval t)*(G.2.eval t)*hw

theorem ag_eval_sum {ι : Type*} (s : Finset ι) (F : ι → agPair) (t w : ℂ) :
    agEval (∑ i ∈ s, F i) t w=∑ i ∈ s, agEval (F i) t w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agEval]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ag_eval_add,ih]

theorem ag_global_pair_identity (A B K : ℂ) (F : agPair)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval F t w=0}.Infinite) : F=(0,0) := by
  have he : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      F.1.eval t+z*(Polynomial.X*F.2).eval t=0}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨w,ht0,hw,hf⟩ := ht
    refine ⟨w/t,?_,?_⟩
    · have hdiv : w^2/t=(aaCoverNumerator A B K).eval t := by
        apply (div_eq_iff ht0).2
        linear_combination hw
      calc
        t*(w/t)^2=w^2/t := by
          field_simp [ht0]
        _ = _ := hdiv
    · rw [Polynomial.eval_mul,Polynomial.eval_X]
      have hwt : w/t*t=w := div_mul_cancel₀ _ ht0
      calc
        F.1.eval t+w/t*(t*F.2.eval t) = F.1.eval t+(w/t*t)*F.2.eval t := by ring
        _ = 0 := by rw [hwt]; exact hf
  obtain ⟨hp,hq⟩ := aa_global_cover_identity A B K F.1 (Polynomial.X*F.2) h he
  exact Prod.ext hp ((mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero)

theorem ag_collision_jet_nonzero (M H S R : Polynomial ℂ) (F : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0) (n : ℕ) :
    agEval (agNum M H S R F n) t w ≠ 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [agNum,agNext,ag_eval_sub,ag_eval_scale,ag_eval_mul M _ _ t w hw,hh,
      zero_mul,zero_sub,Polynomial.eval_C]
    have he : agEval (0,H.derivative*S) t w = H.derivative.eval t*S.eval t*w := by
      simp [agEval,Polynomial.eval_mul]
      ring
    rw [he]
    have hn : (2*(n:ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hn (mul_ne_zero hd ih))

theorem ag_weight_gap (N : ℕ) (js : List ℕ)
    (hw : (js.length=0 ∧ js.sum=0) ∨ (js.length=1 ∧ js.sum<N) ∨
      (2≤js.length ∧ 2*js.length+js.sum≤2+N)) : agWeight js<2*N+1 := by
  unfold agWeight
  omega

noncomputable def agCleared {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) : agPair :=
  agNum M H S R F N + ∑ i ∈ s,
    agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))

theorem ag_cleared_collision_nonzero {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    agEval (agCleared M H S R F N s js c) t w ≠ 0 := by
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hs : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hp : 2*N+1-agWeight (js i) ≠ 0 := by
      have h := ag_weight_gap N (js i) (hweight i hi)
      omega
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hh,zero_pow hp,
      mul_zero,zero_mul]
  rw [hs,add_zero]
  exact ag_collision_jet_nonzero M H S R F t w hw hh hd hf N

theorem ag_global_weighted_obstruction {ι : Type*} (A B K : ℂ)
    (H S R : Polynomial ℂ) (F : agPair) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ) (t0 w0 : ℂ)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hw : w0^2=t0*(aaCoverNumerator A B K).eval t0) (hh : H.eval t0=0)
    (hd : H.derivative.eval t0*S.eval t0*w0 ≠ 0) (hf : agEval F t0 w0 ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared (Polynomial.X*aaCoverNumerator A B K) H S R F N s js c) t w=0}.Infinite := by
  intro hi
  let M := Polynomial.X*aaCoverNumerator A B K
  have hm : w0^2=M.eval t0 := by simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hw
  have hn := ag_cleared_collision_nonzero M H S R F N s js c t0 w0 hm hh hd hf hweight
  have he := ag_global_pair_identity A B K (agCleared M H S R F N s js c) hAB hi
  rw [he] at hn
  exact hn (by simp [agEval])

noncomputable def agH (D : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2-Polynomial.C D)

noncomputable def agS (D : ℂ) : Polynomial ℂ :=
  Polynomial.C 2*Polynomial.X*(Polynomial.X^2+Polynomial.C D)

noncomputable def agR (D A B K : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2+Polynomial.C D)*
    (Polynomial.C (3*A)*Polynomial.X^2-Polynomial.C (2*K)*Polynomial.X+Polynomial.C B)

noncomputable def agF (b g D : ℂ) : agPair :=
  (Polynomial.C (1/(2*b*g))*(Polynomial.X^2+Polynomial.C D)*(Polynomial.X^2-Polynomial.C D)+
    Polynomial.C (1/(2*g))*(Polynomial.X^4+Polynomial.C (D^2)),0)

theorem ag_physical_collision_data (b g D t w : ℂ)
    (hg : g ≠ 0) (hD : D ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (he : t^2=D) :
    (agH D).eval t=0 ∧ (agH D).derivative.eval t*(agS D).eval t*w ≠ 0 ∧
      agEval (agF b g D) t w ≠ 0 := by
  have hH : (agH D).eval t=0 := by simp [agH,he]
  have hHd : (agH D).derivative.eval t=2*D := by
    simp [agH,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_pow,he]
    linear_combination 2*he
  have hS : (agS D).eval t=4*t*D := by simp [agS,he]; ring
  have hF : agEval (agF b g D) t w=D^2/g := by
    have h4 : t^4=D^2 := by calc
      t^4=(t^2)^2 := by ring
      _=D^2 := by rw [he]
    simp [agEval,agF,he,h4]
    field_simp [hg]
    ring
  refine ⟨hH,?_,?_⟩
  · rw [hHd,hS]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hD)
      (mul_ne_zero (mul_ne_zero (by norm_num) ht) hD)) hw
  · rw [hF]
    exact div_ne_zero (pow_ne_zero 2 hD) hg

theorem ag_physical_cover (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    (t*z)^2=t*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval t := by
  have h := v_double_cover_equation b g C K u W t z hb hg ht he hc hz
  rw [aa_cover_numerator_eval]
  rw [mul_pow,h]
  field_simp [hb,hg,ht]
  ring

theorem ag_physical_global_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    let A := (b+1)/(4*g*b)
    let B := (1-b)*C/b
    let D := 4*g*C
    let M := Polynomial.X*aaCoverNumerator A B K
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared M (agH D) (agS D) (agR D A B K) (agF b g D) N s js c) t w=0}.Infinite := by
  dsimp
  have hd : 1-4*g*L ≠ 0 := by rw [← hb2]; exact pow_ne_zero 2 hb
  obtain ⟨u,z,hu,hz,hcon,hW⟩ := u_ordinary_complex_collision_exists g L C K hg hC hd
  have hc := r_complex_centered g L C K u z hcon
  rw [hW,← hb2] at hc
  have ht2 : (b*u)^2=4*g*C := by linear_combination -hc
  have ht : b*u ≠ 0 := mul_ne_zero hb hu
  have hw : (b*u)*z ≠ 0 := mul_ne_zero ht hz
  have hD : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hcover := ag_physical_cover b g C K u 0 (b*u) z hb hg ht (by ring)
    hc hW.symm
  obtain ⟨hH,hder,hF⟩ := ag_physical_collision_data b g (4*g*C) (b*u) ((b*u)*z) hg hD ht hw ht2
  exact ag_global_weighted_obstruction _ _ _ _ _ _ _ N s js c (b*u) ((b*u)*z)
    (v_cover_pole_coefficient_nonzero b g C hb hg hC) hcover hH hder hF hweight

noncomputable def agRational (H : Polynomial ℂ) (F : agPair) (m : ℕ) (t w : ℂ) : ℂ :=
  agEval F t w/(H.eval t)^m

theorem ag_pair_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agEval F (t x) (w x))
      (agEval (agDelta M S R F) (t r) (w r)/H.eval (t r)) r := by
  have hp : HasDerivAt (fun x => F.1.eval (t x)) (F.1.derivative.eval (t r)*dt) r :=
    (F.1.hasDerivAt (t r)).comp r ht
  have hq : HasDerivAt (fun x => F.2.eval (t x)) (F.2.derivative.eval (t r)*dt) r :=
    (F.2.hasDerivAt (t r)).comp r ht
  have hh := hp.add (hw.mul hq)
  have he : (fun x => F.1.eval (t x))+w*(fun x => F.2.eval (t x)) =
      (fun x => agEval F (t x) (w x)) := by funext x; rfl
  rw [he] at hh
  apply hh.congr_deriv
  simp [agEval,agDelta,Polynomial.eval_add,Polynomial.eval_mul]
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hdw' : dw=R.eval (t r)/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdw
  rw [hdt',hdw',← hcover]
  field_simp [hH]
  ring

theorem ag_quotient_step_algebra (h a b p : ℂ) (n : ℕ) (hh : h ≠ 0) :
    ((a/h)*h^(2*n+1)-p*((2*(n:ℂ)+1)*h^(2*n)*(b/h)))/(h^(2*n+1))^2 =
      (h*a-(2*(n:ℂ)+1)*b*p)/h^(2*(n+1)+1) := by
  rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add h (2*n+1) 2,pow_succ h (2*n)]
  field_simp [hh,pow_ne_zero (2*n) hh]

theorem ag_rational_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ) (n : ℕ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agRational H F (2*n+1) (t x) (w x))
      (agRational H (agNext M H S R n F) (2*(n+1)+1) (t r) (w r)) r := by
  have hp := ag_pair_path_derivative M H S R F t w r dt dw ht hw hcover hH hdt hdw
  have hh : HasDerivAt (fun x => H.eval (t x)) (H.derivative.eval (t r)*dt) r :=
    (H.hasDerivAt (t r)).comp r ht
  have hpow := hh.pow (2*n+1)
  have h := hp.div hpow (pow_ne_zero (2*n+1) hH)
  have he : (fun x => agEval F (t x) (w x))/(fun x => H.eval (t x))^(2*n+1) =
      (fun x => agRational H F (2*n+1) (t x) (w x)) := by funext x; rfl
  rw [he] at h
  apply h.congr_deriv
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hder : H.derivative.eval (t r)*dt=
      (H.derivative.eval (t r)*S.eval (t r)*w r)/H.eval (t r) := by
    rw [hdt']
    ring
  have ha : agEval (0,H.derivative*S) (t r) (w r)=H.derivative.eval (t r)*S.eval (t r)*w r := by
    simp [agEval,Polynomial.eval_mul]
    ring
  have hidx : 2*n+1-1=2*n := by omega
  have hcast : ((2*n+1:ℕ):ℂ)=2*(n:ℂ)+1 := by
    push_cast
    rfl
  simp only [Pi.pow_apply,agRational,agNext,ag_eval_sub,ag_eval_scale,
    ag_eval_mul M _ _ (t r) (w r) hcover,Polynomial.eval_C,ha,hder,hidx,hcast]
  simpa only [mul_assoc] using (ag_quotient_step_algebra (H.eval (t r))
    (agEval (agDelta M S R F) (t r) (w r))
    (H.derivative.eval (t r)*S.eval (t r)*w r)
    (agEval F (t r) (w r)) n hH)

theorem ag_actual_jets (M H S R : Polynomial ℂ) (F : agPair)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hcover : ∀ r ∈ U, (w r)^2=M.eval (t r))
    (hH : ∀ r ∈ U, H.eval (t r) ≠ 0)
    (ht : ∀ r ∈ U, HasDerivAt t (S.eval (t r)*w r/H.eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w (R.eval (t r)/H.eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational H F 1 (t r) (w r)) (n : ℕ) :
    ∀ r ∈ U, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) (t r) (w r) := by
  induction n with
  | zero => exact hV
  | succ n ih =>
    intro r hr
    have hdt : H.eval (t r)*(S.eval (t r)*w r/H.eval (t r))=S.eval (t r)*w r := by
      field_simp [hH r hr]
    have hdw : H.eval (t r)*(R.eval (t r)/H.eval (t r))=R.eval (t r) := by
      field_simp [hH r hr]
    have hd := ag_rational_path_derivative M H S R (agNum M H S R F n) t w r _ _ n
      (ht r hr) (hw r hr) (hcover r hr) (hH r hr) hdt hdw
    have he : agActual V n =ᶠ[𝓝 r]
        (fun x => agRational H (agNum M H S R F n) (2*n+1) (t x) (w x)) := by
      filter_upwards [hU.mem_nhds hr] with x hx
      exact ih x hx
    exact (hd.congr_of_eventuallyEq he).deriv

theorem ag_actual_monomial (M H S R : Polynomial ℂ) (F : agPair) (V : ℝ → ℂ)
    (r : ℝ) (t w : ℂ) (hw : w^2=M.eval t)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (js : List ℕ) :
    agActualMon V js r=agRational H (agMon M H S R F js) (agWeight js) t w := by
  induction js with
  | nil => simp [agActualMon,agRational,agMon,agEval,agWeight]
  | cons j js ih =>
    change agActual V j r*agActualMon V js r= _
    rw [hj,ih]
    have he : agWeight (j::js)=2*j+1+agWeight js := by simp [agWeight]; omega
    rw [he]
    simp only [agRational,agMon,ag_eval_mul M _ _ t w hw,pow_add]
    exact div_mul_div_comm _ _ _ _

theorem ag_clear_actual_equation {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (V : ℝ → ℂ) (r : ℝ) (t w : ℂ) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t ≠ 0)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (he : agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0) :
    agEval (agCleared M H S R F N s js c) t w=0 := by
  have h := congrArg (fun q : ℂ => (H.eval t)^(2*N+1)*q) he
  change (H.eval t)^(2*N+1)*(agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r)=_ at h
  rw [mul_add,Finset.mul_sum,mul_zero,hj] at h
  have hlead : (H.eval t)^(2*N+1)*agRational H (agNum M H S R F N) (2*N+1) t w =
      agEval (agNum M H S R F N) t w := by
    unfold agRational
    field_simp [pow_ne_zero (2*N+1) hh]
  rw [hlead] at h
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hsum : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=
      ∑ i ∈ s, (H.eval t)^(2*N+1)*(c i*agActualMon V (js i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      ag_actual_monomial M H S R F V r t w hw hj]
    unfold agRational
    have hle := (ag_weight_gap N (js i) (hweight i hi)).le
    have hpow : (H.eval t)^(2*N+1)=(H.eval t)^(2*N+1-agWeight (js i))*(H.eval t)^(agWeight (js i)) := by
      rw [← pow_add,Nat.sub_add_cancel hle]
    rw [hpow]
    field_simp [pow_ne_zero (agWeight (js i)) hh]
  rw [hsum]
  exact h

theorem ag_global_time_equation_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => t r)).Infinite)
    (hreg : ∀ r ∈ U, t r ≠ 0 ∧ (agH (4*g*C)).eval (t r) ≠ 0)
    (hcover : ∀ r ∈ U, (w r)^2=t r*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r))
    (ht : ∀ r ∈ U, HasDerivAt t ((agS (4*g*C)).eval (t r)*w r/(agH (4*g*C)).eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w ((agR (4*g*C) ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r)/(agH (4*g*C)).eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 (t r) (w r)) :
    ¬ ∀ r ∈ U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  intro he
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  have hm : ∀ r ∈ U, (w r)^2=M.eval (t r) := by
    intro r hr
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X,A,B] using hcover r hr
  have hH : ∀ r ∈ U, H.eval (t r) ≠ 0 := fun r hr => (hreg r hr).2
  have hj := ag_actual_jets M H S R F t w V U hU hm hH ht hw hV
  apply ag_physical_global_obstruction b g L C K hb hg hC hb2 N s js c hweight
  apply hi.mono
  intro x hx
  obtain ⟨r,rfl⟩ := hx
  exact ⟨w r,(hreg r r.property).1,hcover r r.property,
    ag_clear_actual_equation M H S R F V r (t r) (w r) N s js c
      (hm r r.property) (hH r r.property) (fun n => hj n r r.property) hweight (he r r.property)⟩

theorem ag_conic_path_derivative (g L C K : ℂ) (u z : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (du dz : ℂ) (hr : r ∈ U)
    (hu : HasDerivAt u du r) (hz : HasDerivAt z dz r)
    (hf : ∀ x ∈ U, g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C=0) :
    (2*L*u r-(z r)^2-K)*du+(2*g*((z r)^2+K)-u r)*(2*z r*dz)=0 := by
  let v := fun x => (z x)^2+K
  have hv : HasDerivAt v (2*z r*dz) r := by
    have hh := (hz.pow 2).add_const K
    simpa [v,Pi.pow_apply] using hh
  have hh := ((((hasDerivAt_const r g).mul (hv.pow 2)).sub (hu.mul hv)).add
    ((hasDerivAt_const r L).mul (hu.pow 2))).add (hasDerivAt_const r C)
  have he : ((fun _ : ℝ => g)*v^2-u*v+(fun _ : ℝ => L)*u^2+(fun _ : ℝ => C)) =
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    funext x
    rfl
  rw [he] at hh
  have he' : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 r]
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact (hf x hx).symm
  have hzero := (hh.congr_of_eventuallyEq he').unique (hasDerivAt_const r (0:ℂ))
  norm_num [v,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at hzero
  linear_combination hzero

theorem ag_physical_parameter_values (b g C u W t : ℂ)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) :
    (agH (4*g*C)).eval t=2*t^2*W ∧ (agS (4*g*C)).eval t=4*b*t^2*u := by
  have hp := v_conic_parameter_product b g C u W hc
  have hp' : t*(b*u-W)=4*g*C := by rwa [← he] at hp
  have hm : t^2-4*g*C=2*t*W := by linear_combination t*he+hp'
  have ha : t^2+4*g*C=2*b*t*u := by linear_combination t*he-hp'
  constructor
  · simp only [agH,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C]
    rw [hm]
    ring
  · simp only [agS,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C]
    rw [ha]
    ring

theorem ag_physical_potential_value (b g C u W t w V : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (hW : W ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C)
    (hV : W*(g*V-u)=b^2*u^2-2*g*C) :
    V=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 t w := by
  obtain ⟨hH,_⟩ := ag_physical_parameter_values b g C u W t he hc
  have hJ : t^2-4*g*C=2*t*W := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he+hp
  have hU : t^2+4*g*C=2*b*t*u := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he-hp
  have hF : agEval (agF b g (4*g*C)) t w=2*t^2*W*V := by
    simp only [agEval,agF,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,mul_zero,add_zero]
    rw [hU,hJ]
    have h4 : t^4+(4*g*C)^2=4*b^2*t^2*u^2-8*g*C*t^2 := by
      linear_combination (t^2+4*g*C+2*b*t*u)*hU
    rw [h4]
    have hcalc : (1/(2*b*g))*(2*b*t*u)*(2*t*W)+
        (1/(2*g))*(4*b^2*t^2*u^2-8*g*C*t^2) =
        (2*t^2/g)*(u*W+b^2*u^2-2*g*C) := by
      field_simp [hb,hg]
      ring
    rw [hcalc]
    have hN : u*W+b^2*u^2-2*g*C=g*W*V := by linear_combination -hV
    rw [hN]
    field_simp [hg]
  unfold agRational
  rw [pow_one,hF,hH]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) hW)).2
  ring

theorem ag_cover_path_derivative (M : Polynomial ℂ) (t w : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (dt dw : ℂ) (hr : r∈U)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hc : ∀ x∈U, (w x)^2=M.eval (t x)) : 2*w r*dw=M.derivative.eval (t r)*dt := by
  have h1 : HasDerivAt (fun x => (w x)^2) (2*w r*dw) r := by
    have hh := hw.pow 2
    have he : w^2=(fun x => (w x)^2) := by funext x; rfl
    rw [he] at hh
    simpa using hh
  have h2 : HasDerivAt (fun x => M.eval (t x)) (M.derivative.eval (t r)*dt) r :=
    (M.hasDerivAt (t r)).comp r ht
  have he : (fun x => (w x)^2) =ᶠ[𝓝 r] (fun x => M.eval (t x)) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact hc x hx
  exact h1.unique (h2.congr_of_eventuallyEq he)

theorem ag_velocity_polynomial_identity (D A B K t : ℂ) :
    2*(agR D A B K).eval t=(agS D).eval t*(Polynomial.X*aaCoverNumerator A B K).derivative.eval t := by
  simp [agR,agS,aaCoverNumerator,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_monomial]
  ring

theorem ag_ebot_global_spectral_rigidity {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r ≠ 0 ∧ z r ≠ 0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  let W : ℝ → ℂ := fun r => 2*g*((z r)^2+K)-u r
  let t : ℝ → ℂ := fun r => W r+b*u r
  let w : ℝ → ℂ := fun r => t r*z r
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  let dz := fun r => V r-(z r)^2-K
  let du := fun r => 2*u r*z r
  let dW := fun r => 4*g*z r*dz r-du r
  let dt := fun r => dW r+b*du r
  let dw := fun r => dt r*z r+t r*dz r
  have hcenter (r : ℝ) (hr : r∈U) : (W r)^2=b^2*(u r)^2-D := by
    simpa [W,D,hb2] using r_complex_centered g L C K (u r) (z r) (hcon r hr)
  have hdiff (r : ℝ) (hr : r∈U) :
      (2*L*u r-(z r)^2-K)*du r+W r*(2*z r*dz r)=0 :=
    ag_conic_path_derivative g L C K u z U hU r _ _ hr (hu r hr) (hz r hr) hcon
  have hWd (r : ℝ) (hr : r∈U) : W r*dW r=b^2*u r*du r := by
    have h := hdiff r hr
    dsimp [dW,W] at h ⊢
    rw [hb2]
    linear_combination 2*g*h
  have hW0 (r : ℝ) (hr : r∈U) : W r ≠ 0 := by
    intro h0
    have he := hWd r hr
    rw [h0,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (hreg r hr).1)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hreg r hr).1) (hreg r hr).2) he.symm
  have ht0 (r : ℝ) (hr : r∈U) : t r ≠ 0 :=
    v_conic_parameter_nonzero b g C (u r) (W r) hg hC (hcenter r hr)
  have hw0 (r : ℝ) (hr : r∈U) : w r ≠ 0 := mul_ne_zero (ht0 r hr) (hreg r hr).2
  have hvalues (r : ℝ) (hr : r∈U) : H.eval (t r)=2*(t r)^2*W r ∧
      S.eval (t r)=4*b*(t r)^2*u r :=
    ag_physical_parameter_values b g C (u r) (W r) (t r) rfl (hcenter r hr)
  have hH (r : ℝ) (hr : r∈U) : H.eval (t r) ≠ 0 := by
    rw [(hvalues r hr).1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht0 r hr))) (hW0 r hr)
  have hcover (r : ℝ) (hr : r∈U) : (w r)^2=t r*(aaCoverNumerator A B K).eval (t r) :=
    ag_physical_cover b g C K (u r) (W r) (t r) (z r) hb hg (ht0 r hr) rfl (hcenter r hr) rfl
  have hm (r : ℝ) (hr : r∈U) : (w r)^2=M.eval (t r) := by
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hcover r hr
  have htder (r : ℝ) (hr : r∈U) : HasDerivAt t (dt r) r := by
    have hWder : HasDerivAt W (dW r) r := by
      have hv : HasDerivAt (fun x => (z x)^2+K) (2*z r*dz r) r := by
        simpa [Pi.pow_apply,dz] using ((hz r hr).pow 2).add_const K
      have h := ((hasDerivAt_const r (2*g)).mul hv).sub (hu r hr)
      have he : (fun _ : ℝ => 2*g)*(fun x => (z x)^2+K)-u=W := by funext x; rfl
      rw [he] at h
      apply h.congr_deriv
      simp
      dsimp [dW,dz,du]
      ring
    have h := hWder.add ((hasDerivAt_const r b).mul (hu r hr))
    have he : W+(fun _ : ℝ => b)*u=t := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    simp [dt,du]
  have hwder (r : ℝ) (hr : r∈U) : HasDerivAt w (dw r) r := by
    have h := (htder r hr).mul (hz r hr)
    have he : t*z=w := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [dw,dz]
  have hdt (r : ℝ) (hr : r∈U) : H.eval (t r)*dt r=S.eval (t r)*w r := by
    have hp := aa_base_time_jet b (u r) (W r) (t r) (z r) (du r) (dW r) (dt r)
      rfl rfl (hWd r hr) rfl
    rw [(hvalues r hr).1,(hvalues r hr).2]
    dsimp only [w]
    linear_combination 2*(t r)^2*hp
  have hdw (r : ℝ) (hr : r∈U) : H.eval (t r)*dw r=R.eval (t r) := by
    have hd := ag_cover_path_derivative M t w U hU r _ _ hr (htder r hr) (hwder r hr) hm
    have hR : 2*R.eval (t r)=S.eval (t r)*M.derivative.eval (t r) :=
      ag_velocity_polynomial_identity D A B K (t r)
    have he : (2*w r)*(H.eval (t r)*dw r-R.eval (t r))=0 := by
      linear_combination H.eval (t r)*hd+M.derivative.eval (t r)*hdt r hr-w r*hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (hw0 r hr)))
  have hV (r : ℝ) (hr : r∈U) : V r=agRational H F 1 (t r) (w r) := by
    have h := r_complex_tensor_centered g L C K (u r) (z r) (du r) (dz r) (V r)
      (hcon r hr) (hreg r hr).2 rfl rfl (hdiff r hr)
    apply ag_physical_potential_value b g C (u r) (W r) (t r) (w r) (V r)
      hb hg (ht0 r hr) (hW0 r hr) rfl (hcenter r hr)
    simpa [W,hb2] using h
  have hti : (Set.range (fun r : U => t r)).Infinite := by
    intro hfin
    apply hi
    apply (hfin.image (fun q : ℂ => (q+D/q)/(2*b))).subset
    intro x hx
    obtain ⟨r,rfl⟩ := hx
    exact ⟨t r,⟨r,rfl⟩,((v_conic_parameter_inverse b g C (u r) (W r) (t r)
      hb (ht0 r r.property) rfl (hcenter r r.property)).1).symm⟩
  apply ag_global_time_equation_obstruction b g L C K hb hg hC hb2 t w V U hU N s js c hweight hti
  · intro r hr
    exact ⟨ht0 r hr,hH r hr⟩
  · exact hcover
  · intro r hr
    apply (htder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdt r hr
  · intro r hr
    apply (hwder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdw r hr
  · exact hV

theorem aj_global_stationary_exclusion (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, ajValue V (ajStationary n c) r=0 := by
  obtain ⟨p,hp,hw⟩ := aj_stationary_normal n hn c
  let js : Fin p.length → List ℕ := fun i => (p[i]).2
  let cs : Fin p.length → ℂ := fun i => -(1:ℂ)/2*(p[i]).1
  have hweight : ∀ i ∈ (Finset.univ : Finset (Fin p.length)),
      (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<2*n-1 ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+(2*n-1) := by
    intro i _
    exact Or.inr (hw (p[i]) (List.getElem_mem i.isLt))
  have hobs := ag_ebot_global_spectral_rigidity b g L C K hb hg hC hb2 u z V U hU
    (2*n-1) Finset.univ js cs hweight hi hreg hcon hu hz
  intro h
  apply hobs
  intro r hr
  have he := h r hr
  rw [hp,aj_value_cons,aj_value_fin] at he
  simp only [agActualMon,mul_one] at he
  have hsum : (∑ i : Fin p.length, cs i*agActualMon V (js i) r)=
      (-(1:ℂ)/2)*∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [cs,js]
    ring
  rw [hsum]
  linear_combination (-(1:ℂ)/2)*he

end EBPCoverA4

/-! A4. Direct spectral-to-normalized hierarchy bridge.
The imported SAP stationary polynomial is reversed in degree and rescaled
by (-4)^k. The extra terminal coefficient is zero. This uses the actual
SAP spectral implication, not an assumed stationary KdV representation. -/
section DirectStationaryA4
open Filter Topology Set Polynomial
open scoped BigOperators

theorem qar_a4_cast_scaled_derivative (f : ℝ → ℝ) (d t : ℝ) (c : ℂ)
    (h : HasDerivAt f d t) :
    HasDerivAt (fun x => c*(f x:ℂ)) (c*(d:ℂ)) t :=
  h.ofReal_comp.const_mul c

theorem qar_a4_cast_scaled_smooth (f : ℝ → ℝ) (c : ℂ) (h : SAP.HillSmooth f) :
    atSmooth (fun t => c*(f t:ℂ)) := by
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)

theorem qar_a4_scaled_three_jets (f g j k : ℝ → ℝ) (c : ℂ)
    (h1 : ∀ t, HasDerivAt f (g t) t)
    (h2 : ∀ t, HasDerivAt g (j t) t)
    (h3 : ∀ t, HasDerivAt j (k t) t) :
    agActual (fun t => c*(f t:ℂ)) 1 = (fun t => c*(g t:ℂ)) ∧
    agActual (fun t => c*(f t:ℂ)) 2 = (fun t => c*(j t:ℂ)) ∧
    agActual (fun t => c*(f t:ℂ)) 3 = (fun t => c*(k t:ℂ)) := by
  have e1 : deriv (fun t => c*(f t:ℂ)) = (fun t => c*(g t:ℂ)) :=
    funext (fun t => (qar_a4_cast_scaled_derivative f (g t) t c (h1 t)).deriv)
  have e2 : deriv (fun t => c*(g t:ℂ)) = (fun t => c*(j t:ℂ)) :=
    funext (fun t => (qar_a4_cast_scaled_derivative g (j t) t c (h2 t)).deriv)
  have e3 : deriv (fun t => c*(j t:ℂ)) = (fun t => c*(k t:ℂ)) :=
    funext (fun t => (qar_a4_cast_scaled_derivative j (k t) t c (h3 t)).deriv)
  simp only [agActual]
  rw [e1,e2,e3]; exact ⟨rfl,rfl,rfl⟩

noncomputable def qarA4Chain (m : ℕ) (P : ℝ → Polynomial ℝ) (k : ℕ) : ℝ → ℂ :=
  if k ≤ m then fun t => (-4:ℂ)^k*((P t).coeff (m-k):ℂ) else fun _ => 0

theorem qar_a4_chain_inside (m : ℕ) (P : ℝ → Polynomial ℝ) (k : ℕ) (hk : k ≤ m) :
    qarA4Chain m P k = fun t => (-4:ℂ)^k*((P t).coeff (m-k):ℂ) := by
  simp [qarA4Chain,hk]

theorem qar_a4_chain_outside (m : ℕ) (P : ℝ → Polynomial ℝ) (k : ℕ) (hk : m < k) :
    qarA4Chain m P k = fun _ => 0 := by
  simp [qarA4Chain,not_le.mpr hk]

theorem qar_a4_chain_initial (m : ℕ) (P : ℝ → Polynomial ℝ)
    (hm : ∀ t, (P t).Monic ∧ (P t).natDegree=m) (t : ℝ) :
    qarA4Chain m P 0 t=1 := by
  rw [qar_a4_chain_inside m P 0 (Nat.zero_le _)]
  simp [SAP.hill_monic_top_coeff (P t) (hm t).1 (hm t).2]

theorem qar_a4_chain_smooth (m : ℕ) (P : ℝ → Polynomial ℝ)
    (hp : ∀ j, SAP.HillSmooth (fun t => (P t).coeff j)) (k : ℕ) :
    atSmooth (qarA4Chain m P k) := by
  by_cases hk : k ≤ m
  · rw [qar_a4_chain_inside m P k hk]
    exact qar_a4_cast_scaled_smooth _ _ (hp (m-k))
  · rw [qar_a4_chain_outside m P k (lt_of_not_ge hk)]
    exact contDiff_const

theorem qar_a4_chain_terminal (m : ℕ) (P : ℝ → Polynomial ℝ) (t : ℝ) :
    agActual (qarA4Chain m P (m+1)) 1 t=0 := by
  rw [qar_a4_chain_outside m P (m+1) (by omega)]
  exact (hasDerivAt_const t (0:ℂ)).deriv

theorem qar_a4_spectral_chain (q dq : ℝ → ℝ) (m : ℕ)
    (P G J K : ℝ → Polynomial ℝ)
    (hm : ∀ t, (P t).Monic ∧ (P t).natDegree=m)
    (hp : ∀ j, SAP.HillSmooth (fun t => (P t).coeff j))
    (hq : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ j t, HasDerivAt (fun x => (P x).coeff j) ((G t).coeff j) t)
    (h2 : ∀ j t, HasDerivAt (fun x => (G x).coeff j) ((J t).coeff j) t)
    (h3 : ∀ j t, HasDerivAt (fun x => (J x).coeff j) ((K t).coeff j) t)
    (hs : ∀ t, K t+Polynomial.C 4*(Polynomial.X+Polynomial.C (q t))*G t+
      Polynomial.C (2*dq t)*P t=0) :
    ax32Chain (fun t => -(q t:ℂ)) (qarA4Chain m P) (m+1) := by
  refine ⟨qar_a4_chain_initial m P hm,fun k _ => qar_a4_chain_smooth m P hp k,?_⟩
  intro k hk t
  have hkm : k ≤ m := by omega
  have hV : agActual (fun t => -(q t:ℂ)) 1 t = -(dq t:ℂ) := (hq t).ofReal_comp.neg.deriv
  have hj := qar_a4_scaled_three_jets (fun x => (P x).coeff (m-k))
    (fun x => (G x).coeff (m-k)) (fun x => (J x).coeff (m-k))
    (fun x => (K x).coeff (m-k)) ((-4:ℂ)^k) (h1 _) (h2 _) (h3 _)
  rw [qar_a4_chain_inside m P k hkm,hj.1,hj.2.2,hV]
  change agActual (qarA4Chain m P (k+1)) 1 t =
    (-4:ℂ)^k*((K t).coeff (m-k):ℂ)-4*(-(q t:ℂ))*((-4:ℂ)^k*((G t).coeff (m-k):ℂ))-
      2*(-(dq t:ℂ))*((-4:ℂ)^k*((P t).coeff (m-k):ℂ))
  by_cases he : k=m
  · subst k
    rw [qar_a4_chain_terminal]
    simp only [Nat.sub_self]
    have hr := SAP.hill_lax_stationary_coefficient_zero (q t) (dq t) (P t) (G t) (K t) (hs t)
    have hc : ((K t).coeff 0:ℂ)/2+2*(q t:ℂ)*((G t).coeff 0:ℂ)+
        (dq t:ℂ)*((P t).coeff 0:ℂ)=0 := by exact_mod_cast hr
    linear_combination -2*((-4:ℂ)^m)*hc
  · have hn : k+1 ≤ m := by omega
    rw [qar_a4_chain_inside m P (k+1) hn]
    have hd := qar_a4_cast_scaled_derivative (fun x => (P x).coeff (m-(k+1)))
      ((G t).coeff (m-(k+1))) t ((-4:ℂ)^(k+1)) (h1 _ t)
    change deriv (fun x => (-4:ℂ)^(k+1)*((P x).coeff (m-(k+1)):ℂ)) t = _
    rw [hd.deriv]
    have hj' : m-k=(m-(k+1))+1 := by omega
    rw [hj',pow_succ]
    have hr := SAP.hill_lax_stationary_coefficient_succ (q t) (dq t) (P t) (G t) (K t) (hs t) (m-(k+1))
    have hc : ((K t).coeff (m-(k+1)+1):ℂ)/2+2*(q t:ℂ)*((G t).coeff (m-(k+1)+1):ℂ)+
      (dq t:ℂ)*((P t).coeff (m-(k+1)+1):ℂ)= -(2*((G t).coeff (m-(k+1)):ℂ)) := by exact_mod_cast hr
    linear_combination -2*((-4:ℂ)^k)*hc

/-- Direct all-order normalized stationary equation from actual SAP admissibility. -/
theorem qar_a4_sap_normalized_stationary (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L) (ha : SAP.HillSAPCanonicalPure hL hq hp) :
    ∃ n : ℕ, 0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue (fun s => -(q s:ℂ)) (ajStationary n c) t=0 := by
  have hb := (SAP.hill_sap_canonical_iff hL hq hp).mp ha
  obtain ⟨A,m,P,G,J,K,dq,_,_,hm,hqd,hd,h1,h2,h3,_,htr,hs⟩ :=
    SAP.hill_gapless_automatic_stationary hL hq hp hb
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  have hG : ∀ t, (G t).natDegree ≤ m := fun t => (hd t).1
  have hJ : ∀ t, (J t).natDegree ≤ m := fun t => (hd t).2.1
  have hK : ∀ t, (K t).natDegree ≤ m := fun t => (hd t).2.2
  have hsm := SAP.hill_stationary_smooth_all P G J K (SAP.hillEndpointPolynomial A) hP hG hqd h1 h2 h3 htr hs
  have hcoeff : ∀ j, SAP.HillSmooth (fun t => (P t).coeff j) :=
    SAP.hill_smooth_polynomial_coeff P hP hsm.2.2.1
  have hV : atSmooth (fun t => -(q t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hsm.1).neg
  have hchain := qar_a4_spectral_chain q dq m P G J K hm hcoeff hqd
    (SAP.hill_polynomial_coeff_time_derivative P G hP hG h1)
    (SAP.hill_polynomial_coeff_time_derivative G J hG hJ h2)
    (SAP.hill_polynomial_coeff_time_derivative J K hJ hK h3) hs
  obtain ⟨c,hc⟩ := ax32_chain_terminal_stationary _ _ (m+1) (by omega) hV hchain
    (qar_a4_chain_terminal m P)
  exact ⟨m+1,by omega,c,hc⟩

/-- Actual SAP admissibility yields a stationary equation with the explicit
highest derivative and the proven lower-order differential weights. -/
theorem qar_a4_sap_stationary_normal_form (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L) (ha : SAP.HillSAPCanonicalPure hL hq hp) :
    ∃ n : ℕ, 0<n ∧ ∃ p : ajPoly,
      (∀ x∈p, (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
        (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1))) ∧
      ∀ t, -2*agActual (fun s => -(q s:ℂ)) (2*n-1) t+
        ajValue (fun s => -(q s:ℂ)) p t=0 := by
  obtain ⟨n,hn,c,hc⟩ := qar_a4_sap_normalized_stationary L hL q hq hp ha
  obtain ⟨p,he,hw⟩ := aj_stationary_normal n hn c
  refine ⟨n,hn,p,hw,?_⟩
  intro t
  have hh := hc t
  rw [he,aj_value_cons] at hh
  simpa [agActualMon] using hh

/-- A spectral obstruction can now be supplied as an actual all-order
stationary differential obstruction, without a theta representation. -/
theorem qar_a4_sap_of_stationary_obstruction (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hno : ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
      ¬ ∀ t, ajValue (fun s => -(q s:ℂ)) (ajStationary n c) t=0) :
    ¬ SAP.HillSAPCanonicalPure hL hq hp := by
  intro ha
  obtain ⟨n,hn,c,hc⟩ := qar_a4_sap_normalized_stationary L hL q hq hp ha
  exact hno n hn c hc

end DirectStationaryA4

/-! A4. Actual SAP-to-EBP spectral obstruction via algebraic cover.
This bypasses global theta reconstruction entirely for the nondegenerate
reduced EBP sector. The physical constraint remains an explicit input. -/
section EBPDirectA4
open Set

theorem qar_a4_sap_ebp_no_admissibility (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (b g ell C K : ℂ) (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*ell)
    (u z : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*(z r^2+K)^2-u r*(z r^2+K)+ell*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (-(q r:ℂ)-(z r)^2-K) r) :
    ¬ SAP.HillSAPCanonicalPure hL hq hp := by
  apply qar_a4_sap_of_stationary_obstruction L hL q hq hp
  intro n hn c hc
  exact aj_global_stationary_exclusion b g ell C K hb hg hC hb2 u z
    (fun t => -(q t:ℂ)) U hU n hn c hi hreg hcon hu hz (fun r _ => hc r)

theorem qar_a4_sap_ebp_no_spectral_halfline (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (b g ell C K : ℂ) (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*ell)
    (u z : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*(z r^2+K)^2-u r*(z r^2+K)+ell*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (-(q r:ℂ)-(z r)^2-K) r) :
    ¬ Set.Ici (0:ℝ) ⊆ SAP.hillRealSpectrum hq := by
  intro hs
  exact qar_a4_sap_ebp_no_admissibility L hL q hq hp b g ell C K hb hg hC hb2
    u z U hU hi hreg hcon hu hz ((SAP.hill_sap_canonical_iff hL hq hp).mpr hs)

theorem qar_a4_sap_ebp_covariance_obstruction (L : ℝ) (hL : 0<L) (q : ℝ → ℝ)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (b g ell C K : ℂ) (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*ell)
    (u z : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*(z r^2+K)^2-u r*(z r^2+K)+ell*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (-(q r:ℂ)-(z r)^2-K) r) :
    ∃ E : ℝ, 0<E ∧
      let F := SAP.hillEnergyFrame q L hL hq hp E
      ¬ ∃ U V W : ℝ, SAP.QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W := by
  classical
  have hno := qar_a4_sap_ebp_no_spectral_halfline L hL q hq hp b g ell C K hb hg hC hb2
    u z U hU hi hreg hcon hu hz
  by_contra h
  apply hno
  apply (SAP.hill_sap_positive_covariance_iff hL hq hp).mp
  intro E hE
  by_contra hc
  exact h ⟨E,hE,hc⟩

end EBPDirectA4



/-! A4. Theta-free affine rigidity via polynomial rank certificates.
The parameter is an algebraic variable, not an analytic continuation of time.
All normalized flows have degree at most their hierarchy level. -/
section AffineRankA4
open Filter Topology Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA4AffineJet (f g : ℝ → ℂ) (j : ℕ) (t : ℝ) : Polynomial ℂ :=
  Polynomial.C (agActual f j t)+Polynomial.C (agActual g j t)*Polynomial.X

noncomputable def qarA4ParamMon (f g : ℝ → ℂ) (t : ℝ) : List ℕ → Polynomial ℂ
  | [] => 1
  | j::js => qarA4AffineJet f g j t*qarA4ParamMon f g t js

noncomputable def qarA4ParamValue (f g : ℝ → ℂ) (p : ajPoly) (t : ℝ) : Polynomial ℂ :=
  (p.map (fun x => Polynomial.C x.1*qarA4ParamMon f g t x.2)).sum

noncomputable def qarA4ParamFlow (f g : ℝ → ℂ) (j n : ℕ) (t : ℝ) : Polynomial ℂ :=
  qarA4ParamValue f g (aoIter j (ajGD n)) t

theorem qar_a4_affine_jets (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g) (x : ℂ) (j : ℕ) :
    agActual (fun t => f t+x*g t) j = fun t => agActual f j t+x*agActual g j t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change deriv (agActual (fun t => f t+x*g t) j) = _
    rw [ih]
    funext t
    exact (((at_smooth_all_jets f hf j t).hasDerivAt).add
      ((at_smooth_all_jets g hg j t).hasDerivAt.const_mul x)).deriv

theorem qar_a4_param_mon_eval (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (t : ℝ) (x : ℂ) (js : List ℕ) :
    (qarA4ParamMon f g t js).eval x=agActualMon (fun r => f r+x*g r) js t := by
  induction js with
  | nil => simp [qarA4ParamMon,agActualMon]
  | cons j js ih =>
    simp only [qarA4ParamMon,qarA4AffineJet,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,agActualMon,ih]
    rw [qar_a4_affine_jets f g hf hg x j]
    ring

theorem qar_a4_param_value_eval (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (p : ajPoly) (t : ℝ) (x : ℂ) :
    (qarA4ParamValue f g p t).eval x=ajValue (fun r => f r+x*g r) p t := by
  induction p with
  | nil => simp [qarA4ParamValue,ajValue]
  | cons a p ih =>
    change (Polynomial.C a.1*qarA4ParamMon f g t a.2+qarA4ParamValue f g p t).eval x = _
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,qar_a4_param_mon_eval f g hf hg,
      ih,aj_value_cons]

theorem qar_a4_param_flow_eval (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (j n : ℕ) (t : ℝ) (x : ℂ) :
    (qarA4ParamFlow f g j n t).eval x=aoF (fun r => f r+x*g r) j n t :=
  qar_a4_param_value_eval f g hf hg _ t x

theorem qar_a4_param_linear_degree (f g : ℝ → ℂ) (j : ℕ) (t : ℝ) :
    (qarA4AffineJet f g j t).natDegree≤1 := by
  unfold qarA4AffineJet
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

theorem qar_a4_param_linear_coeff (f g : ℝ → ℂ) (j : ℕ) (t : ℝ) :
    (qarA4AffineJet f g j t).coeff 1=agActual g j t := by
  simp [qarA4AffineJet]

theorem qar_a4_param_mon_degree (f g : ℝ → ℂ) (t : ℝ) (js : List ℕ) :
    (qarA4ParamMon f g t js).natDegree≤js.length := by
  induction js with
  | nil => simp [qarA4ParamMon]
  | cons j js ih =>
    change (qarA4AffineJet f g j t*qarA4ParamMon f g t js).natDegree≤js.length+1
    have h := Polynomial.natDegree_mul_le_of_le (qar_a4_param_linear_degree f g j t) ih
    omega

theorem qar_a4_param_mon_top (f g : ℝ → ℂ) (t : ℝ) (js : List ℕ) :
    (qarA4ParamMon f g t js).coeff js.length=agActualMon g js t := by
  induction js with
  | nil => simp [qarA4ParamMon,agActualMon]
  | cons j js ih =>
    change (qarA4AffineJet f g j t*qarA4ParamMon f g t js).coeff (js.length+1)=_
    rw [show js.length+1=1+js.length by omega,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (qar_a4_param_linear_degree f g j t)
        (qar_a4_param_mon_degree f g t js),qar_a4_param_linear_coeff,ih]
    rfl


theorem qar_a4_param_value_degree (f g : ℝ → ℂ) (p : ajPoly) (t : ℝ) (n : ℕ)
    (h : ∀ a∈p, a.2.length≤n) : (qarA4ParamValue f g p t).natDegree≤n := by
  induction p with
  | nil => simp [qarA4ParamValue]
  | cons a p ih =>
    change (Polynomial.C a.1*qarA4ParamMon f g t a.2+qarA4ParamValue f g p t).natDegree≤n
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((qar_a4_param_mon_degree f g t a.2).trans (h a List.mem_cons_self))
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

noncomputable def qarA4TopSum (p : ajPoly) (n : ℕ) : ℂ :=
  (p.map (fun a => if a.2.length=n then a.1 else 0)).sum

theorem qar_a4_param_top_factor (f g : ℝ → ℂ) (p : ajPoly) (t : ℝ) (n : ℕ) (M : ℂ)
    (h : ∀ a∈p, a.2.length≤n)
    (hm : ∀ a∈p, a.2.length=n → agActualMon g a.2 t=M) :
    (qarA4ParamValue f g p t).coeff n=qarA4TopSum p n*M := by
  induction p with
  | nil => simp [qarA4ParamValue,qarA4TopSum]
  | cons a p ih =>
    have hp := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb he => hm b (List.mem_cons_of_mem _ hb) he)
    change (Polynomial.C a.1*qarA4ParamMon f g t a.2+qarA4ParamValue f g p t).coeff n =
      ((if a.2.length=n then a.1 else 0)+qarA4TopSum p n)*M
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,hp]
    by_cases he : a.2.length=n
    · have ht := qar_a4_param_mon_top f g t a.2
      rw [he] at ht
      rw [ht,hm a List.mem_cons_self he,ite_eq_left he]
      ring
    · have hd : (qarA4ParamMon f g t a.2).natDegree<n :=
        lt_of_le_of_lt (qar_a4_param_mon_degree f g t a.2)
          (lt_of_le_of_ne (h a List.mem_cons_self) he)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd,ite_eq_right he]
      ring

theorem qar_a4_gd_grade (n : ℕ) : ajGrade 0 (2*n) (ajGD n) := by
  by_cases hn : n=0
  · subst n
    intro a ha
    simp [ajGD] at ha
    subst a
    norm_num
  · obtain ⟨p,hp,hg⟩ := aj_gd_normal n (Nat.pos_of_ne_zero hn)
    rw [hp]
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
      omega
    · exact ⟨Nat.zero_le _,(hg a ha).2⟩

theorem qar_a4_iter_grade (j n : ℕ) : ajGrade 0 (2*n+j) (aoIter j (ajGD n)) := by
  induction j with
  | zero => simpa [aoIter] using qar_a4_gd_grade n
  | succ j ih =>
    change ajGrade 0 (2*n+(j+1)) (ajDiff (aoIter j (ajGD n)))
    simpa [Nat.add_assoc] using aj_grade_diff 0 (2*n+j) _ ih

theorem qar_a4_iter_length_bound (j n : ℕ) (a : ℂ × List ℕ)
    (ha : a∈aoIter j (ajGD n)) : a.2.length≤n := by
  induction j generalizing a with
  | zero =>
    have h := (qar_a4_gd_grade n a ha).2
    omega
  | succ j ih =>
    change a∈ajDiff (aoIter j (ajGD n)) at ha
    unfold ajDiff at ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨js,hjs,rfl⟩ := List.mem_map.mp ha
    exact (aj_dmon_stats b.2 js hjs).1.le.trans (ih b hb)

theorem qar_a4_param_flow_degree (f g : ℝ → ℂ) (j n : ℕ) (t : ℝ) :
    (qarA4ParamFlow f g j n t).natDegree≤n :=
  qar_a4_param_value_degree f g _ t n (qar_a4_iter_length_bound j n)

theorem qar_a4_zero_sum_mon (g : ℝ → ℂ) (t : ℝ) (js : List ℕ) (h : js.sum=0) :
    agActualMon g js t=(g t)^js.length := by
  induction js with
  | nil => simp [agActualMon]
  | cons j js ih =>
    simp only [List.sum_cons] at h
    have hj : j=0 := by omega
    have hs : js.sum=0 := by omega
    subst j
    simp only [agActualMon,agActual,List.length_cons,ih hs,pow_succ']

theorem qar_a4_one_sum_mon (g : ℝ → ℂ) (t : ℝ) (js : List ℕ) (h : js.sum=1) :
    agActualMon g js t=(g t)^(js.length-1)*agActual g 1 t := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    simp only [List.sum_cons] at h
    by_cases hj : j=0
    · subst j
      have hs : js.sum=1 := by omega
      have hlen : 0<js.length := by
        cases js with
        | nil => simp at hs
        | cons a l => simp
      change g t * agActualMon g js t = (g t)^js.length * agActual g 1 t
      rw [ih hs]
      have he : (g t)^js.length = (g t)^(js.length-1)*g t := by
        conv_lhs => rw [show js.length=js.length-1+1 by omega]
        rw [pow_succ]
      rw [he]
      ring
    · have hj' : j=1 := by omega
      have hs : js.sum=0 := by omega
      subst j
      simp only [agActualMon,List.length_cons,Nat.add_sub_cancel,qar_a4_zero_sum_mon g t js hs]
      ring

theorem qar_a4_dmon_length (js : List ℕ) : (ajDMon js).length=js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [ajDMon,ih]

theorem qar_a4_top_sum_append (p q : ajPoly) (n : ℕ) :
    qarA4TopSum (p++q) n=qarA4TopSum p n+qarA4TopSum q n := by
  simp [qarA4TopSum,List.map_append,List.sum_append]

theorem qar_a4_top_sum_mapped (a : ℂ × List ℕ) (ls : List (List ℕ)) (n : ℕ)
    (h : ∀ js∈ls, js.length=a.2.length) :
    qarA4TopSum (ls.map (fun js => (a.1,js))) n =
      (ls.length:ℂ)*(if a.2.length=n then a.1 else 0) := by
  induction ls with
  | nil => simp [qarA4TopSum]
  | cons js ls ih =>
    have hjs := h js List.mem_cons_self
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (if js.length=n then a.1 else 0)+qarA4TopSum (ls.map (fun b => (a.1,b))) n = _
    rw [hjs,htail]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem qar_a4_top_sum_diff (p : ajPoly) (n : ℕ) :
    qarA4TopSum (ajDiff p) n=(n:ℂ)*qarA4TopSum p n := by
  induction p with
  | nil => simp [qarA4TopSum,ajDiff]
  | cons a p ih =>
    change qarA4TopSum ((ajDMon a.2).map (fun js => (a.1,js))++ajDiff p) n =
      (n:ℂ)*((if a.2.length=n then a.1 else 0)+qarA4TopSum p n)
    rw [qar_a4_top_sum_append,ih,qar_a4_top_sum_mapped a _ n
      (fun js hjs => (aj_dmon_stats a.2 js hjs).1),qar_a4_dmon_length]
    by_cases h : a.2.length=n
    · rw [h,ite_eq_left rfl]; ring
    · rw [ite_eq_right h]; ring

noncomputable def qarA4PureCoefficient (n : ℕ) : ℂ := qarA4TopSum (ajGD n) n

theorem qar_a4_param_flow_top0 (f g : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    (qarA4ParamFlow f g 0 n t).coeff n=qarA4PureCoefficient n*(g t)^n := by
  change (qarA4ParamValue f g (ajGD n) t).coeff n=qarA4TopSum (ajGD n) n*(g t)^n
  apply qar_a4_param_top_factor f g _ t n _ (qar_a4_iter_length_bound 0 n)
  intro a ha he
  have hs := (qar_a4_gd_grade n a ha).2
  have hz : a.2.sum=0 := by omega
  rw [qar_a4_zero_sum_mon g t a.2 hz,he]

theorem qar_a4_param_flow_top1 (f g : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    (qarA4ParamFlow f g 1 n t).coeff n=(n:ℂ)*qarA4PureCoefficient n*(g t)^(n-1)*agActual g 1 t := by
  change (qarA4ParamValue f g (ajDiff (ajGD n)) t).coeff n = _
  have h := qar_a4_param_top_factor f g (ajDiff (ajGD n)) t n ((g t)^(n-1)*agActual g 1 t)
    (qar_a4_iter_length_bound 1 n) (by
      intro a ha he
      have hs := (qar_a4_iter_grade 1 n a ha).2
      have hz : a.2.sum=1 := by omega
      rw [qar_a4_one_sum_mon g t a.2 hz,he])
  rw [h,qar_a4_top_sum_diff]
  unfold qarA4PureCoefficient
  ring

theorem qar_a4_parameter_lenard (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (n : ℕ) (t : ℝ) :
    qarA4ParamFlow f g 1 (n+1) t=qarA4ParamFlow f g 3 n t-
      Polynomial.C 4*(qarA4AffineJet f g 0 t*qarA4ParamFlow f g 1 n t)-
      Polynomial.C 2*(qarA4AffineJet f g 1 t*qarA4ParamFlow f g 0 n t) := by
  apply SAP.hill_complex_polynomial_eval_ext
  intro x
  have hV : atSmooth (fun t => f t+x*g t) := hf.add (contDiff_const.mul hg)
  have h := ao_lenard_all_orders (fun t => f t+x*g t) t
    (fun i => at_smooth_all_jets _ hV i t) n
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,qarA4AffineJet,
    Polynomial.eval_add,Polynomial.eval_X,qar_a4_param_flow_eval f g hf hg]
  rw [qar_a4_affine_jets f g hf hg x 1] at h
  simp only [agActual] at h ⊢
  linear_combination h

theorem qar_a4_pure_coefficient_initial : qarA4PureCoefficient 0=1 := by
  simp [qarA4PureCoefficient,qarA4TopSum,ajGD]

theorem qar_a4_pure_coefficient_recurrence (n : ℕ) :
    ((n:ℂ)+1)*qarA4PureCoefficient (n+1)=-(4*(n:ℂ)+2)*qarA4PureCoefficient n := by
  let f : ℝ → ℂ := fun _ => 0
  let g : ℝ → ℂ := fun t => (t:ℂ)
  have hf : atSmooth f := contDiff_const
  have hg : atSmooth g := Complex.ofRealCLM.contDiff
  have hg1 : g 1=1 := by simp [g]
  have hd1 : agActual g 1 1=1 := by
    change deriv g 1=1
    simpa [g] using ((hasDerivAt_id (1:ℝ)).ofReal_comp).deriv
  have h := congrArg (fun P : Polynomial ℂ => P.coeff (n+1)) (qar_a4_parameter_lenard f g hf hg n 1)
  have hz : (qarA4ParamFlow f g 3 n 1).coeff (n+1)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qar_a4_param_flow_degree f g 3 n 1) (by omega))
  have hp1 : (qarA4AffineJet f g 0 1*qarA4ParamFlow f g 1 n 1).coeff (n+1)=
      (qarA4AffineJet f g 0 1).coeff 1*(qarA4ParamFlow f g 1 n 1).coeff n := by
    rw [show n+1=1+n by omega]
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le (qar_a4_param_linear_degree f g 0 1)
      (qar_a4_param_flow_degree f g 1 n 1)
  have hp0 : (qarA4AffineJet f g 1 1*qarA4ParamFlow f g 0 n 1).coeff (n+1)=
      (qarA4AffineJet f g 1 1).coeff 1*(qarA4ParamFlow f g 0 n 1).coeff n := by
    rw [show n+1=1+n by omega]
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le (qar_a4_param_linear_degree f g 1 1)
      (qar_a4_param_flow_degree f g 0 n 1)
  have hg0 : agActual g 0 1=1 := hg1
  simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,hz,hp1,hp0,qar_a4_param_linear_coeff,
    qar_a4_param_flow_top0,qar_a4_param_flow_top1,hg0,hg1,hd1,one_pow,mul_one,one_mul,
    Nat.cast_add,Nat.cast_one] at h
  linear_combination h

theorem qar_a4_pure_coefficient_nonzero (n : ℕ) : qarA4PureCoefficient n≠0 := by
  induction n with
  | zero => rw [qar_a4_pure_coefficient_initial]; exact one_ne_zero
  | succ n ih =>
    intro hz
    have h := qar_a4_pure_coefficient_recurrence n
    rw [hz,mul_zero] at h
    have hn : (4*(n:ℂ)+2)≠0 := by exact_mod_cast (show 4*n+2≠0 by omega)
    exact (mul_ne_zero (neg_ne_zero.mpr hn) ih) h.symm

end AffineRankA4

/-! A5: theta-free affine rigidity. Finite polynomial rank certificates by
fraction-free elimination, followed by a primitive argument for the leading
coefficient functions. No global meromorphic representation is required. -/
section AffineRigidityA5
open scoped BigOperators Polynomial
open Set
set_option maxHeartbeats 4000000

/-- Independence of the first n functions, with coefficients in C. -/
def qarA5Independent (F : ℕ → ℝ → ℂ) (n : ℕ) : Prop :=
  ∀ c : ℕ → ℂ, (∀ t, ∑ i ∈ Finset.range n, c i * F i t = 0) →
    ∀ i < n, c i = 0

theorem qar_a5_independent_zero (F : ℕ → ℝ → ℂ) : qarA5Independent F 0 := by
  intro c hc i hi
  omega

theorem qar_a5_independent_pivot (F : ℕ → ℝ → ℂ) (n : ℕ)
    (h : qarA5Independent F (n+1)) : ∃ t, F n t ≠ 0 := by
  classical
  by_contra! hz
  let c : ℕ → ℂ := fun i => if i=n then 1 else 0
  have hs : ∀ t, ∑ i ∈ Finset.range (n+1), c i*F i t=0 := by
    intro t
    rw [Finset.sum_range_succ, hz t, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro i hi
    simp [c,ne_of_lt (Finset.mem_range.mp hi)]
  have he := h c hs n (by omega)
  simp [c] at he

/-- Eliminate the last column by cross multiplication at a pivot. -/
theorem qar_a5_independent_elimination (F : ℕ → ℝ → ℂ) (n : ℕ) (s : ℝ)
    (h : qarA5Independent F (n+1)) (hp : F n s ≠ 0) :
    qarA5Independent (fun i t => F n s*F i t-F i s*F n t) n := by
  classical
  intro c hc i hi
  let d : ℕ → ℂ := fun j => if j=n then -(∑ k ∈ Finset.range n, c k*F k s)
    else F n s*c j
  have hsum (t : ℝ) : ∑ j ∈ Finset.range n, d j*F j t =
      F n s*(∑ j ∈ Finset.range n, c j*F j t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [d,ne_of_lt (Finset.mem_range.mp hj),mul_assoc]
  have hr (t : ℝ) : ∑ j ∈ Finset.range (n+1), d j*F j t=0 := by
    rw [Finset.sum_range_succ,hsum]
    have he := hc t
    simp only [mul_sub,Finset.sum_sub_distrib] at he
    have he1 : (∑ j ∈ Finset.range n, c j*(F n s*F j t)) =
        F n s*(∑ j ∈ Finset.range n, c j*F j t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have he2 : (∑ j ∈ Finset.range n, c j*(F j s*F n t)) =
        (∑ j ∈ Finset.range n, c j*F j s)*F n t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he1,he2] at he
    have hd : d n = -(∑ k ∈ Finset.range n, c k*F k s) := by simp [d]
    rw [hd]
    linear_combination he
  have hz := h d hr i (by omega)
  have hh : F n s*c i=0 := by simpa [d,ne_of_lt hi] using hz
  exact (mul_eq_zero.mp hh).resolve_left hp

/-- A relation for the original columns gives a relation for the eliminated
columns, without any division or nonzero-pivot hypothesis. -/
theorem qar_a5_eliminate_relation (F : ℕ → ℝ → ℂ) (n : ℕ) (s : ℝ)
    (c : ℕ → ℂ) (h : ∀ t, ∑ i ∈ Finset.range (n+1), c i*F i t=0) :
    ∀ t, ∑ i ∈ Finset.range n, c i*(F n s*F i t-F i s*F n t)=0 := by
  intro t
  have ht := h t
  have hs := h s
  rw [Finset.sum_range_succ] at ht hs
  simp only [mul_sub,Finset.sum_sub_distrib]
  have he1 : (∑ i ∈ Finset.range n, c i*(F n s*F i t)) =
      F n s*(∑ i ∈ Finset.range n, c i*F i t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he2 : (∑ i ∈ Finset.range n, c i*(F i s*F n t)) =
      (∑ i ∈ Finset.range n, c i*F i s)*F n t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he1,he2]
  linear_combination F n s*ht-F n t*hs

noncomputable def qarA5Eliminate (P : ℕ → ℝ → Polynomial ℂ) (n : ℕ) (s : ℝ) :
    ℕ → ℝ → Polynomial ℂ := fun i t => P n s*P i t-P i s*P n t

theorem qar_a5_eliminate_degree (P : ℕ → ℝ → Polynomial ℂ) (n d : ℕ) (s : ℝ)
    (h : ∀ i<n+1, ∀ t, (P i t).natDegree≤d) (i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA5Eliminate P n s i t).natDegree≤d+d := by
  unfold qarA5Eliminate
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le_of_le (h n (by omega) s) (h i (by omega) t)
  · exact Polynomial.natDegree_mul_le_of_le (h i (by omega) s) (h n (by omega) t)

theorem qar_a5_eliminate_top (P : ℕ → ℝ → Polynomial ℂ) (n d : ℕ) (s : ℝ)
    (h : ∀ i<n+1, ∀ t, (P i t).natDegree≤d) (i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA5Eliminate P n s i t).coeff (d+d)=
      (P n s).coeff d*(P i t).coeff d-(P i s).coeff d*(P n t).coeff d := by
  unfold qarA5Eliminate
  rw [Polynomial.coeff_sub,
    Polynomial.coeff_mul_add_eq_of_natDegree_le (h n (by omega) s) (h i (by omega) t),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (h i (by omega) s) (h n (by omega) t)]

theorem qar_a5_eliminate_eval (P : ℕ → ℝ → Polynomial ℂ) (n : ℕ) (s t : ℝ) (i : ℕ) (x : ℂ) :
    (qarA5Eliminate P n s i t).eval x = (P n s).eval x*(P i t).eval x-
      (P i s).eval x*(P n t).eval x := by
  simp [qarA5Eliminate]

/-- Rank certificate: outside the zero set of a single nonzero polynomial,
all the evaluated column functions are independent. This is a constructive
fraction-free substitute for the determinant argument. -/
theorem qar_a5_polynomial_rank_certificate (P : ℕ → ℝ → Polynomial ℂ) (n d : ℕ)
    (hd : ∀ i<n, ∀ t, (P i t).natDegree≤d)
    (hi : qarA5Independent (fun i t => (P i t).coeff d) n) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (P i t).eval x) n := by
  induction n generalizing P d with
  | zero => exact ⟨1,one_ne_zero,fun _ _ => qar_a5_independent_zero _⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := qar_a5_independent_pivot _ n hi
    let Q := qarA5Eliminate P n s
    have hQd : ∀ i<n, ∀ t, (Q i t).natDegree≤d+d :=
      fun i h t => qar_a5_eliminate_degree P n d s hd i h t
    have hQi : qarA5Independent (fun i t => (Q i t).coeff (d+d)) n := by
      intro c hc i h
      apply qar_a5_independent_elimination (fun j t => (P j t).coeff d) n s hi hs c _ i h
      intro t
      rw [← hc t]
      apply Finset.sum_congr rfl
      intro j hj
      change c j * ((P n s).coeff d * (P j t).coeff d - (P j s).coeff d * (P n t).coeff d) =
        c j * (qarA5Eliminate P n s j t).coeff (d+d)
      rw [qar_a5_eliminate_top P n d s hd j (Finset.mem_range.mp hj) t]
    obtain ⟨R,hR,hcert⟩ := ih Q (d+d) hQd hQi
    have hp : P n s≠0 := by
      intro hz
      apply hs
      simp [hz]
    refine ⟨R*P n s,mul_ne_zero hR hp,?_⟩
    intro x hx c hc i hi'
    have hprod : R.eval x*(P n s).eval x≠0 := by simpa only [Polynomial.eval_mul] using hx
    have hr : R.eval x≠0 := fun hz => hprod (by rw [hz,zero_mul])
    have hp' : (P n s).eval x≠0 := fun hz => hprod (by rw [hz,mul_zero])
    have hel := qar_a5_eliminate_relation (fun j t => (P j t).eval x) n s c hc
    have hQrel : ∀ t, ∑ j ∈ Finset.range n, c j*(Q j t).eval x=0 := by
      intro t
      rw [← hel t]
      apply Finset.sum_congr rfl
      intro j _
      change c j*(qarA5Eliminate P n s j t).eval x = _
      rw [qar_a5_eliminate_eval]
    have hzero := hcert x hr c hQrel
    by_cases hlt : i<n
    · exact hzero i hlt
    · have he : i=n := by omega
      subst i
      have hlast := hc s
      rw [Finset.sum_range_succ] at hlast
      have hsum : ∑ j ∈ Finset.range n, c j*(P j s).eval x=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hzero j (Finset.mem_range.mp hj),zero_mul]
      rw [hsum,zero_add] at hlast
      exact (mul_eq_zero.mp hlast).resolve_right hp'

/-- Finite exceptional locus, obtained from a nonzero polynomial using the
same infinite-root theorem used in the SAP and EBP foundations. -/
theorem qar_a5_polynomial_root_finite (P : Polynomial ℂ) (hP : P≠0) :
    {x : ℂ | P.eval x=0}.Finite := by
  classical
  by_contra h
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot P
  exact h

noncomputable def qarA5Primitive (c : ℕ → ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range n, Polynomial.C (c i*qarA4PureCoefficient (i+1))*Polynomial.X^(i+1)

noncomputable def qarA5Leading (g : ℝ → ℂ) (i : ℕ) (t : ℝ) : ℂ :=
  ((i+1:ℕ):ℂ)*qarA4PureCoefficient (i+1)*(g t)^i*agActual g 1 t

theorem qar_a5_primitive_eval (c : ℕ → ℂ) (n : ℕ) (x : ℂ) :
    (qarA5Primitive c n).eval x =
      ∑ i ∈ Finset.range n, (c i*qarA4PureCoefficient (i+1))*x^(i+1) := by
  induction n with
  | zero => simp [qarA5Primitive]
  | succ n ih =>
    unfold qarA5Primitive at ih ⊢
    rw [Finset.sum_range_succ,Polynomial.eval_add,ih,Finset.sum_range_succ]
    simp

theorem qar_a5_primitive_coeff (c : ℕ → ℂ) (n i : ℕ) (hi : i<n) :
    (qarA5Primitive c n).coeff (i+1)=c i*qarA4PureCoefficient (i+1) := by
  classical
  unfold qarA5Primitive
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul]
    simp
  · intro j hj hji
    have hne : i+1≠j+1 := by omega
    rw [Polynomial.coeff_C_mul]
    simp [Polynomial.coeff_X_pow, Ne.symm hji]
  · intro h
    exact (h (Finset.mem_range.mpr hi)).elim

theorem qar_a5_primitive_derivative (g : ℝ → ℂ) (hg : atSmooth g) (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => (qarA5Primitive c n).eval (g r))
      (∑ i ∈ Finset.range n, c i*qarA5Leading g i t) t := by
  induction n with
  | zero => simpa [qarA5Primitive] using (hasDerivAt_const t (0:ℂ))
  | succ n ih =>
    have hd : HasDerivAt g (agActual g 1 t) t :=
      at_jet_derivative g 0 t (at_smooth_all_jets g hg 0 t)
    have hm := (hasDerivAt_const t (c n*qarA4PureCoefficient (n+1))).mul (hd.pow (n+1))
    have he : (fun r => (qarA5Primitive c (n+1)).eval (g r)) =
        (fun r => (qarA5Primitive c n).eval (g r) +
          (c n*qarA4PureCoefficient (n+1))*(g r)^(n+1)) := by
      funext r
      rw [qar_a5_primitive_eval,Finset.sum_range_succ,qar_a5_primitive_eval]
    rw [he,Finset.sum_range_succ]
    apply (ih.add hm).congr_deriv
    simp [qarA5Leading]; ring

/-- The primitive removes the possible zeros of g'. An infinite range of g
forces every coefficient in a relation of the leading functions to vanish. -/
theorem qar_a5_leading_independent (g : ℝ → ℂ) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (n : ℕ) : qarA5Independent (qarA5Leading g) n := by
  intro c hc i hi'
  have hd (t : ℝ) : HasDerivAt (fun r => (qarA5Primitive c n).eval (g r)) 0 t := by
    rw [← hc t]
    exact qar_a5_primitive_derivative g hg c n t
  have he (t : ℝ) : (qarA5Primitive c n).eval (g t)=(qarA5Primitive c n).eval (g 0) :=
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
  let P := qarA5Primitive c n-Polynomial.C ((qarA5Primitive c n).eval (g 0))
  have hroots : {z : ℂ | P.IsRoot z}.Infinite := by
    apply hi.mono
    intro z hz
    obtain ⟨t,rfl⟩ := hz
    change P.eval (g t)=0
    simp [P,he t]
  have hP := Polynomial.eq_zero_of_infinite_isRoot P hroots
  have hz := congrArg (fun Q : Polynomial ℂ => Q.coeff (i+1)) hP
  have hz' : c i*qarA4PureCoefficient (i+1)=0 := by
    simpa [P,Polynomial.coeff_sub,qar_a5_primitive_coeff c n i hi'] using hz
  exact (mul_eq_zero.mp hz').resolve_right (qar_a4_pure_coefficient_nonzero (i+1))

/-- Equalize all column degrees to n. The leading functions are unaffected. -/
noncomputable def qarA5Column (f g : ℝ → ℂ) (n i : ℕ) (t : ℝ) : Polynomial ℂ :=
  Polynomial.X^(n-(i+1))*qarA4ParamFlow f g 1 (i+1) t

theorem qar_a5_column_degree (f g : ℝ → ℂ) (n i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA5Column f g n i t).natDegree≤n := by
  unfold qarA5Column
  have h := Polynomial.natDegree_mul_le_of_le
    (show (Polynomial.X^(n-(i+1)) : Polynomial ℂ).natDegree≤n-(i+1) by simp)
    (qar_a4_param_flow_degree f g 1 (i+1) t)
  exact h.trans (by omega)

theorem qar_a5_column_top (f g : ℝ → ℂ) (n i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA5Column f g n i t).coeff n=qarA5Leading g i t := by
  have h := Polynomial.coeff_mul_add_eq_of_natDegree_le
    (show (Polynomial.X^(n-(i+1)) : Polynomial ℂ).natDegree≤n-(i+1) by simp)
    (qar_a4_param_flow_degree f g 1 (i+1) t)
  rw [show n-(i+1)+(i+1)=n by omega] at h
  unfold qarA5Column
  rw [h,qar_a4_param_flow_top1]
  simp [qarA5Leading]

theorem qar_a5_column_eval (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (n i : ℕ) (t : ℝ) (x : ℂ) :
    (qarA5Column f g n i t).eval x=x^(n-(i+1))*aoF (fun r => f r+x*g r) 1 (i+1) t := by
  simp [qarA5Column,qar_a4_param_flow_eval f g hf hg]

theorem qar_a5_column_independent (f g : ℝ → ℂ) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (n : ℕ) :
    qarA5Independent (fun i t => (qarA5Column f g n i t).coeff n) n := by
  intro c hc i hi'
  apply qar_a5_leading_independent g hg hi n c _ i hi'
  intro t
  rw [← hc t]
  apply Finset.sum_congr rfl
  intro j hj
  change c j * qarA5Leading g j t = c j * (qarA5Column f g n j t).coeff n
  rw [qar_a5_column_top f g n j (Finset.mem_range.mp hj) t]

theorem qar_a5_affine_rank_certificate (f g : ℝ → ℂ) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (qarA5Column f g n i t).eval x) n :=
  qar_a5_polynomial_rank_certificate (qarA5Column f g n) n n
    (fun i h t => qar_a5_column_degree f g n i h t)
    (qar_a5_column_independent f g hg hi n)

/-- Outside a finite algebraic exceptional set the first n actual stationary
flows are independent. x=0 is handled by including it in the exceptional set. -/
theorem qar_a5_flow_independent_of_certificate (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (n : ℕ) (x : ℂ) (hx : x≠0)
    (h : qarA5Independent (fun i t => (qarA5Column f g n i t).eval x) n) :
    qarA5Independent (fun i t => aoF (fun r => f r+x*g r) 1 (i+1) t) n := by
  intro c hc i hi
  let d : ℕ → ℂ := fun j => c j/x^(n-(j+1))
  have he (t : ℝ) : ∑ j ∈ Finset.range n, d j*(qarA5Column f g n j t).eval x=0 := by
    rw [← hc t]
    apply Finset.sum_congr rfl
    intro j _
    rw [qar_a5_column_eval f g hf hg]
    unfold d
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  have hz := h d he i hi
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hx)

theorem qar_a5_stationary_relation (V : ℝ → ℂ) (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hs : ∀ t, ajValue V (ajStationary n c) t=0) :
    ¬ qarA5Independent (fun i t => aoF V 1 (i+1) t) n := by
  intro h
  let d : ℕ → ℂ := fun i => if i=n-1 then 1 else c (i+1)
  have he (t : ℝ) : ∑ i ∈ Finset.range n, d i*aoF V 1 (i+1) t=0 := by
    have ht := hs t
    rw [ax30_stationary_sum] at ht
    have hsum : ∑ i ∈ Finset.range (n-1), d i*aoF V 1 (i+1) t =
        ∑ i ∈ Finset.range (n-1), c (i+1)*aoF V 1 (i+1) t := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [d,ne_of_lt (Finset.mem_range.mp hi)]
    conv_lhs => rw [show n=n-1+1 by omega,Finset.sum_range_succ]
    have hd : d (n-1)=1 := by simp [d]
    rw [hsum,hd,one_mul,show n-1+1=n by omega]
    linear_combination ht
  have hz := h d he (n-1) (by omega)
  simp [d] at hz

def qarA5StationaryAt (f g : ℝ → ℂ) (n : ℕ) (x : ℂ) : Prop :=
  0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue (fun r => f r+x*g r) (ajStationary n c) t=0

theorem qar_a5_stationary_order_certificate (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, qarA5StationaryAt f g n x → R.eval x=0 := by
  obtain ⟨P,hP,hcert⟩ := qar_a5_affine_rank_certificate f g hg hi n
  refine ⟨Polynomial.X*P,mul_ne_zero Polynomial.X_ne_zero hP,?_⟩
  intro x hx
  by_contra hne
  have hp : x*P.eval x≠0 := by simpa using hne
  have hx0 : x≠0 := fun hz => hp (by rw [hz,zero_mul])
  have hP0 : P.eval x≠0 := fun hz => hp (by rw [hz,mul_zero])
  obtain ⟨hn,c,hc⟩ := hx
  exact qar_a5_stationary_relation _ n hn c hc
    (qar_a5_flow_independent_of_certificate f g hf hg n x hx0 (hcert x hP0))

theorem qar_a5_stationary_order_finite (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (n : ℕ) :
    {x : ℂ | qarA5StationaryAt f g n x}.Finite := by
  obtain ⟨R,hR,h⟩ := qar_a5_stationary_order_certificate f g hf hg hi n
  exact (qar_a5_polynomial_root_finite R hR).subset h

theorem qar_a5_stationary_parameters_countable (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) : {x : ℂ | ∃ n, qarA5StationaryAt f g n x}.Countable := by
  have he : {x : ℂ | ∃ n, qarA5StationaryAt f g n x} =
      ⋃ n : ℕ, {x : ℂ | qarA5StationaryAt f g n x} := by ext x; simp
  rw [he]
  exact Set.countable_iUnion (fun n => (qar_a5_stationary_order_finite f g hf hg hi n).countable)

/-- Any continuous nonconstant real function has an infinite range. -/
theorem qar_a5_real_range_infinite (g : ℝ → ℝ) (hg : Continuous g)
    (hn : ∃ s t, g s≠g t) : (Set.range g).Infinite := by
  obtain ⟨s,t,hst⟩ := hn
  have hw : ∃ a b, g a<g b := by
    rcases lt_or_gt_of_ne hst with h | h
    · exact ⟨s,t,h⟩
    · exact ⟨t,s,h⟩
  obtain ⟨a,b,hab⟩ := hw
  let F : ℝ → ℝ := fun r => g (a+r*(b-a))
  have hF : Continuous F := hg.comp (by fun_prop)
  have h0 : F 0=g a := by simp [F]
  have h1 : F 1=g b := by
    dsimp [F]
    congr 1; ring
  have hsub : Set.Ioo (g a) (g b) ⊆ Set.range g := by
    intro y hy
    have hy' : y∈Set.Icc (F 0) (F 1) := by rw [h0,h1]; exact ⟨hy.1.le,hy.2.le⟩
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hF.continuousOn hy'
    exact ⟨a+r*(b-a),hr⟩
  exact (Set.Ioo_infinite hab).mono hsub

theorem qar_a5_negcast_range_infinite (g : ℝ → ℝ) (hi : (Set.range g).Infinite) :
    (Set.range (fun t => -(g t:ℂ))).Infinite := by
  intro hfin
  apply hi
  apply (hfin.image (fun z : ℂ => -z.re)).subset
  intro y hy
  obtain ⟨t,rfl⟩ := hy
  exact ⟨-(g t:ℂ),⟨t,rfl⟩,by simp⟩

/-- Direct SAP family, with no theta-realization hypothesis. -/
def qarA5SAPAt (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ (hc : Continuous (fun t => f t+x*g t))
    (hp : Function.Periodic (fun t => f t+x*g t) L), SAP.HillSAPCanonicalPure hL hc hp

theorem qar_a5_sap_stationary_at (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ) (x : ℝ)
    (h : qarA5SAPAt L hL f g x) :
    ∃ n, qarA5StationaryAt (fun t => -(f t:ℂ)) (fun t => -(g t:ℂ)) n (x:ℂ) := by
  obtain ⟨hc,hp,ha⟩ := h
  obtain ⟨n,hn,c,hs⟩ := qar_a4_sap_normalized_stationary L hL _ hc hp ha
  refine ⟨n,hn,c,?_⟩
  have he : (fun t => -((f t+x*g t:ℝ):ℂ)) = (fun t => -(f t:ℂ)+(x:ℂ)*(-(g t:ℂ))) := by
    funext t
    push_cast
    ring
  rw [← he]
  exact hs

theorem qar_a5_sap_parameters_countable_smooth (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (hf : SAP.HillSmooth f) (hg : SAP.HillSmooth g) (hn : ∃ s t, g s≠g t) :
    {x : ℝ | qarA5SAPAt L hL f g x}.Countable := by
  have hfc : atSmooth (fun t => -(f t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hf).neg
  have hgc : atSmooth (fun t => -(g t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hg).neg
  have hgi := qar_a5_negcast_range_infinite g (qar_a5_real_range_infinite g hg.continuous hn)
  have hcount := qar_a5_stationary_parameters_countable _ _ hfc hgc hgi
  apply (hcount.image Complex.re).mono
  intro x hx
  exact ⟨(x:ℂ),qar_a5_sap_stationary_at L hL f g x hx,by simp⟩

/-- Two distinct SAP-admissible parameters already force smoothness of the
base and the direction. This avoids assuming smoothness of the input family. -/
theorem qar_a5_sap_two_parameters_smooth (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ) (x y : ℝ)
    (hne : x≠y) (hx : qarA5SAPAt L hL f g x) (hy : qarA5SAPAt L hL f g y) :
    SAP.HillSmooth f ∧ SAP.HillSmooth g := by
  obtain ⟨hcx,hpx,hax⟩ := hx
  obtain ⟨hcy,hpy,hay⟩ := hy
  have hsx := (SAP.hill_sap_main_integrability hL hcx hpx hax).2.1
  have hsy := (SAP.hill_sap_main_integrability hL hcy hpy hay).2.1
  have hg : SAP.HillSmooth g := by
    have h : SAP.HillSmooth (fun t => (x-y)⁻¹*((f t+x*g t)-(f t+y*g t))) :=
      contDiff_const.mul (hsx.sub hsy)
    have he : (fun t => (x-y)⁻¹*((f t+x*g t)-(f t+y*g t)))=g := by
      funext t
      field_simp [sub_ne_zero.mpr hne]; ring
    rw [he] at h
    exact h
  have hf : SAP.HillSmooth f := by
    have h : SAP.HillSmooth (fun t => f t+x*g t-x*g t) :=
      hsx.sub (contDiff_const.mul hg)
    have he : (fun t => f t+x*g t-x*g t)=f := by funext t; ring
    rw [he] at h
    exact h
  exact ⟨hf,hg⟩

/-- Countability for the actual SAP family, even when only individual
admissible members are initially known to be continuous and periodic. -/
theorem qar_a5_sap_parameters_countable (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (hn : ∃ s t, g s≠g t) : {x : ℝ | qarA5SAPAt L hL f g x}.Countable := by
  classical
  by_cases h : ∃ x y, x≠y ∧ qarA5SAPAt L hL f g x ∧ qarA5SAPAt L hL f g y
  · obtain ⟨x,y,hne,hx,hy⟩ := h
    obtain ⟨hf,hg⟩ := qar_a5_sap_two_parameters_smooth L hL f g x y hne hx hy
    exact qar_a5_sap_parameters_countable_smooth L hL f g hf hg hn
  · by_cases hne : ∃ x, qarA5SAPAt L hL f g x
    · obtain ⟨x,hx⟩ := hne
      apply (Set.countable_singleton x).mono
      intro y hy
      change y=x
      by_contra hxy
      exact h ⟨y,x,hxy,hy,hx⟩
    · have he : {x : ℝ | qarA5SAPAt L hL f g x}=∅ := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
        exact fun hx => hne ⟨x,hx⟩
      rw [he]
      exact Set.countable_empty

/-- Theta-free rigidity for an uncountable set of actual SAP couplings. -/
theorem qar_a5_sap_uncountable_rigidity (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (h : ¬ {x : ℝ | qarA5SAPAt L hL f g x}.Countable) : ∀ t, g t=g 0 := by
  intro t
  by_contra hn
  exact h (qar_a5_sap_parameters_countable L hL f g ⟨t,0,hn⟩)

/-- Transfer to any uncountable subset, including a nondegenerate interval. -/
theorem qar_a5_sap_uncountable_subset_rigidity (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA5SAPAt L hL f g x) :
    ∀ t, g t=g 0 := by
  apply qar_a5_sap_uncountable_rigidity L hL f g
  intro hc
  exact hS (hc.mono (fun x hx => h x hx))

/-- Spectral formulation of the same theorem, not merely a statement about
formal stationary equations. -/
theorem qar_a5_sap_spectral_uncountable_rigidity (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, ∃ (hc : Continuous (fun t => f t+x*g t))
      (_hp : Function.Periodic (fun t => f t+x*g t) L),
      Set.Ici (0:ℝ) ⊆ SAP.hillRealSpectrum hc) : ∀ t, g t=g 0 := by
  apply qar_a5_sap_uncountable_subset_rigidity L hL f g S hS
  intro x hx
  obtain ⟨hc,hp,hs⟩ := h x hx
  exact ⟨hc,hp,(SAP.hill_sap_canonical_iff hL hc hp).mpr hs⟩

/-- Positive FLRW scale with affine mass-squared coefficient: uncountably
many admissible mass-squared parameters imply an actually constant scale. -/
theorem qar_a5_scalar_uncountable_rigidity (L : ℝ) (hL : 0<L) (f a : ℝ → ℝ)
    (ha : ∀ t, 0<a t) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA5SAPAt L hL f (fun t => a t^2) x) : ∀ t, a t=a 0 := by
  have hsq := qar_a5_sap_uncountable_subset_rigidity L hL f (fun t => a t^2) S hS h
  intro t
  have hz : (a t-a 0)*(a t+a 0)=0 := by nlinarith [hsq t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos (ha t) (ha 0))))

end AffineRigidityA5

/-! A5 consequences: bounded hierarchy order, interval and multiparameter
rigidity, and the original covariance formulation. -/
section AffineConsequencesA5
open Set
open scoped BigOperators
set_option maxHeartbeats 4000000

theorem qar_a5_bounded_order_certificate (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (N : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x n, n≤N → qarA5StationaryAt f g n x → R.eval x=0 := by
  induction N with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    intro x n hn hx
    have hp := hx.1
    omega
  | succ N ih =>
    obtain ⟨P,hP,hcert⟩ := ih
    obtain ⟨Q,hQ,hQcert⟩ := qar_a5_stationary_order_certificate f g hf hg hi (N+1)
    refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
    intro x n hn hx
    rw [Polynomial.eval_mul]
    by_cases h : n≤N
    · rw [hcert x n h hx,zero_mul]
    · have he : n=N+1 := by omega
      subst n
      rw [hQcert x hx,mul_zero]

theorem qar_a5_bounded_order_finite (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (hi : (Set.range g).Infinite) (N : ℕ) :
    {x : ℂ | ∃ n≤N, qarA5StationaryAt f g n x}.Finite := by
  obtain ⟨R,hR,hcert⟩ := qar_a5_bounded_order_certificate f g hf hg hi N
  apply (qar_a5_polynomial_root_finite R hR).subset
  intro x hx
  obtain ⟨n,hn,hs⟩ := hx
  exact hcert x n hn hs

/-- A finite bound on hierarchy level forces a finite set of parameters,
not just a countable one. -/
theorem qar_a5_bounded_order_infinite_rigidity (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (N : ℕ) (S : Set ℂ) (hS : S.Infinite)
    (hs : ∀ x∈S, ∃ n≤N, qarA5StationaryAt f g n x) : (Set.range g).Finite := by
  by_contra h
  exact hS ((qar_a5_bounded_order_finite f g hf hg h N).subset (fun x hx => hs x hx))

/-- An explicit injection of the real line into any nonempty open interval. -/
noncomputable def qarA5IntervalMap (a b x : ℝ) : ℝ :=
  a+(b-a)*Real.exp x/(1+Real.exp x)

theorem qar_a5_interval_map_mem (a b : ℝ) (hab : a<b) (x : ℝ) :
    qarA5IntervalMap a b x∈Set.Ioo a b := by
  have he := Real.exp_pos x
  have hd : 0<1+Real.exp x := by positivity
  have hp : 0<(b-a)*Real.exp x/(1+Real.exp x) := div_pos (mul_pos (sub_pos.mpr hab) he) hd
  have hlt : (b-a)*Real.exp x/(1+Real.exp x)<b-a := by
    apply (div_lt_iff₀ hd).2
    nlinarith only [hab]
  unfold qarA5IntervalMap
  exact ⟨by linarith,by linarith⟩

theorem qar_a5_interval_map_injective (a b : ℝ) (hab : a<b) :
    Function.Injective (qarA5IntervalMap a b) := by
  intro x y h
  have hx : 1+Real.exp x≠0 := by positivity
  have hy : 1+Real.exp y≠0 := by positivity
  have hb : b-a≠0 := ne_of_gt (sub_pos.mpr hab)
  have he : (b-a)*Real.exp x/(1+Real.exp x)=(b-a)*Real.exp y/(1+Real.exp y) := by
    unfold qarA5IntervalMap at h
    linarith
  have hh := (div_eq_div_iff hx hy).mp he
  have hz : (b-a)*(Real.exp x-Real.exp y)=0 := by linear_combination hh
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb)
  exact Real.exp_injective heq

theorem qar_a5_interval_uncountable (a b : ℝ) (hab : a<b) : ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hp := hc.preimage (qar_a5_interval_map_injective a b hab)
  have he : qarA5IntervalMap a b ⁻¹' Set.Ioo a b = Set.univ := by
    ext x
    simp [qar_a5_interval_map_mem a b hab x]
  rw [he] at hp
  exact Set.not_countable_univ hp

theorem qar_a5_sap_interval_rigidity (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (a b : ℝ) (hab : a<b) (h : ∀ x∈Set.Ioo a b, qarA5SAPAt L hL f g x) :
    ∀ t, g t=g 0 :=
  qar_a5_sap_uncountable_subset_rigidity L hL f g (Set.Ioo a b) (qar_a5_interval_uncountable a b hab) h

theorem qar_a5_sap_interval_obstruction (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (a b : ℝ) (hab : a<b) (hn : ∃ s t, g s≠g t) :
    ∃ x∈Set.Ioo a b, ¬ qarA5SAPAt L hL f g x := by
  by_contra! h
  have he := qar_a5_sap_interval_rigidity L hL f g a b hab h
  obtain ⟨s,t,hst⟩ := hn
  exact hst ((he s).trans (he t).symm)

theorem qar_a5_scalar_interval_rigidity (L : ℝ) (hL : 0<L) (f a : ℝ → ℝ)
    (ha : ∀ t, 0<a t) (l r : ℝ) (hlr : l<r)
    (h : ∀ x∈Set.Ioo l r, qarA5SAPAt L hL f (fun t => a t^2) x) : ∀ t, a t=a 0 :=
  qar_a5_scalar_uncountable_rigidity L hL f a ha (Set.Ioo l r) (qar_a5_interval_uncountable l r hlr) h

theorem qar_a5_sap_covariance_uncountable_rigidity (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, ∃ (hc : Continuous (fun t => f t+x*g t))
      (hp : Function.Periodic (fun t => f t+x*g t) L), ∀ E : ℝ, 0<E →
        let F := SAP.hillEnergyFrame (fun t => f t+x*g t) L hL hc hp E
        ∃ U V W : ℝ, SAP.QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W) :
    ∀ t, g t=g 0 := by
  apply qar_a5_sap_spectral_uncountable_rigidity L hL f g S hS
  intro x hx
  obtain ⟨hc,hp,hs⟩ := h x hx
  exact ⟨hc,hp,(SAP.hill_sap_positive_covariance_iff hL hc hp).mp hs⟩

theorem qar_a5_scalar_covariance_interval_rigidity (L : ℝ) (hL : 0<L) (f a : ℝ → ℝ)
    (ha : ∀ t, 0<a t) (l r : ℝ) (hlr : l<r)
    (h : ∀ x∈Set.Ioo l r, ∃ (hc : Continuous (fun t => f t+x*a t^2))
      (hp : Function.Periodic (fun t => f t+x*a t^2) L), ∀ E : ℝ, 0<E →
        let F := SAP.hillEnergyFrame (fun t => f t+x*a t^2) L hL hc hp E
        ∃ U V W : ℝ, SAP.QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W) :
    ∀ t, a t=a 0 := by
  apply qar_a5_scalar_interval_rigidity L hL f a ha l r hlr
  intro x hx
  obtain ⟨hc,hp,hs⟩ := h x hx
  exact ⟨hc,hp,(SAP.hill_sap_canonical_iff hL hc hp).mpr
    ((SAP.hill_sap_positive_covariance_iff hL hc hp).mp hs)⟩

/-- Affine families in a general real parameter vector space. -/
def qarA5SAPProfile (L : ℝ) (hL : 0<L) (q : ℝ → ℝ) : Prop :=
  ∃ (hc : Continuous q) (hp : Function.Periodic q L), SAP.HillSAPCanonicalPure hL hc hp

theorem qar_a5_sap_at_profile (L : ℝ) (hL : 0<L) (f g : ℝ → ℝ) (x : ℝ) :
    qarA5SAPAt L hL f g x ↔ qarA5SAPProfile L hL (fun t => f t+x*g t) := Iff.rfl

theorem qar_a5_linear_family_line {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ℝ → ℝ) (A : V →ₗ[ℝ] (ℝ → ℝ)) (u v : V) (x : ℝ) :
    (fun t => f t+A (u+x • v) t) = (fun t => (f t+A u t)+x*A v t) := by
  funext t
  rw [map_add,map_smul]
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]

theorem qar_a5_linear_family_direction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (A : V →ₗ[ℝ] (ℝ → ℝ)) (u v : V)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA5SAPProfile L hL (fun t => f t+A (u+x • v) t)) :
    ∀ t, A v t=A v 0 := by
  apply qar_a5_sap_uncountable_subset_rigidity L hL (fun t => f t+A u t) (A v) S hS
  intro x hx
  have hh := h x hx
  rw [qar_a5_linear_family_line f A u v x] at hh
  exact hh

/-- Interior rigidity: an open set of actual admissible profiles forces all
linear parameter directions to be constant functions of time. -/
theorem qar_a5_linear_family_open_rigidity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (A : V →ₗ[ℝ] (ℝ → ℝ))
    (U : Set V) (hU : IsOpen U) (u : V) (hu : u∈U)
    (h : ∀ p∈U, qarA5SAPProfile L hL (fun t => f t+A p t)) :
    ∀ v t, A v t=A v 0 := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU u hu
  intro v
  let δ := ε/(‖v‖+1)
  have hd : 0<δ := div_pos hε (by positivity)
  apply qar_a5_linear_family_direction L hL f A u v (Set.Ioo (-δ) δ)
    (qar_a5_interval_uncountable _ _ (by linarith))
  intro x hx
  have hx' : |x|<δ := abs_lt.mpr hx
  have hlt : δ*(‖v‖+1)=ε := by
    dsimp [δ]
    field_simp
  have hnorm : ‖x • v‖<ε := by
    rw [norm_smul,Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_right hx'.le (norm_nonneg v)
    nlinarith only [ha,hd,hlt]
  have hm : u+x • v∈Metric.ball u ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hnorm
  exact h _ (hball hm)

end AffineConsequencesA5


/-! A6. Period-independent SAP rigidity, spectral translation and tail
admissibility. All statements below retain the actual SAP spectral condition. -/
section VariablePeriodA6
open Set
open scoped BigOperators
set_option maxHeartbeats 4000000

def qarA6AnyPeriod (q : ℝ → ℝ) : Prop :=
  ∃ (L : ℝ) (hL : 0<L), qarA5SAPProfile L hL q

def qarA6AnyAt (f g : ℝ → ℝ) (x : ℝ) : Prop :=
  qarA6AnyPeriod (fun t => f t+x*g t)

theorem qar_a6_any_smooth (q : ℝ → ℝ) (h : qarA6AnyPeriod q) : SAP.HillSmooth q := by
  obtain ⟨L,hL,hc,hp,ha⟩ := h
  exact (SAP.hill_sap_main_integrability hL hc hp ha).2.1

theorem qar_a6_any_analytic (q : ℝ → ℝ) (h : qarA6AnyPeriod q) : ∀ t, AnalyticAt ℝ q t := by
  obtain ⟨L,hL,hc,hp,ha⟩ := h
  exact (SAP.hill_sap_main_integrability hL hc hp ha).1

theorem qar_a6_any_stationary (q : ℝ → ℝ) (h : qarA6AnyPeriod q) :
    ∃ n : ℕ, 0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue (fun s => -(q s:ℂ)) (ajStationary n c) t=0 := by
  obtain ⟨L,hL,hc,hp,ha⟩ := h
  exact qar_a4_sap_normalized_stationary L hL q hc hp ha

theorem qar_a6_any_at_stationary (f g : ℝ → ℝ) (x : ℝ) (h : qarA6AnyAt f g x) :
    ∃ n, qarA5StationaryAt (fun t => -(f t:ℂ)) (fun t => -(g t:ℂ)) n (x:ℂ) := by
  obtain ⟨L,hL,hc,hp,ha⟩ := h
  exact qar_a5_sap_stationary_at L hL f g x ⟨hc,hp,ha⟩

theorem qar_a6_any_two_smooth (f g : ℝ → ℝ) (x y : ℝ) (hne : x≠y)
    (hx : qarA6AnyAt f g x) (hy : qarA6AnyAt f g y) : SAP.HillSmooth f ∧ SAP.HillSmooth g := by
  have hsx := qar_a6_any_smooth _ hx
  have hsy := qar_a6_any_smooth _ hy
  have hg : SAP.HillSmooth g := by
    have h : SAP.HillSmooth (fun t => (x-y)⁻¹*((f t+x*g t)-(f t+y*g t))) :=
      contDiff_const.mul (hsx.sub hsy)
    have he : (fun t => (x-y)⁻¹*((f t+x*g t)-(f t+y*g t)))=g := by
      funext t
      field_simp [sub_ne_zero.mpr hne]; ring
    rwa [he] at h
  have hf : SAP.HillSmooth f := by
    have h : SAP.HillSmooth (fun t => f t+x*g t-x*g t) := hsx.sub (contDiff_const.mul hg)
    have he : (fun t => f t+x*g t-x*g t)=f := by funext t; ring
    rwa [he] at h
  exact ⟨hf,hg⟩

theorem qar_a6_any_countable_smooth (f g : ℝ → ℝ) (hf : SAP.HillSmooth f) (hg : SAP.HillSmooth g)
    (hn : ∃ s t, g s≠g t) : {x : ℝ | qarA6AnyAt f g x}.Countable := by
  have hfc : atSmooth (fun t => -(f t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hf).neg
  have hgc : atSmooth (fun t => -(g t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hg).neg
  have hgi := qar_a5_negcast_range_infinite g (qar_a5_real_range_infinite g hg.continuous hn)
  have hcount := qar_a5_stationary_parameters_countable _ _ hfc hgc hgi
  apply (hcount.image Complex.re).mono
  intro x hx
  exact ⟨(x:ℂ),qar_a6_any_at_stationary f g x hx,by simp⟩

theorem qar_a6_any_countable (f g : ℝ → ℝ) (hn : ∃ s t, g s≠g t) :
    {x : ℝ | qarA6AnyAt f g x}.Countable := by
  classical
  by_cases h : ∃ x y, x≠y ∧ qarA6AnyAt f g x ∧ qarA6AnyAt f g y
  · obtain ⟨x,y,hne,hx,hy⟩ := h
    obtain ⟨hf,hg⟩ := qar_a6_any_two_smooth f g x y hne hx hy
    exact qar_a6_any_countable_smooth f g hf hg hn
  · by_cases hne : ∃ x, qarA6AnyAt f g x
    · obtain ⟨x,hx⟩ := hne
      apply (Set.countable_singleton x).mono
      intro y hy
      change y=x
      by_contra hxy
      exact h ⟨y,x,hxy,hy,hx⟩
    · have he : {x : ℝ | qarA6AnyAt f g x}=∅ := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
        exact fun hx => hne ⟨x,hx⟩
      rw [he]
      exact Set.countable_empty

theorem qar_a6_any_uncountable_rigidity (f g : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6AnyAt f g x) : ∀ t, g t=g 0 := by
  intro t
  by_contra hn
  exact hS ((qar_a6_any_countable f g ⟨t,0,hn⟩).mono (fun x hx => h x hx))

theorem qar_a6_any_interval_rigidity (f g : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (h : ∀ x∈Set.Ioo a b, qarA6AnyAt f g x) : ∀ t, g t=g 0 :=
  qar_a6_any_uncountable_rigidity f g _ (qar_a5_interval_uncountable a b hab) h

theorem qar_a6_any_scalar_rigidity (f a : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6AnyAt f (fun t => a t^2) x) :
    ∀ t, a t=a 0 := by
  have hsq := qar_a6_any_uncountable_rigidity f (fun t => a t^2) S hS h
  intro t
  have hz : (a t-a 0)*(a t+a 0)=0 := by nlinarith [hsq t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos (ha t) (ha 0))))

theorem qar_a6_any_bounded_order_finite (f g : ℝ → ℝ) (hf : SAP.HillSmooth f) (hg : SAP.HillSmooth g)
    (hn : ∃ s t, g s≠g t) (N : ℕ) :
    {x : ℝ | ∃ n≤N, qarA5StationaryAt (fun t => -(f t:ℂ)) (fun t => -(g t:ℂ)) n (x:ℂ)}.Finite := by
  have hfc : atSmooth (fun t => -(f t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hf).neg
  have hgc : atSmooth (fun t => -(g t:ℂ)) := (Complex.ofRealCLM.contDiff.comp hg).neg
  have hgi := qar_a5_negcast_range_infinite g (qar_a5_real_range_infinite g hg.continuous hn)
  apply ((qar_a5_bounded_order_finite _ _ hfc hgc hgi N).image Complex.re).subset
  intro x hx
  exact ⟨(x:ℂ),hx,by simp⟩

/-- Energy translation is proved at the level of the actual differential
solutions, rather than by postulating invariance of a spectrum. -/
theorem qar_a6_solution_shift (q : ℝ → ℝ) (c E : ℝ) (u v : ℝ → ℝ) :
    SAP.HillSolution (fun t => q t+c) E u v ↔ SAP.HillSolution q (E+c) u v := by
  unfold SAP.HillSolution
  have he (t : ℝ) : E+(q t+c)=E+c+q t := by ring
  simp only [he]

theorem qar_a6_complex_solution_shift (q : ℝ → ℝ) (c E : ℝ) (u v : ℝ → ℂ) :
    SAP.HillComplexSolution (fun t => q t+c) E u v ↔ SAP.HillComplexSolution q (E+c) u v := by
  unfold SAP.HillComplexSolution
  simp only [qar_a6_solution_shift]

theorem qar_a6_bloch_shift (q : ℝ → ℝ) (c E L : ℝ) (m : ℂ) :
    SAP.HillBlochSolution (fun t => q t+c) E L m ↔ SAP.HillBlochSolution q (E+c) L m := by
  unfold SAP.HillBlochSolution
  simp only [qar_a6_complex_solution_shift]

theorem qar_a6_band_shift (q : ℝ → ℝ) (c E L : ℝ) :
    SAP.HillBlochBand (fun t => q t+c) L E ↔ SAP.HillBlochBand q L (E+c) := by
  unfold SAP.HillBlochBand
  simp only [qar_a6_bloch_shift]

theorem qar_a6_shift_periodic (q : ℝ → ℝ) (c L : ℝ) (hp : Function.Periodic q L) :
    Function.Periodic (fun t => q t+c) L := by
  intro t
  change q (t+L)+c=q t+c
  rw [hp t]

theorem qar_a6_shift_spectrum (q : ℝ → ℝ) (c E L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    E ∈ SAP.hillRealSpectrum (q := fun t => q t+c) (hq.add continuous_const) ↔ E+c ∈ SAP.hillRealSpectrum hq := by
  rw [SAP.hill_real_spectrum_iff_band
    (SAP.hillPeriodicFrame (fun t => q t+c) E L hL.ne' (hq.add continuous_const) (qar_a6_shift_periodic q c L hp))
    (hq.add continuous_const) (qar_a6_shift_periodic q c L hp) hL,
    SAP.hill_real_spectrum_iff_band (SAP.hillPeriodicFrame q (E+c) L hL.ne' hq hp) hq hp hL]
  exact qar_a6_band_shift q c E L

theorem qar_a6_shift_profile (q : ℝ → ℝ) (c L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    qarA5SAPProfile L hL (fun t => q t+c) ↔ Set.Ici c ⊆ SAP.hillRealSpectrum hq := by
  constructor
  · rintro ⟨hc,hp',ha⟩ E hE
    have hs := (SAP.hill_sap_canonical_iff hL hc hp').mp ha
    have he : E-c∈Set.Ici (0:ℝ) := sub_nonneg.mpr hE
    have hm := (qar_a6_shift_spectrum q c (E-c) L hL hq hp).mp (hs he)
    simpa using hm
  · intro hs
    refine ⟨hq.add continuous_const,qar_a6_shift_periodic q c L hp,?_⟩
    apply (SAP.hill_sap_canonical_iff hL _ _).mpr
    intro E hE
    apply (qar_a6_shift_spectrum q c E L hL hq hp).mpr
    apply hs
    change c≤E+c
    change 0≤E at hE
    linarith

theorem qar_a6_nonnegative_shift_admissible (q : ℝ → ℝ) (c : ℝ) (hc : 0≤c)
    (h : qarA6AnyPeriod q) : qarA6AnyPeriod (fun t => q t+c) := by
  obtain ⟨L,hL,hq,hp,ha⟩ := h
  refine ⟨L,hL,(qar_a6_shift_profile q c L hL hq hp).mpr ?_⟩
  intro E hE
  apply (SAP.hill_sap_canonical_iff hL hq hp).mp ha
  exact hc.trans hE

def qarA6Tail (q : ℝ → ℝ) : Prop := ∃ c : ℝ, qarA6AnyPeriod (fun t => q t+c)

theorem qar_a6_admissible_tail (q : ℝ → ℝ) (h : qarA6AnyPeriod q) : qarA6Tail q := by
  refine ⟨0,?_⟩
  simpa using h

theorem qar_a6_tail_shift_iff (q : ℝ → ℝ) (c : ℝ) :
    qarA6Tail (fun t => q t+c) ↔ qarA6Tail q := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨c+b,?_⟩
    simpa only [add_assoc] using hb
  · rintro ⟨b,hb⟩
    refine ⟨b-c,?_⟩
    have he : (fun t => q t+c+(b-c))=(fun t => q t+b) := by funext t; ring
    rw [he]
    exact hb

theorem qar_a6_tail_integer (q : ℝ → ℝ) (h : qarA6Tail q) :
    ∃ k : ℕ, qarA6AnyPeriod (fun t => q t+(k:ℝ)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt c
  have hh := qar_a6_nonnegative_shift_admissible (fun t => q t+c) ((k:ℝ)-c) (sub_nonneg.mpr hk.le) hc
  refine ⟨k,?_⟩
  have he : (fun t => q t+c+((k:ℝ)-c))=(fun t => q t+(k:ℝ)) := by funext t; ring
  rwa [he] at hh

theorem qar_a6_tail_spectral_iff (q : ℝ → ℝ) : qarA6Tail q ↔
    ∃ (L : ℝ) (_hL : 0<L) (hq : Continuous q) (_hp : Function.Periodic q L) (c : ℝ),
      Set.Ici c ⊆ SAP.hillRealSpectrum hq := by
  constructor
  · rintro ⟨c,L,hL,hq,hp,ha⟩
    have hq' : Continuous q := by
      have h := hq.sub (continuous_const : Continuous (fun _ : ℝ => c))
      have he : (fun t => q t+c-c)=q := by funext t; ring
      change Continuous (fun t => q t+c-c) at h
      rwa [he] at h
    have hp' : Function.Periodic q L := by
      intro t
      have h := hp t
      exact add_right_cancel h
    exact ⟨L,hL,hq',hp',c,(qar_a6_shift_profile q c L hL hq' hp').mp ⟨hq,hp,ha⟩⟩
  · rintro ⟨L,hL,hq,hp,c,hs⟩
    exact ⟨c,L,hL,(qar_a6_shift_profile q c L hL hq hp).mpr hs⟩

theorem qar_a6_tail_affine_countable (f g : ℝ → ℝ) (hn : ∃ s t, g s≠g t) :
    {x : ℝ | qarA6Tail (fun t => f t+x*g t)}.Countable := by
  apply (Set.countable_iUnion (fun k : ℕ => qar_a6_any_countable (fun t => f t+(k:ℝ)) g hn)).mono
  intro x hx
  obtain ⟨k,hk⟩ := qar_a6_tail_integer _ hx
  apply Set.mem_iUnion.mpr
  refine ⟨k,?_⟩
  have he : (fun t => f t+x*g t+(k:ℝ))=(fun t => f t+(k:ℝ)+x*g t) := by funext t; ring
  rw [he] at hk
  exact hk

theorem qar_a6_tail_affine_rigidity (f g : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => f t+x*g t)) : ∀ t, g t=g 0 := by
  intro t
  by_contra hn
  exact hS ((qar_a6_tail_affine_countable f g ⟨t,0,hn⟩).mono (fun x hx => h x hx))

/-- Arbitrary parameter-dependent constant offsets do not affect this
rigidity theorem. No smoothness of the offset function is required. -/
theorem qar_a6_affine_offset_rigidity (f g : ℝ → ℝ) (b : ℝ → ℝ) (S : Set ℝ)
    (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (fun t => f t+x*g t+b x)) :
    ∀ t, g t=g 0 := by
  apply qar_a6_tail_affine_rigidity f g S hS
  intro x hx
  exact (qar_a6_tail_shift_iff (fun t => f t+x*g t) (b x)).mp (h x hx)

end VariablePeriodA6

/-! A6. Polynomial parameter families of arbitrary finite degree. The
leading coefficient is treated by the same all-order rank argument as A5.
The independent polynomial-jet lemma is also reusable for rational and
other algebraic parametrizations. -/
section PolynomialFamiliesA6
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA6PolyJet (a : ℕ → ℝ → ℂ) : ℕ → ℕ → ℝ → Polynomial ℂ
  | 0, j, t => Polynomial.C (agActual (a 0) j t)
  | d+1, j, t => qarA6PolyJet a d j t + Polynomial.C (agActual (a (d+1)) j t)*Polynomial.X^(d+1)

noncomputable def qarA6PolyProfile (a : ℕ → ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0, _, t => a 0 t
  | d+1, x, t => qarA6PolyProfile a d x t+x^(d+1)*a (d+1) t

theorem qar_a6_poly_smooth (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i)) (d : ℕ) (x : ℂ) :
    atSmooth (qarA6PolyProfile a d x) := by
  induction d with
  | zero => exact h 0
  | succ d ih => exact ih.add (contDiff_const.mul (h (d+1)))

theorem qar_a6_poly_jet_degree (a : ℕ → ℝ → ℂ) (d j : ℕ) (t : ℝ) :
    (qarA6PolyJet a d j t).natDegree≤d := by
  induction d with
  | zero => simp [qarA6PolyJet]
  | succ d ih =>
    change (qarA6PolyJet a d j t+Polynomial.C (agActual (a (d+1)) j t)*Polynomial.X^(d+1)).natDegree≤d+1
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (ih.trans (by omega)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))

theorem qar_a6_poly_jet_top (a : ℕ → ℝ → ℂ) (d j : ℕ) (t : ℝ) :
    (qarA6PolyJet a d j t).coeff d=agActual (a d) j t := by
  cases d with
  | zero => simp [qarA6PolyJet]
  | succ d =>
    change (qarA6PolyJet a d j t+Polynomial.C (agActual (a (d+1)) j t)*Polynomial.X^(d+1)).coeff (d+1)=_
    rw [Polynomial.coeff_add,Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (qar_a6_poly_jet_degree a d j t) (by omega)),Polynomial.coeff_C_mul]
    simp

theorem qar_a6_poly_jet_eval (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i)) (d j : ℕ) (t : ℝ) (x : ℂ) :
    (qarA6PolyJet a d j t).eval x=agActual (qarA6PolyProfile a d x) j t := by
  induction d with
  | zero => simp [qarA6PolyJet,qarA6PolyProfile]
  | succ d ih =>
    change (qarA6PolyJet a d j t+Polynomial.C (agActual (a (d+1)) j t)*Polynomial.X^(d+1)).eval x =
      agActual (fun r => qarA6PolyProfile a d x r+x^(d+1)*a (d+1) r) j t
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,ih,
      qar_a4_affine_jets _ _ (qar_a6_poly_smooth a h d x) (h (d+1)) (x^(d+1)) j]
    ring

noncomputable def qarA6JetMon (J : ℕ → ℝ → Polynomial ℂ) (t : ℝ) : List ℕ → Polynomial ℂ
  | [] => 1
  | j::js => J j t*qarA6JetMon J t js

noncomputable def qarA6JetValue (J : ℕ → ℝ → Polynomial ℂ) (p : ajPoly) (t : ℝ) : Polynomial ℂ :=
  (p.map (fun x => Polynomial.C x.1*qarA6JetMon J t x.2)).sum

noncomputable def qarA6JetFlow (J : ℕ → ℝ → Polynomial ℂ) (j n : ℕ) (t : ℝ) : Polynomial ℂ :=
  qarA6JetValue J (aoIter j (ajGD n)) t

theorem qar_a6_jet_mon_eval (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (t : ℝ) (x : ℂ)
    (h : ∀ j r, (J j r).eval x=agActual V j r) (js : List ℕ) :
    (qarA6JetMon J t js).eval x=agActualMon V js t := by
  induction js with
  | nil => simp [qarA6JetMon,agActualMon]
  | cons j js ih => simp only [qarA6JetMon,Polynomial.eval_mul,h,ih,agActualMon]

theorem qar_a6_jet_value_eval (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (p : ajPoly) (t : ℝ) (x : ℂ)
    (h : ∀ j r, (J j r).eval x=agActual V j r) :
    (qarA6JetValue J p t).eval x=ajValue V p t := by
  induction p with
  | nil => simp [qarA6JetValue,ajValue]
  | cons a p ih =>
    change (Polynomial.C a.1*qarA6JetMon J t a.2+qarA6JetValue J p t).eval x=_
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,qar_a6_jet_mon_eval J V t x h,ih,aj_value_cons]

theorem qar_a6_jet_flow_eval (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (j n : ℕ) (t : ℝ) (x : ℂ)
    (h : ∀ j r, (J j r).eval x=agActual V j r) :
    (qarA6JetFlow J j n t).eval x=aoF V j n t :=
  qar_a6_jet_value_eval J V _ t x h

theorem qar_a6_jet_mon_degree (J : ℕ → ℝ → Polynomial ℂ) (d : ℕ)
    (hd : ∀ j t, (J j t).natDegree≤d) (t : ℝ) (js : List ℕ) :
    (qarA6JetMon J t js).natDegree≤d*js.length := by
  induction js with
  | nil => simp [qarA6JetMon]
  | cons j js ih =>
    change (J j t*qarA6JetMon J t js).natDegree≤d*(js.length+1)
    have h := Polynomial.natDegree_mul_le_of_le (hd j t) ih
    rw [Nat.mul_succ]
    exact h.trans (by omega)

theorem qar_a6_jet_mon_top (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (t : ℝ) (js : List ℕ) : (qarA6JetMon J t js).coeff (d*js.length)=agActualMon g js t := by
  induction js with
  | nil => simp [qarA6JetMon,agActualMon]
  | cons j js ih =>
    change (J j t*qarA6JetMon J t js).coeff (d*(js.length+1))=_
    rw [Nat.mul_succ,add_comm (d*js.length) d,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hd j t) (qar_a6_jet_mon_degree J d hd t js),ht,ih]
    rfl

theorem qar_a6_jet_value_degree (J : ℕ → ℝ → Polynomial ℂ) (d : ℕ) (hd : ∀ j t, (J j t).natDegree≤d)
    (p : ajPoly) (t : ℝ) (n : ℕ) (h : ∀ a∈p, a.2.length≤n) :
    (qarA6JetValue J p t).natDegree≤d*n := by
  induction p with
  | nil => simp [qarA6JetValue]
  | cons a p ih =>
    change (Polynomial.C a.1*qarA6JetMon J t a.2+qarA6JetValue J p t).natDegree≤d*n
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((qar_a6_jet_mon_degree J d hd t a.2).trans (Nat.mul_le_mul_left d (h a List.mem_cons_self)))
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem qar_a6_jet_value_top (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (p : ajPoly) (t : ℝ) (n : ℕ) (M : ℂ) (h : ∀ a∈p, a.2.length≤n)
    (hm : ∀ a∈p, a.2.length=n → agActualMon g a.2 t=M) :
    (qarA6JetValue J p t).coeff (d*n)=qarA4TopSum p n*M := by
  induction p with
  | nil => simp [qarA6JetValue,qarA4TopSum]
  | cons a p ih =>
    have hp := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb he => hm b (List.mem_cons_of_mem _ hb) he)
    change (Polynomial.C a.1*qarA6JetMon J t a.2+qarA6JetValue J p t).coeff (d*n)=
      ((if a.2.length=n then a.1 else 0)+qarA4TopSum p n)*M
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,hp]
    by_cases he : a.2.length=n
    · have hh := qar_a6_jet_mon_top J g d hd ht t a.2
      rw [he] at hh
      rw [hh,hm a List.mem_cons_self he,ite_eq_left he]
      ring
    · have hh : a.2.length<n := lt_of_le_of_ne (h a List.mem_cons_self) he
      have hlt : d*a.2.length<d*n := Nat.mul_lt_mul_of_pos_left hh hd0
      have hz := lt_of_le_of_lt (qar_a6_jet_mon_degree J d hd t a.2) hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hz,ite_eq_right he]
      ring

theorem qar_a6_jet_flow_degree (J : ℕ → ℝ → Polynomial ℂ) (d : ℕ) (hd : ∀ j t, (J j t).natDegree≤d)
    (j n : ℕ) (t : ℝ) : (qarA6JetFlow J j n t).natDegree≤d*n :=
  qar_a6_jet_value_degree J d hd _ t n (qar_a4_iter_length_bound j n)

theorem qar_a6_jet_flow_top0 (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (n : ℕ) (t : ℝ) : (qarA6JetFlow J 0 n t).coeff (d*n)=qarA4PureCoefficient n*(g t)^n := by
  change (qarA6JetValue J (ajGD n) t).coeff (d*n)=qarA4TopSum (ajGD n) n*(g t)^n
  apply qar_a6_jet_value_top J g d hd0 hd ht _ t n _ (qar_a4_iter_length_bound 0 n)
  intro a ha he
  have hs := (qar_a4_gd_grade n a ha).2
  have hz : a.2.sum=0 := by omega
  rw [qar_a4_zero_sum_mon g t a.2 hz,he]

theorem qar_a6_jet_flow_top1 (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (n : ℕ) (t : ℝ) :
    (qarA6JetFlow J 1 n t).coeff (d*n)=(n:ℂ)*qarA4PureCoefficient n*(g t)^(n-1)*agActual g 1 t := by
  change (qarA6JetValue J (ajDiff (ajGD n)) t).coeff (d*n)=_
  have h := qar_a6_jet_value_top J g d hd0 hd ht (ajDiff (ajGD n)) t n ((g t)^(n-1)*agActual g 1 t)
    (qar_a4_iter_length_bound 1 n) (by
      intro a ha he
      have hs := (qar_a4_iter_grade 1 n a ha).2
      have hz : a.2.sum=1 := by omega
      rw [qar_a4_one_sum_mon g t a.2 hz,he])
  rw [h,qar_a4_top_sum_diff]
  unfold qarA4PureCoefficient
  ring

noncomputable def qarA6JetColumn (J : ℕ → ℝ → Polynomial ℂ) (d n i : ℕ) (t : ℝ) : Polynomial ℂ :=
  Polynomial.X^(d*n-d*(i+1))*qarA6JetFlow J 1 (i+1) t

theorem qar_a6_jet_column_degree (J : ℕ → ℝ → Polynomial ℂ) (d : ℕ) (hd : ∀ j t, (J j t).natDegree≤d)
    (n i : ℕ) (hi : i<n) (t : ℝ) : (qarA6JetColumn J d n i t).natDegree≤d*n := by
  unfold qarA6JetColumn
  have hh : d*(i+1)≤d*n := Nat.mul_le_mul_left d (by omega)
  have h := Polynomial.natDegree_mul_le_of_le
    (show (Polynomial.X^(d*n-d*(i+1)) : Polynomial ℂ).natDegree≤d*n-d*(i+1) by simp)
    (qar_a6_jet_flow_degree J d hd 1 (i+1) t)
  exact h.trans (by omega)

theorem qar_a6_jet_column_top (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (n i : ℕ) (hi : i<n) (t : ℝ) : (qarA6JetColumn J d n i t).coeff (d*n)=qarA5Leading g i t := by
  have hh : d*(i+1)≤d*n := Nat.mul_le_mul_left d (by omega)
  have h := Polynomial.coeff_mul_add_eq_of_natDegree_le
    (show (Polynomial.X^(d*n-d*(i+1)) : Polynomial ℂ).natDegree≤d*n-d*(i+1) by simp)
    (qar_a6_jet_flow_degree J d hd 1 (i+1) t)
  rw [show d*n-d*(i+1)+d*(i+1)=d*n by omega] at h
  unfold qarA6JetColumn
  rw [h,qar_a6_jet_flow_top1 J g d hd0 hd ht]
  simp [qarA5Leading]

theorem qar_a6_jet_column_eval (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (d n i : ℕ) (t : ℝ) (x : ℂ)
    (h : ∀ j r, (J j r).eval x=agActual V j r) :
    (qarA6JetColumn J d n i t).eval x=x^(d*n-d*(i+1))*aoF V 1 (i+1) t := by
  simp [qarA6JetColumn,qar_a6_jet_flow_eval J V _ _ _ x h]

theorem qar_a6_jet_rank_certificate (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (hg : atSmooth g) (hi : (Set.range g).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (qarA6JetColumn J d n i t).eval x) n := by
  apply qar_a5_polynomial_rank_certificate _ n (d*n) (fun i h t => qar_a6_jet_column_degree J d hd n i h t)
  intro c hc i hi'
  apply qar_a5_leading_independent g hg hi n c _ i hi'
  intro t
  rw [← hc t]
  apply Finset.sum_congr rfl
  intro j hj
  change c j*qarA5Leading g j t=c j*(qarA6JetColumn J d n j t).coeff (d*n)
  rw [qar_a6_jet_column_top J g d hd0 hd ht n j (Finset.mem_range.mp hj) t]

theorem qar_a6_jet_flow_independent (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (d n : ℕ) (x : ℂ)
    (hx : x≠0) (he : ∀ j r, (J j r).eval x=agActual V j r)
    (h : qarA5Independent (fun i t => (qarA6JetColumn J d n i t).eval x) n) :
    qarA5Independent (fun i t => aoF V 1 (i+1) t) n := by
  intro c hc i hi
  let b : ℕ → ℂ := fun j => c j/x^(d*n-d*(j+1))
  have hh (t : ℝ) : ∑ j ∈ Finset.range n, b j*(qarA6JetColumn J d n j t).eval x=0 := by
    rw [← hc t]
    apply Finset.sum_congr rfl
    intro j _
    rw [qar_a6_jet_column_eval J V d n j t x he]
    unfold b
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  have hz := h b hh i hi
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hx)

/-- Universal algebraic certificate for any family whose jets are polynomial
in the coupling and whose top coefficients are the jets of one nonconstant
profile. No assumption about lower polynomial coefficients is needed. -/
theorem qar_a6_jet_stationary_certificate (J : ℕ → ℝ → Polynomial ℂ) (V : ℂ → ℝ → ℂ)
    (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (he : ∀ x j t, (J j t).eval x=agActual (V x) j t) (hg : atSmooth g) (hi : (Set.range g).Infinite)
    (n : ℕ) : ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, (0<n ∧ ∃ c : ℕ → ℂ,
      ∀ t, ajValue (V x) (ajStationary n c) t=0) → R.eval x=0 := by
  obtain ⟨P,hP,hcert⟩ := qar_a6_jet_rank_certificate J g d hd0 hd ht hg hi n
  refine ⟨Polynomial.X*P,mul_ne_zero Polynomial.X_ne_zero hP,?_⟩
  intro x hx
  by_contra hne
  have hp : x*P.eval x≠0 := by simpa using hne
  have hx0 : x≠0 := fun hz => hp (by rw [hz,zero_mul])
  have hp0 : P.eval x≠0 := fun hz => hp (by rw [hz,mul_zero])
  obtain ⟨hn,c,hc⟩ := hx
  exact qar_a5_stationary_relation _ n hn c hc
    (qar_a6_jet_flow_independent J (V x) d n x hx0 (he x) (hcert x hp0))

def qarA6PolyStationary (a : ℕ → ℝ → ℂ) (d n : ℕ) (x : ℂ) : Prop :=
  0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue (qarA6PolyProfile a d x) (ajStationary n c) t=0

theorem qar_a6_poly_stationary_certificate (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, qarA6PolyStationary a d n x → R.eval x=0 :=
  qar_a6_jet_stationary_certificate (qarA6PolyJet a d) (qarA6PolyProfile a d) (a d) d hd
    (qar_a6_poly_jet_degree a d) (qar_a6_poly_jet_top a d)
    (fun x j t => qar_a6_poly_jet_eval a h d j t x) (h d) hi n

theorem qar_a6_poly_stationary_finite (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (n : ℕ) :
    {x : ℂ | qarA6PolyStationary a d n x}.Finite := by
  obtain ⟨R,hR,hcert⟩ := qar_a6_poly_stationary_certificate a h d hd hi n
  exact (qar_a5_polynomial_root_finite R hR).subset hcert

theorem qar_a6_poly_stationary_countable (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) :
    {x : ℂ | ∃ n, qarA6PolyStationary a d n x}.Countable := by
  have he : {x : ℂ | ∃ n, qarA6PolyStationary a d n x}=⋃ n : ℕ, {x : ℂ | qarA6PolyStationary a d n x} := by ext x; simp
  rw [he]
  exact Set.countable_iUnion (fun n => (qar_a6_poly_stationary_finite a h d hd hi n).countable)

end PolynomialFamiliesA6

/-! A6. Real polynomial profiles, coefficient recovery from admissible samples,
and complete rigidity modulo arbitrary time-independent offsets. -/
section PolynomialSAP_A6
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA6RealPolynomial (a : ℕ → ℝ → ℝ) : ℕ → ℝ → Polynomial ℝ
  | 0, t => Polynomial.C (a 0 t)
  | d+1, t => qarA6RealPolynomial a d t+Polynomial.C (a (d+1) t)*Polynomial.X^(d+1)

def qarA6RealProfile (a : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, t => a 0 t
  | d+1, x, t => qarA6RealProfile a d x t+x^(d+1)*a (d+1) t

theorem qar_a6_real_poly_eval (a : ℕ → ℝ → ℝ) (d : ℕ) (x t : ℝ) :
    (qarA6RealPolynomial a d t).eval x=qarA6RealProfile a d x t := by
  induction d with
  | zero => simp [qarA6RealPolynomial,qarA6RealProfile]
  | succ d ih => simp only [qarA6RealPolynomial,qarA6RealProfile,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,ih]; ring

theorem qar_a6_real_poly_degree (a : ℕ → ℝ → ℝ) (d : ℕ) (t : ℝ) :
    (qarA6RealPolynomial a d t).natDegree≤d := by
  induction d with
  | zero => simp [qarA6RealPolynomial]
  | succ d ih =>
    change (qarA6RealPolynomial a d t+Polynomial.C (a (d+1) t)*Polynomial.X^(d+1)).natDegree≤d+1
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (ih.trans (by omega)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))

theorem qar_a6_real_poly_coeff (a : ℕ → ℝ → ℝ) (d k : ℕ) (hk : k≤d) (t : ℝ) :
    (qarA6RealPolynomial a d t).coeff k=a k t := by
  induction d with
  | zero =>
    have he : k=0 := by omega
    subst k
    simp [qarA6RealPolynomial]
  | succ d ih =>
    change (qarA6RealPolynomial a d t+Polynomial.C (a (d+1) t)*Polynomial.X^(d+1)).coeff k=_
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
    by_cases he : k=d+1
    · subst k
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qar_a6_real_poly_degree a d t) (by omega))]
      simp
    · have hkd : k≤d := by omega
      rw [ih hkd]
      simp [Polynomial.coeff_X_pow,he]

theorem qar_a6_real_profile_negcast (a : ℕ → ℝ → ℝ) (d : ℕ) (x : ℝ) :
    qarA6PolyProfile (fun i t => -(a i t:ℂ)) d (x:ℂ)=fun t => -(qarA6RealProfile a d x t:ℂ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext t
    change qarA6PolyProfile (fun i t => -(a i t:ℂ)) d (x:ℂ) t+(x:ℂ)^(d+1)*(-(a (d+1) t:ℂ)) =
      -((qarA6RealProfile a d x t+x^(d+1)*a (d+1) t:ℝ):ℂ)
    rw [ih]
    push_cast
    ring

theorem qar_a6_real_profile_sum (a : ℕ → ℝ → ℝ) (d : ℕ) (x t : ℝ) :
    qarA6RealProfile a d x t=∑ i ∈ Finset.range (d+1), x^i*a i t := by
  induction d with
  | zero => simp [qarA6RealProfile]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    change qarA6RealProfile a d x t+x^(d+1)*a (d+1) t=_
    rw [ih]

theorem qar_a6_real_profile_base_shift (a : ℕ → ℝ → ℝ) (b : ℝ) (d : ℕ) (x : ℝ) :
    qarA6RealProfile (fun i t => if i=0 then a i t+b else a i t) d x=
      fun t => qarA6RealProfile a d x t+b := by
  induction d with
  | zero => funext t; simp [qarA6RealProfile]
  | succ d ih =>
    funext t
    change qarA6RealProfile (fun i t => if i=0 then a i t+b else a i t) d x t+
      x^(d+1)*(if d+1=0 then a (d+1) t+b else a (d+1) t)=_
    rw [ih]
    simp [qarA6RealProfile]; ring

theorem qar_a6_tail_smooth (q : ℝ → ℝ) (h : qarA6Tail q) : SAP.HillSmooth q := by
  obtain ⟨c,hc⟩ := h
  have hs := qar_a6_any_smooth _ hc
  have hh := hs.sub (contDiff_const : SAP.HillSmooth (fun _ : ℝ => c))
  have he : (fun t => q t+c-c)=q := by funext t; ring
  rwa [he] at hh

theorem qar_a6_sample_nodes (S : Set ℝ) (hS : S.Infinite) (d : ℕ) :
    ∃ v : Fin (d+1) → ℝ, Function.Injective v ∧ ∀ i, v i∈S := by
  let : Infinite ↥S := Set.infinite_coe_iff.mpr hS
  let e := Infinite.natEmbedding ↥S
  refine ⟨fun i => (e i.val).val,?_,fun i => (e i.val).property⟩
  intro i j hij
  apply Fin.ext
  exact e.injective (Subtype.ext hij)

theorem qar_a6_real_poly_sample_smooth (a : ℕ → ℝ → ℝ) (d : ℕ)
    (v : Fin (d+1) → ℝ) (hv : Function.Injective v)
    (h : ∀ i, SAP.HillSmooth (qarA6RealProfile a d (v i))) (k : ℕ) (hk : k≤d) : SAP.HillSmooth (a k) := by
  have he : a k = (fun t => ∑ i : Fin (d+1), qarA6RealProfile a d (v i) t *
      (Lagrange.basis Finset.univ v i).coeff k) := by
    funext t
    rw [← qar_a6_real_poly_coeff a d k hk t]
    have hh := (congrArg (fun p : Polynomial ℝ => p.coeff k)
      (SAP.hill_interpolation_reproduces v hv (qarA6RealPolynomial a d t) (qar_a6_real_poly_degree a d t))).trans
      (SAP.hill_interpolation_coeff_formula v _ k)
    simpa only [qar_a6_real_poly_eval] using hh
  rw [he]
  exact ContDiff.sum (fun i _ => (h i).mul contDiff_const)

theorem qar_a6_real_poly_tail_samples_smooth (a : ℕ → ℝ → ℝ) (d : ℕ) (S : Set ℝ) (hS : S.Infinite)
    (h : ∀ x∈S, qarA6Tail (qarA6RealProfile a d x)) (k : ℕ) (hk : k≤d) : SAP.HillSmooth (a k) := by
  obtain ⟨v,hv,hmem⟩ := qar_a6_sample_nodes S hS d
  exact qar_a6_real_poly_sample_smooth a d v hv (fun i => qar_a6_tail_smooth _ (h _ (hmem i))) k hk

theorem qar_a6_poly_profile_truncate (a : ℕ → ℝ → ℂ) (d : ℕ) (x : ℂ)
    (b : ℕ → ℝ → ℂ) (h : ∀ i≤d, a i=b i) : qarA6PolyProfile a d x=qarA6PolyProfile b d x := by
  induction d with
  | zero => exact h 0 (by omega)
  | succ d ih =>
    funext t
    change qarA6PolyProfile a d x t+x^(d+1)*a (d+1) t=qarA6PolyProfile b d x t+x^(d+1)*b (d+1) t
    rw [ih (fun i hi => h i (by omega)),h (d+1) (by omega)]

theorem qar_a6_real_poly_stationary_at (a : ℕ → ℝ → ℝ) (d : ℕ) (x : ℝ)
    (h : qarA6AnyPeriod (qarA6RealProfile a d x)) :
    ∃ n, qarA6PolyStationary (fun i t => -(a i t:ℂ)) d n (x:ℂ) := by
  obtain ⟨n,hn,c,hc⟩ := qar_a6_any_stationary _ h
  refine ⟨n,hn,c,?_⟩
  rw [qar_a6_real_profile_negcast]
  exact hc

theorem qar_a6_real_poly_countable_smooth (a : ℕ → ℝ → ℝ) (d : ℕ) (hd : 0<d)
    (h : ∀ i≤d, SAP.HillSmooth (a i)) (hn : ∃ s t, a d s≠a d t) :
    {x : ℝ | qarA6AnyPeriod (qarA6RealProfile a d x)}.Countable := by
  let b : ℕ → ℝ → ℂ := fun i => if i≤d then (fun t => -(a i t:ℂ)) else fun _ => 0
  have hb : ∀ i, atSmooth (b i) := by
    intro i
    by_cases hi : i≤d
    · simpa [b,hi] using (Complex.ofRealCLM.contDiff.comp (h i hi)).neg
    · simp only [b,ite_eq_right hi]
      exact contDiff_const
  have hbd : b d=(fun t => -(a d t:ℂ)) := by simp [b]
  have hi : (Set.range (b d)).Infinite := by
    rw [hbd]
    exact qar_a5_negcast_range_infinite _ (qar_a5_real_range_infinite _ (h d (by omega)).continuous hn)
  have hc := qar_a6_poly_stationary_countable b hb d hd hi
  apply (hc.image Complex.re).mono
  intro x hx
  obtain ⟨n,h0,c,hc'⟩ := qar_a6_real_poly_stationary_at a d x hx
  refine ⟨(x:ℂ),⟨n,h0,c,?_⟩,by simp⟩
  have he : qarA6PolyProfile b d (x:ℂ)=qarA6PolyProfile (fun i t => -(a i t:ℂ)) d (x:ℂ) :=
    qar_a6_poly_profile_truncate b d _ _ (fun i hi => by simp [b,hi])
  rw [he]
  exact hc'

theorem qar_a6_real_poly_tail_countable_smooth (a : ℕ → ℝ → ℝ) (d : ℕ) (hd : 0<d)
    (h : ∀ i≤d, SAP.HillSmooth (a i)) (hn : ∃ s t, a d s≠a d t) :
    {x : ℝ | qarA6Tail (qarA6RealProfile a d x)}.Countable := by
  have hc (k : ℕ) : {x : ℝ | qarA6AnyPeriod
      (qarA6RealProfile (fun i t => if i=0 then a i t+(k:ℝ) else a i t) d x)}.Countable := by
    apply qar_a6_real_poly_countable_smooth _ d hd
    · intro i hi
      by_cases hz : i=0
      · simpa only [hz, ite_true] using SAP.hill_smooth_add (h i hi) (SAP.hill_smooth_const (k:ℝ))
      · simpa [hz] using h i hi
    · simpa [ne_of_gt hd] using hn
  apply (Set.countable_iUnion hc).mono
  intro x hx
  obtain ⟨k,hk⟩ := qar_a6_tail_integer _ hx
  apply Set.mem_iUnion.mpr
  refine ⟨k,?_⟩
  change qarA6AnyPeriod (qarA6RealProfile (fun i t => if i=0 then a i t+(k:ℝ) else a i t) d x)
  rw [qar_a6_real_profile_base_shift]
  exact hk

/-- Leading profile rigidity for arbitrary finite polynomial degree. No
smoothness assumption is imposed on the input coefficients. -/
theorem qar_a6_real_poly_top_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (hd : 0<d)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (qarA6RealProfile a d x)) :
    ∀ t, a d t=a d 0 := by
  have hi : S.Infinite := fun hf => hS hf.countable
  have hs := qar_a6_real_poly_tail_samples_smooth a d S hi h
  intro t
  by_contra hn
  exact hS ((qar_a6_real_poly_tail_countable_smooth a d hd hs ⟨t,0,hn⟩).mono (fun x hx => h x hx))

/-- Every positive-degree time coefficient is constant. Constant highest
coefficients are removed by exact energy translation, not by assuming that
subtracting a constant preserves SAP at the original spectral threshold. -/
theorem qar_a6_real_poly_all_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 := by
  induction d with
  | zero => intro k hk hkd; omega
  | succ d ih =>
    have htop := qar_a6_real_poly_top_rigidity a (d+1) (by omega) S hS h
    have hlow : ∀ x∈S, qarA6Tail (qarA6RealProfile a d x) := by
      intro x hx
      have he : qarA6RealProfile a (d+1) x=fun t => qarA6RealProfile a d x t+x^(d+1)*a (d+1) 0 := by
        funext t
        change qarA6RealProfile a d x t+x^(d+1)*a (d+1) t=_
        rw [htop t]
      have hh := h x hx
      rw [he] at hh
      exact (qar_a6_tail_shift_iff _ _).mp hh
    intro k hk hkd t
    by_cases he : k=d+1
    · subst k; exact htop t
    · exact ih hlow k hk (by omega) t

theorem qar_a6_real_poly_actual_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6AnyPeriod (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_real_poly_all_rigidity a d S hS (fun x hx => qar_a6_admissible_tail _ (h x hx))

theorem qar_a6_real_poly_interval_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (l r : ℝ) (hlr : l<r)
    (h : ∀ x∈Set.Ioo l r, qarA6AnyPeriod (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_real_poly_actual_rigidity a d _ (qar_a5_interval_uncountable l r hlr) h

theorem qar_a6_real_poly_offset_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (b : ℝ → ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6AnyPeriod (fun t => qarA6RealProfile a d x t+b x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 := by
  apply qar_a6_real_poly_all_rigidity a d S hS
  intro x hx
  exact (qar_a6_tail_shift_iff _ _).mp (qar_a6_admissible_tail _ (h x hx))

theorem qar_a6_real_poly_profile_difference (a : ℕ → ℝ → ℝ) (d : ℕ)
    (h : ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0) (x t : ℝ) :
    qarA6RealProfile a d x t-qarA6RealProfile a d x 0=a 0 t-a 0 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hh := ih (fun k hk hkd => h k hk (by omega))
    simp only [qarA6RealProfile]
    rw [h (d+1) (by omega) (by omega) t]
    linarith

theorem qar_a6_real_poly_shape_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (S : Set ℝ)
    (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (qarA6RealProfile a d x)) (x t : ℝ) :
    qarA6RealProfile a d x t-qarA6RealProfile a d x 0=a 0 t-a 0 0 :=
  qar_a6_real_poly_profile_difference a d (qar_a6_real_poly_all_rigidity a d S hS h) x t

end PolynomialSAP_A6

/-! A6. Quantitative rank certificates. The bound reflects fraction-free
elimination, not a claimed optimal estimate. -/
section QuantitativeA6
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

def qarA6RankBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, d => qarA6RankBound n (d+d)+d

theorem qar_a6_rank_bound_formula (n d : ℕ) : qarA6RankBound n d = d*(2^n-1) := by
  induction n generalizing d with
  | zero => simp [qarA6RankBound]
  | succ n ih =>
    rw [qarA6RankBound,ih,pow_succ]
    have hp0 : 0<(2:ℕ)^n := by positivity
    have hp : 1≤2^n := by omega
    have he : 2^n*2-1=(2^n-1)+(2^n-1)+1 := by omega
    rw [he]
    ring

theorem qar_a6_rank_certificate_degree (P : ℕ → ℝ → Polynomial ℂ) (n d : ℕ)
    (hd : ∀ i<n, ∀ t, (P i t).natDegree≤d)
    (hi : qarA5Independent (fun i t => (P i t).coeff d) n) :
    ∃ R : Polynomial ℂ, R≠0 ∧ R.natDegree≤qarA6RankBound n d ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (P i t).eval x) n := by
  induction n generalizing P d with
  | zero => exact ⟨1,one_ne_zero,by simp [qarA6RankBound],fun _ _ => qar_a5_independent_zero _⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := qar_a5_independent_pivot _ n hi
    let Q := qarA5Eliminate P n s
    have hQd : ∀ i<n, ∀ t, (Q i t).natDegree≤d+d :=
      fun i h t => qar_a5_eliminate_degree P n d s hd i h t
    have hQi : qarA5Independent (fun i t => (Q i t).coeff (d+d)) n := by
      intro c hc i h
      apply qar_a5_independent_elimination (fun j t => (P j t).coeff d) n s hi hs c _ i h
      intro t
      rw [← hc t]
      apply Finset.sum_congr rfl
      intro j hj
      change c j * ((P n s).coeff d * (P j t).coeff d - (P j s).coeff d * (P n t).coeff d) =
        c j * (qarA5Eliminate P n s j t).coeff (d+d)
      rw [qar_a5_eliminate_top P n d s hd j (Finset.mem_range.mp hj) t]
    obtain ⟨R,hR,hRd,hcert⟩ := ih Q (d+d) hQd hQi
    have hp : P n s≠0 := by
      intro hz
      apply hs
      simp [hz]
    refine ⟨R*P n s,mul_ne_zero hR hp,?_,?_⟩
    · exact (Polynomial.natDegree_mul_le_of_le hRd (hd n (by omega) s)).trans (by simp [qarA6RankBound])
    · intro x hx c hc i hi'
      have hprod : R.eval x*(P n s).eval x≠0 := by simpa only [Polynomial.eval_mul] using hx
      have hr : R.eval x≠0 := fun hz => hprod (by rw [hz,zero_mul])
      have hp' : (P n s).eval x≠0 := fun hz => hprod (by rw [hz,mul_zero])
      have hel := qar_a5_eliminate_relation (fun j t => (P j t).eval x) n s c hc
      have hQrel : ∀ t, ∑ j ∈ Finset.range n, c j*(Q j t).eval x=0 := by
        intro t
        rw [← hel t]
        apply Finset.sum_congr rfl
        intro j _
        change c j*(qarA5Eliminate P n s j t).eval x = _
        rw [qar_a5_eliminate_eval]
      have hzero := hcert x hr c hQrel
      by_cases hlt : i<n
      · exact hzero i hlt
      · have he : i=n := by omega
        subst i
        have hlast := hc s
        rw [Finset.sum_range_succ] at hlast
        have hsum : ∑ j ∈ Finset.range n, c j*(P j s).eval x=0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hzero j (Finset.mem_range.mp hj),zero_mul]
        rw [hsum,zero_add] at hlast
        exact (mul_eq_zero.mp hlast).resolve_right hp'

theorem qar_a6_jet_rank_certificate_degree (J : ℕ → ℝ → Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (hg : atSmooth g) (hi : (Set.range g).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ R.natDegree≤qarA6RankBound n (d*n) ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (qarA6JetColumn J d n i t).eval x) n := by
  apply qar_a6_rank_certificate_degree _ n (d*n) (fun i h t => qar_a6_jet_column_degree J d hd n i h t)
  intro c hc i hi'
  apply qar_a5_leading_independent g hg hi n c _ i hi'
  intro t
  rw [← hc t]
  apply Finset.sum_congr rfl
  intro j hj
  change c j*qarA5Leading g j t=c j*(qarA6JetColumn J d n j t).coeff (d*n)
  rw [qar_a6_jet_column_top J g d hd0 hd ht n j (Finset.mem_range.mp hj) t]

theorem qar_a6_jet_stationary_certificate_degree (J : ℕ → ℝ → Polynomial ℂ) (V : ℂ → ℝ → ℂ)
    (g : ℝ → ℂ) (d : ℕ) (hd0 : 0<d)
    (hd : ∀ j t, (J j t).natDegree≤d) (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (he : ∀ x j t, (J j t).eval x=agActual (V x) j t) (hg : atSmooth g) (hi : (Set.range g).Infinite)
    (n : ℕ) : ∃ R : Polynomial ℂ, R≠0 ∧ R.natDegree≤1+qarA6RankBound n (d*n) ∧
      ∀ x, (0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue (V x) (ajStationary n c) t=0) → R.eval x=0 := by
  obtain ⟨P,hP,hPd,hcert⟩ := qar_a6_jet_rank_certificate_degree J g d hd0 hd ht hg hi n
  refine ⟨Polynomial.X*P,mul_ne_zero Polynomial.X_ne_zero hP,?_,?_⟩
  · exact Polynomial.natDegree_mul_le_of_le (by simp) hPd
  · intro x hx
    by_contra hne
    have hp : x*P.eval x≠0 := by simpa using hne
    have hx0 : x≠0 := fun hz => hp (by rw [hz,zero_mul])
    have hp0 : P.eval x≠0 := fun hz => hp (by rw [hz,mul_zero])
    obtain ⟨hn,c,hc⟩ := hx
    exact qar_a5_stationary_relation _ n hn c hc
      (qar_a6_jet_flow_independent J (V x) d n x hx0 (he x) (hcert x hp0))

theorem qar_a6_poly_stationary_degree (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ R.natDegree≤1+d*n*(2^n-1) ∧ ∀ x, qarA6PolyStationary a d n x → R.eval x=0 := by
  obtain ⟨R,hR,hdeg,hcert⟩ := qar_a6_jet_stationary_certificate_degree (qarA6PolyJet a d) (qarA6PolyProfile a d) (a d) d hd
    (qar_a6_poly_jet_degree a d) (qar_a6_poly_jet_top a d)
    (fun x j t => qar_a6_poly_jet_eval a h d j t x) (h d) hi n
  rw [qar_a6_rank_bound_formula] at hdeg
  exact ⟨R,hR,hdeg,hcert⟩

theorem qar_a6_root_cover (P : Polynomial ℂ) (hP : P≠0) :
    ∃ F : Finset ℂ, F.card≤P.natDegree ∧ ∀ x, P.eval x=0 → x∈F := by
  classical
  refine ⟨P.roots.toFinset,(Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P),?_⟩
  intro x hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hx)

theorem qar_a6_poly_order_card_bound (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (n : ℕ) :
    ∃ F : Finset ℂ, F.card≤1+d*n*(2^n-1) ∧ ∀ x, qarA6PolyStationary a d n x → x∈F := by
  obtain ⟨P,hP,hdeg,hcert⟩ := qar_a6_poly_stationary_degree a h d hd hi n
  obtain ⟨F,hF,hcover⟩ := qar_a6_root_cover P hP
  exact ⟨F,hF.trans hdeg,fun x hx => hcover x (hcert x hx)⟩

theorem qar_a6_poly_order_sample_bound (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (n : ℕ)
    (F : Finset ℂ) (hF : ∀ x∈F, qarA6PolyStationary a d n x) : F.card≤1+d*n*(2^n-1) := by
  obtain ⟨G,hG,hcov⟩ := qar_a6_poly_order_card_bound a h d hd hi n
  exact (Finset.card_le_card (fun x hx => hcov x (hF x hx))).trans hG

def qarA6OrderBudget (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | N+1 => qarA6OrderBudget d N+(1+d*(N+1)*(2^(N+1)-1))

theorem qar_a6_poly_bounded_order_cover (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (N : ℕ) :
    ∃ F : Finset ℂ, F.card≤qarA6OrderBudget d N ∧ ∀ x n, n≤N → qarA6PolyStationary a d n x → x∈F := by
  classical
  induction N with
  | zero =>
    refine ⟨∅,by simp [qarA6OrderBudget],?_⟩
    intro x n hn hx
    have hp := hx.1
    omega
  | succ N ih =>
    obtain ⟨F,hF,hcov⟩ := ih
    obtain ⟨G,hG,hGc⟩ := qar_a6_poly_order_card_bound a h d hd hi (N+1)
    refine ⟨F∪G,?_,?_⟩
    · exact (Finset.card_union_le F G).trans (by simpa [qarA6OrderBudget] using Nat.add_le_add hF hG)
    · intro x n hn hx
      apply Finset.mem_union.mpr
      by_cases hle : n≤N
      · exact Or.inl (hcov x n hle hx)
      · have he : n=N+1 := by omega
        subst n
        exact Or.inr (hGc x hx)

theorem qar_a6_poly_bounded_order_sample_bound (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i))
    (d : ℕ) (hd : 0<d) (hi : (Set.range (a d)).Infinite) (N : ℕ)
    (F : Finset ℂ) (hF : ∀ x∈F, ∃ n≤N, qarA6PolyStationary a d n x) :
    F.card≤qarA6OrderBudget d N := by
  obtain ⟨G,hG,hcov⟩ := qar_a6_poly_bounded_order_cover a h d hd hi N
  apply (Finset.card_le_card ?_).trans hG
  intro x hx
  obtain ⟨n,hn,hs⟩ := hF x hx
  exact hcov x n hn hs

end QuantitativeA6

/-! A6. Reparametrizations, generalized covariance input and geometric
applications. These theorems do not identify scalar Hill covariance with a
full spacetime Hadamard state. -/
section GeneralConsequencesA6
open Set MeasureTheory Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

theorem qar_a6_poly_nonconstant_countable (a : ℕ → ℝ → ℝ) (d : ℕ)
    (hn : ∃ k, 0<k ∧ k≤d ∧ ∃ t, a k t≠a k 0) :
    {x : ℝ | qarA6Tail (qarA6RealProfile a d x)}.Countable := by
  by_contra h
  obtain ⟨k,hk,hkd,t,ht⟩ := hn
  exact ht (qar_a6_real_poly_all_rigidity a d _ h (fun _ hx => hx) k hk hkd t)

theorem qar_a6_poly_nonconstant_actual_countable (a : ℕ → ℝ → ℝ) (d : ℕ)
    (hn : ∃ k, 0<k ∧ k≤d ∧ ∃ t, a k t≠a k 0) :
    {x : ℝ | qarA6AnyPeriod (qarA6RealProfile a d x)}.Countable :=
  (qar_a6_poly_nonconstant_countable a d hn).mono (fun _ hx => qar_a6_admissible_tail _ hx)

theorem qar_a6_countable_preimage_fibers {α β : Type*} (F : α → β) (S : Set β) (hS : S.Countable)
    (hF : ∀ y, {x : α | F x=y}.Countable) : (F ⁻¹' S).Countable := by
  have h : (⋃ y ∈ S, {x : α | F x=y}).Countable := hS.biUnion (fun y _ => hF y)
  apply h.mono
  intro x hx
  exact Set.mem_iUnion.mpr ⟨F x,Set.mem_iUnion.mpr ⟨hx,rfl⟩⟩

theorem qar_a6_affine_reparam_countable (f g : ℝ → ℝ) (F b : ℝ → ℝ)
    (hF : ∀ y, {x : ℝ | F x=y}.Countable) (hn : ∃ s t, g s≠g t) :
    {x : ℝ | qarA6Tail (fun t => f t+F x*g t+b x)}.Countable := by
  apply (qar_a6_countable_preimage_fibers F _ (qar_a6_tail_affine_countable f g hn) hF).mono
  intro x hx
  exact (qar_a6_tail_shift_iff (fun t => f t+F x*g t) (b x)).mp hx

theorem qar_a6_affine_reparam_rigidity (f g : ℝ → ℝ) (F b : ℝ → ℝ)
    (hF : ∀ y, {x : ℝ | F x=y}.Countable) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => f t+F x*g t+b x)) : ∀ t, g t=g 0 := by
  intro t
  by_contra hn
  exact hS ((qar_a6_affine_reparam_countable f g F b hF ⟨t,0,hn⟩).mono (fun x hx => h x hx))

theorem qar_a6_poly_reparam_countable (a : ℕ → ℝ → ℝ) (d : ℕ) (F b : ℝ → ℝ)
    (hF : ∀ y, {x : ℝ | F x=y}.Countable) (hn : ∃ k, 0<k ∧ k≤d ∧ ∃ t, a k t≠a k 0) :
    {x : ℝ | qarA6Tail (fun t => qarA6RealProfile a d (F x) t+b x)}.Countable := by
  apply (qar_a6_countable_preimage_fibers F _ (qar_a6_poly_nonconstant_countable a d hn) hF).mono
  intro x hx
  exact (qar_a6_tail_shift_iff (qarA6RealProfile a d (F x)) (b x)).mp hx

theorem qar_a6_poly_reparam_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (F b : ℝ → ℝ)
    (hF : ∀ y, {x : ℝ | F x=y}.Countable) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => qarA6RealProfile a d (F x) t+b x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 := by
  intro k hk hkd t
  by_contra hn
  exact hS ((qar_a6_poly_reparam_countable a d F b hF ⟨k,hk,hkd,t,hn⟩).mono (fun x hx => h x hx))

theorem qar_a6_real_polynomial_fibers (P : Polynomial ℝ) (hP : 0<P.natDegree) (y : ℝ) :
    {x : ℝ | P.eval x=y}.Finite := by
  have hne : P≠Polynomial.C y := by
    intro he
    rw [he] at hP
    simp at hP
  have he : {x : ℝ | P.eval x=y}=P.eval ⁻¹' {y} := by ext x; rfl
  rw [he,Polynomial.preimage_eval_singleton hne]
  exact Polynomial.rootSet_finite _ _

theorem qar_a6_real_polynomial_reparam_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (P : Polynomial ℝ)
    (hP : 0<P.natDegree) (b : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => qarA6RealProfile a d (P.eval x) t+b x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_poly_reparam_rigidity a d P.eval b (fun y => (qar_a6_real_polynomial_fibers P hP y).countable) S hS h

/-- Almost-everywhere energy covariance is sufficient, by the SAP
continuity argument. This is not a spacetime microlocal condition. -/
def qarA6AECovariance (q : ℝ → ℝ) : Prop :=
  ∃ (L : ℝ) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L),
    ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      let F := SAP.hillPeriodicFrame q E L hL.ne' hq hp
      ∃ U V W : ℝ, SAP.QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W

theorem qar_a6_ae_covariance_iff (q : ℝ → ℝ) : qarA6AECovariance q ↔ qarA6AnyPeriod q := by
  constructor
  · rintro ⟨L,hL,hq,hp,hcov⟩
    exact ⟨L,hL,hq,hp,(SAP.hill_sap_canonical_iff hL hq hp).mpr
      (SAP.hill_covariance_forces_real_spectral_halfline q L hL hq hp hcov)⟩
  · rintro ⟨L,hL,hq,hp,ha⟩
    refine ⟨L,hL,hq,hp,Filter.Eventually.of_forall ?_⟩
    intro E hE
    have h := (SAP.hill_sap_positive_covariance_iff hL hq hp).mpr
      ((SAP.hill_sap_canonical_iff hL hq hp).mp ha) E hE
    exact h

theorem qar_a6_ae_covariance_affine_rigidity (f g : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6AECovariance (fun t => f t+x*g t)) : ∀ t, g t=g 0 :=
  qar_a6_any_uncountable_rigidity f g S hS (fun x hx => (qar_a6_ae_covariance_iff _).mp (h x hx))

theorem qar_a6_ae_covariance_poly_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6AECovariance (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_real_poly_actual_rigidity a d S hS (fun x hx => (qar_a6_ae_covariance_iff _).mp (h x hx))

theorem qar_a6_ae_covariance_scalar_rigidity (f a : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6AECovariance (scalarMode a f x)) :
    ∀ t, a t=a 0 :=
  qar_a6_any_scalar_rigidity f a ha S hS (fun x hx => (qar_a6_ae_covariance_iff _).mp (h x hx))

theorem qar_a6_tail_linear_direction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ℝ → ℝ) (A : V →ₗ[ℝ] (ℝ → ℝ)) (u v : V) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => f t+A (u+x • v) t)) : ∀ t, A v t=A v 0 := by
  apply qar_a6_tail_affine_rigidity (fun t => f t+A u t) (A v) S hS
  intro x hx
  have hh := h x hx
  rw [qar_a5_linear_family_line f A u v x] at hh
  exact hh

theorem qar_a6_tail_linear_open {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → ℝ) (A : V →ₗ[ℝ] (ℝ → ℝ)) (U : Set V) (hU : IsOpen U) (u : V) (hu : u∈U)
    (h : ∀ p∈U, qarA6Tail (fun t => f t+A p t)) : ∀ v t, A v t=A v 0 := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU u hu
  intro v
  let δ := ε/(‖v‖+1)
  have hd : 0<δ := div_pos hε (by positivity)
  apply qar_a6_tail_linear_direction f A u v (Set.Ioo (-δ) δ) (qar_a5_interval_uncountable _ _ (by linarith))
  intro x hx
  have hx' : |x|<δ := abs_lt.mpr hx
  have hlt : δ*(‖v‖+1)=ε := by dsimp [δ]; field_simp
  have hnorm : ‖x • v‖<ε := by
    rw [norm_smul,Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_right hx'.le (norm_nonneg v)
    nlinarith only [ha,hd,hlt]
  have hm : u+x • v∈Metric.ball u ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hnorm
  exact h _ (hball hm)

/-- A positive periodic solution of a''=c*a with real constant c is constant.
This closes the curvature-coefficient branch without using a mass interval. -/
theorem qar_a6_periodic_positive_eigenprofile (a da : ℝ → ℝ) (T c : ℝ) (hT : 0<T)
    (hp : Function.Periodic a T) (ha : ∀ t, 0<a t)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (c*a t) t) :
    c=0 ∧ ∀ t, a t=a 0 := by
  have hca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hdp := qar_ebp_p_periodic_derivative_profile a da T hp hd
  have hz : ∀ t, c*a t=0 := by
    by_cases hc : 0≤c
    · exact qar_ebp_n_periodic_primitive_nonnegative da (fun t => c*a t) T hT hdp
        (continuous_const.mul hca) hdd (fun t => mul_nonneg hc (ha t).le)
    · have hpn : Function.Periodic (fun t => -da t) T := by intro t; change -da (t+T) = -da t; rw [hdp t]
      have hn := qar_ebp_n_periodic_primitive_nonnegative (fun t => -da t) (fun t => -(c*a t)) T hT hpn
        (continuous_const.mul hca).neg (fun t => (hdd t).neg) (fun t => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (ha t).le))
      intro t
      exact neg_eq_zero.mp (hn t)
  have hc : c=0 := (mul_eq_zero.mp (hz 0)).resolve_right (ne_of_gt (ha 0))
  have hconst : ∀ t, da t=da 0 := fun t => is_const_of_deriv_eq_zero
    (fun x => (hdd x).differentiableAt) (fun x => (hdd x).deriv.trans (hz x)) t 0
  have hd0 (t : ℝ) : HasDerivAt (fun x => a x-da 0*x) 0 t := by
    apply ((hd t).sub ((hasDerivAt_id t).const_mul (da 0))).congr_deriv
    rw [hconst t]; ring
  have he (t : ℝ) : a t-da 0*t=a 0-da 0*0 := is_const_of_deriv_eq_zero
    (fun x => (hd0 x).differentiableAt) (fun x => (hd0 x).deriv) t 0
  have hper : a T=a 0 := by simpa using hp 0
  have hmul : da 0*T=0 := by linarith [he T]
  have hda : da 0=0 := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hT)
  exact ⟨hc,fun t => by simpa [hda] using he t⟩

theorem qar_a6_curvature_coupling_rigidity (a da dda f : ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hp : Function.Periodic a T) (ha : ∀ t, 0<a t)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (fun t => f t+x*(dda t/a t))) :
    ∀ t, a t=a 0 := by
  have hratio := qar_a6_tail_affine_rigidity f (fun t => dda t/a t) S hS h
  let c := dda 0/a 0
  have he (t : ℝ) : dda t=c*a t := (div_eq_iff (ne_of_gt (ha t))).mp (hratio t)
  have hdd' : ∀ t, HasDerivAt da (c*a t) t := by
    intro t
    rw [← he t]
    exact hdd t
  exact (qar_a6_periodic_positive_eigenprofile a da T c hT hp ha hd hdd').2

/-- Real second-order mass-polynomial mode families, with independent linear
and quadratic mass coefficients. No equivalence to a first-order spinor
field is asserted. -/
theorem qar_a6_mass_polynomial_rigidity (f b a : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (S : Set ℝ) (hS : ¬ S.Countable) (h : ∀ x∈S, qarA6Tail (fun t => f t+x*b t+x^2*a t^2)) :
    (∀ t, a t=a 0) ∧ (∀ t, b t=b 0) := by
  let A : ℕ → ℝ → ℝ := fun i => if i=0 then f else if i=1 then b else fun t => a t^2
  have he (x : ℝ) : qarA6RealProfile A 2 x=(fun t => f t+x*b t+x^2*a t^2) := by
    funext t
    norm_num [qarA6RealProfile,A]
  have hr := qar_a6_real_poly_all_rigidity A 2 S hS (fun x hx => by rw [he]; exact h x hx)
  have hb : ∀ t, b t=b 0 := by simpa [A] using hr 1 (by omega) (by omega)
  have hsq : ∀ t, a t^2=a 0^2 := by simpa [A] using hr 2 (by omega) (by omega)
  refine ⟨?_,hb⟩
  intro t
  have hz : (a t-a 0)*(a t+a 0)=0 := by nlinarith [hsq t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos (ha t) (ha 0))))

/-- Constant offsets also preserve the actual theta class. These final
three-parameter consequences still explicitly require the global bridge. -/
theorem qar_a6_theta_shift_iff (q : ℝ → ℝ) (c : ℝ) :
    ThetaRealizable (fun t => q t+c) ↔ ThetaRealizable q := by
  constructor
  · rintro ⟨F,C,hF,hg,hn,he⟩
    refine ⟨F,C+(c:ℂ),hF,hg,hn,?_⟩
    intro t
    have ht := he t
    simp only [thetaPotential] at ht ⊢
    push_cast at ht
    linear_combination ht
  · rintro ⟨F,C,hF,hg,hn,he⟩
    refine ⟨F,C-(c:ℂ),hF,hg,hn,?_⟩
    intro t
    have ht := he t
    simp only [thetaPotential] at ht ⊢
    push_cast
    linear_combination ht

theorem qar_a6_tail_theta_bridge (bridge : ∀ L (hL : 0<L), SAPThetaRepresentation L hL)
    (q : ℝ → ℝ) (h : qarA6Tail q) : ThetaRealizable q := by
  obtain ⟨c,L,hL,hc,hp,ha⟩ := h
  exact (qar_a6_theta_shift_iff q c).mp (bridge L hL _ hc hp ha)

theorem qar_a6_tail_three_rigidity (bridge : ∀ L (hL : 0<L), SAPThetaRepresentation L hL)
    (f g : ℝ → ℝ) (x0 x1 x2 : ℝ) (hne : x1≠x0) (hr : NoIntRatio ((x2-x0)/(x1-x0)))
    (h0 : qarA6Tail (fun t => f t+x0*g t)) (h1 : qarA6Tail (fun t => f t+x1*g t))
    (h2 : qarA6Tail (fun t => f t+x2*g t)) : ∀ t, g t=g 0 :=
  qar_theta_real_three_parameter_rigidity f g x0 x1 x2 hne hr
    (qar_a6_tail_theta_bridge bridge _ h0) (qar_a6_tail_theta_bridge bridge _ h1) (qar_a6_tail_theta_bridge bridge _ h2)

theorem qar_a6_tail_uniform_separation (bridge : ∀ L (hL : 0<L), SAPThetaRepresentation L hL)
    (f g : ℝ → ℝ) (hg : ¬ ∀ t, g t=g 0) :
    ∃ e : ℝ, 0<e ∧ ∀ x y : ℝ, qarA6Tail (fun t => f t+x*g t) →
      qarA6Tail (fun t => f t+y*g t) → x≠y → e≤|x-y| := by
  obtain ⟨e,he,hsep⟩ := qar_theta_parameter_separation f g hg
  exact ⟨e,he,fun x y hx hy hne => hsep x y (qar_a6_tail_theta_bridge bridge _ hx) (qar_a6_tail_theta_bridge bridge _ hy) hne⟩

theorem qar_a6_tail_parameter_grid (bridge : ∀ L (hL : 0<L), SAPThetaRepresentation L hL)
    (f g : ℝ → ℝ) (x0 x1 : ℝ) (hne : x1≠x0)
    (h0 : qarA6Tail (fun t => f t+x0*g t)) (h1 : qarA6Tail (fun t => f t+x1*g t))
    (hg : ¬ ∀ t, g t=g 0) : ∃ s : ℝ, s≠0 ∧ ∀ x : ℝ, qarA6Tail (fun t => f t+x*g t) →
      ∃ n : ℤ, x=x0+(n:ℝ)/s := by
  obtain ⟨s,hs,hgrid⟩ := qar_theta_parameter_grid f g x0 x1 hne
    (qar_a6_tail_theta_bridge bridge _ h0) (qar_a6_tail_theta_bridge bridge _ h1) hg
  exact ⟨s,hs,fun x hx => hgrid x (qar_a6_tail_theta_bridge bridge _ hx)⟩

end GeneralConsequencesA6


/-! A7. Laurent analysis of the actual normalized stationary hierarchy.
    No theta representation is used. The local numerator is smooth through
    the pole; the stationary equation holds on a punctured neighbourhood.
    These hypotheses do not assert global meromorphic continuation. -/
section LaurentPoleA7
open Filter Topology Set
open scoped BigOperators
set_option maxHeartbeats 8000000

noncomputable def qarA7RegJet (m : ℕ) (H : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => H
  | j+1 => fun t => (t:ℂ)*deriv (qarA7RegJet m H j) t-((m+j:ℕ):ℂ)*qarA7RegJet m H j t

noncomputable def qarA7RegMon (m : ℕ) (H : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [] => fun _ => 1
  | j::js => fun t => qarA7RegJet m H j t*qarA7RegMon m H js t

def qarA7Weight (m : ℕ) (js : List ℕ) : ℕ := m*js.length+js.sum

noncomputable def qarA7RegValue (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (t : ℝ) : ℂ :=
  (p.map (fun a => a.1*qarA7RegMon m H a.2 t)).sum

noncomputable def qarA7Clear (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (N : ℕ) (t : ℝ) : ℂ :=
  (p.map (fun a => a.1*qarA7RegMon m H a.2 t*(t:ℂ)^(N-qarA7Weight m a.2))).sum

noncomputable def qarA7Flow (H : ℝ → ℂ) (j n : ℕ) (t : ℝ) : ℂ :=
  qarA7RegValue 2 H (aoIter j (ajGD n)) t

-- Local analytic computations use only ordinary derivatives on the real
-- slice of a complex-valued germ, with nonzero denominators.
theorem qar_a7_realcast_derivative (t : ℝ) :
    HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

theorem qar_a7_realcast_smooth : atSmooth (fun r : ℝ => (r:ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem qar_a7_regjet_smooth (m : ℕ) (H : ℝ → ℂ) (hH : atSmooth H) (j : ℕ) :
    atSmooth (qarA7RegJet m H j) := by
  induction j with
  | zero => exact hH
  | succ j ih =>
    exact (qar_a7_realcast_smooth.mul (at_smooth_deriv _ ih)).sub (contDiff_const.mul ih)

theorem qar_a7_regjet_zero_succ (m : ℕ) (H : ℝ → ℂ) (j : ℕ) :
    qarA7RegJet m H (j+1) 0 = -((m+j:ℕ):ℂ)*qarA7RegJet m H j 0 := by
  simp [qarA7RegJet]; ring

theorem qar_a7_regjet_zero_nonzero (m : ℕ) (hm : 0 < m) (H : ℝ → ℂ) (h0 : H 0≠0) (j : ℕ) :
    qarA7RegJet m H j 0≠0 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [qar_a7_regjet_zero_succ]
    have h : ((m+j:ℕ):ℂ)≠0 := by exact_mod_cast (show m+j≠0 by omega)
    exact mul_ne_zero (neg_ne_zero.mpr h) ih

theorem qar_a7_quotient_derivative (F : ℝ → ℂ) (t : ℝ) (d : ℂ) (k : ℕ)
    (ht : t≠0) (hd : HasDerivAt F d t) :
    HasDerivAt (fun r : ℝ => F r/(r:ℂ)^(k+1))
      (((t:ℂ)*d-((k+1:ℕ):ℂ)*F t)/(t:ℂ)^(k+2)) t := by
  have hz : (t:ℂ)≠0 := by exact_mod_cast ht
  have hh := hd.div ((qar_a7_realcast_derivative t).pow (k+1)) (pow_ne_zero (k+1) hz)
  apply hh.congr_deriv
  simp only [Pi.pow_apply, Nat.add_sub_cancel, mul_one]
  rw [show k+2=(k+1)+1 by omega, pow_succ (t:ℂ) (k+1), pow_succ (t:ℂ) k]
  field_simp [hz, pow_ne_zero k hz]

theorem qar_a7_actual_regjet (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hV : ∀ t∈U, V t=H t/(t:ℂ)^m) (j : ℕ) :
    ∀ t∈U, agActual V j t=qarA7RegJet m H j t/(t:ℂ)^(m+j) := by
  induction j with
  | zero => simpa [agActual,qarA7RegJet] using hV
  | succ j ih =>
    intro t ht
    have hdiff : DifferentiableAt ℝ (qarA7RegJet m H j) t :=
      (contDiff_infty_iff_deriv.mp (qar_a7_regjet_smooth m H hH j)).1 t
    have hk : m+j-1+1=m+j := by omega
    have h := qar_a7_quotient_derivative (qarA7RegJet m H j) t
      (deriv (qarA7RegJet m H j) t) (m+j-1) (hU0 t ht) hdiff.hasDerivAt
    rw [hk,show m+j-1+2=m+(j+1) by omega] at h
    have he : agActual V j =ᶠ[𝓝 t] (fun r => qarA7RegJet m H j r/(r:ℂ)^(m+j)) := by
      filter_upwards [hU.mem_nhds ht] with r hr
      exact ih r hr
    exact (h.congr_of_eventuallyEq he).deriv

theorem qar_a7_actual_differentiable (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hV : ∀ t∈U, V t=H t/(t:ℂ)^m) (j : ℕ) (t : ℝ) (ht : t∈U) :
    DifferentiableAt ℝ (agActual V j) t := by
  have hdiff : DifferentiableAt ℝ (qarA7RegJet m H j) t :=
    (contDiff_infty_iff_deriv.mp (qar_a7_regjet_smooth m H hH j)).1 t
  have hz : (t:ℂ)≠0 := by exact_mod_cast hU0 t ht
  have h := hdiff.hasDerivAt.div ((qar_a7_realcast_derivative t).pow (m+j)) (pow_ne_zero _ hz)
  have he : agActual V j =ᶠ[𝓝 t] (fun r => qarA7RegJet m H j r/(r:ℂ)^(m+j)) := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact qar_a7_actual_regjet V H m hm hH U hU hU0 hV j r hr
  exact (h.congr_of_eventuallyEq he).differentiableAt

theorem qar_a7_regjet_scaled (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hV : ∀ t∈U, V t=H t/(t:ℂ)^m) (j : ℕ) (t : ℝ) (ht : t∈U) :
    qarA7RegJet m H j t=(t:ℂ)^(m+j)*agActual V j t := by
  have hz : (t:ℂ)≠0 := by exact_mod_cast hU0 t ht
  have h := (eq_div_iff (pow_ne_zero (m+j) hz)).mp
    (qar_a7_actual_regjet V H m hm hH U hU hU0 hV j t ht)
  exact h.symm.trans (mul_comm _ _)

theorem qar_a7_weight_cons (m j : ℕ) (js : List ℕ) :
    qarA7Weight m (j::js)=m+j+qarA7Weight m js := by
  simp only [qarA7Weight,List.length_cons,List.sum_cons,Nat.mul_succ]
  omega

theorem qar_a7_regmon_scaled (V H : ℝ → ℂ) (m : ℕ) (t : ℝ)
    (h : ∀ j, qarA7RegJet m H j t=(t:ℂ)^(m+j)*agActual V j t) (js : List ℕ) :
    qarA7RegMon m H js t=(t:ℂ)^(qarA7Weight m js)*agActualMon V js t := by
  induction js with
  | nil => simp [qarA7RegMon,qarA7Weight,agActualMon]
  | cons j js ih =>
    change qarA7RegJet m H j t * qarA7RegMon m H js t =
      (t:ℂ)^(qarA7Weight m (j::js)) * (agActual V j t * agActualMon V js t)
    rw [h j,ih,qar_a7_weight_cons,pow_add]
    ring

theorem qar_a7_regmon_smooth (m : ℕ) (H : ℝ → ℂ) (hH : atSmooth H) (js : List ℕ) :
    atSmooth (qarA7RegMon m H js) := by
  induction js with
  | nil => exact contDiff_const
  | cons j js ih => exact (qar_a7_regjet_smooth m H hH j).mul ih

theorem qar_a7_regvalue_smooth (m : ℕ) (H : ℝ → ℂ) (hH : atSmooth H) (p : ajPoly) :
    atSmooth (qarA7RegValue m H p) := by
  induction p with
  | nil => exact contDiff_const
  | cons a p ih => exact (contDiff_const.mul (qar_a7_regmon_smooth m H hH a.2)).add ih

theorem qar_a7_clear_continuous (m : ℕ) (H : ℝ → ℂ) (hH : atSmooth H) (p : ajPoly) (N : ℕ) :
    Continuous (qarA7Clear m H p N) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    exact ((continuous_const.mul (qar_a7_regmon_smooth m H hH a.2).continuous).mul
      (qar_a7_realcast_smooth.continuous.pow _)).add ih

theorem qar_a7_regvalue_homogeneous (V H : ℝ → ℂ) (m : ℕ) (p : ajPoly) (N : ℕ) (t : ℝ)
    (hj : ∀ j, qarA7RegJet m H j t=(t:ℂ)^(m+j)*agActual V j t)
    (hp : ∀ a∈p, qarA7Weight m a.2=N) :
    qarA7RegValue m H p t=(t:ℂ)^N*ajValue V p t := by
  induction p with
  | nil => simp [qarA7RegValue,ajValue]
  | cons a p ih =>
    change a.1*qarA7RegMon m H a.2 t+qarA7RegValue m H p t=_
    rw [qar_a7_regmon_scaled V H m t hj a.2,hp a List.mem_cons_self,
      ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)),aj_value_cons]
    ring

theorem qar_a7_clear_actual (V H : ℝ → ℂ) (m : ℕ) (p : ajPoly) (N : ℕ) (t : ℝ)
    (hj : ∀ j, qarA7RegJet m H j t=(t:ℂ)^(m+j)*agActual V j t)
    (hp : ∀ a∈p, qarA7Weight m a.2≤N) :
    qarA7Clear m H p N t=(t:ℂ)^N*ajValue V p t := by
  induction p with
  | nil => simp [qarA7Clear,ajValue]
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have hpow : (t:ℂ)^(qarA7Weight m a.2)*(t:ℂ)^(N-qarA7Weight m a.2)=(t:ℂ)^N := by
      rw [← pow_add,show qarA7Weight m a.2+(N-qarA7Weight m a.2)=N by omega]
    have he : a.1*((t:ℂ)^(qarA7Weight m a.2)*agActualMon V a.2 t)*(t:ℂ)^(N-qarA7Weight m a.2)=
        (t:ℂ)^N*(a.1*agActualMon V a.2 t) := by rw [← hpow]; ring
    change a.1*qarA7RegMon m H a.2 t*(t:ℂ)^(N-qarA7Weight m a.2)+qarA7Clear m H p N t=_
    rw [qar_a7_regmon_scaled V H m t hj a.2,he,ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)),aj_value_cons]
    ring

theorem qar_a7_clear_zero_strict (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (N : ℕ)
    (h : ∀ a∈p, qarA7Weight m a.2 < N) : qarA7Clear m H p N 0=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp := h a List.mem_cons_self
    have he : N-qarA7Weight m a.2≠0 := by omega
    change a.1*qarA7RegMon m H a.2 0*(↑(0:ℝ):ℂ)^(N-qarA7Weight m a.2)+qarA7Clear m H p N 0=0
    rw [Complex.ofReal_zero,zero_pow he,mul_zero,zero_add,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem qar_a7_clear_zero_homogeneous (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (N : ℕ)
    (h : ∀ a∈p, qarA7Weight m a.2=N) :
    qarA7Clear m H p N 0=qarA7RegValue m H p 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a.1*qarA7RegMon m H a.2 0*(↑(0:ℝ):ℂ)^(N-qarA7Weight m a.2)+qarA7Clear m H p N 0=
      a.1*qarA7RegMon m H a.2 0+qarA7RegValue m H p 0
    rw [h a List.mem_cons_self,Nat.sub_self,pow_zero,mul_one,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem qar_a7_punctured_eq_zero (f g : ℝ → ℂ) (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0:ℝ)] g) : f 0=g 0 := by
  exact tendsto_nhds_unique (hf.mono_left nhdsWithin_le_nhds)
    ((hg.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem qar_a7_flow_weight_two (j n : ℕ) (a : ℂ × List ℕ) (ha : a∈aoIter j (ajGD n)) :
    qarA7Weight 2 a.2=2*n+j := (qar_a4_iter_grade j n a ha).2

theorem qar_a7_flow_smooth (H : ℝ → ℂ) (hH : atSmooth H) (j n : ℕ) :
    atSmooth (qarA7Flow H j n) := qar_a7_regvalue_smooth 2 H hH _

theorem qar_a7_flow_scaled (V H : ℝ → ℂ) (t : ℝ)
    (hj : ∀ j, qarA7RegJet 2 H j t=(t:ℂ)^(2+j)*agActual V j t) (j n : ℕ) :
    qarA7Flow H j n t=(t:ℂ)^(2*n+j)*aoF V j n t :=
  qar_a7_regvalue_homogeneous V H 2 _ _ t hj (qar_a7_flow_weight_two j n)

theorem qar_a7_regvalue_append (m : ℕ) (H : ℝ → ℂ) (p q : ajPoly) (t : ℝ) :
    qarA7RegValue m H (p++q) t=qarA7RegValue m H p t+qarA7RegValue m H q t := by
  simp [qarA7RegValue,List.map_append,List.sum_append]

theorem qar_a7_regmon_diff_zero (m : ℕ) (H : ℝ → ℂ) (js : List ℕ) :
    ((ajDMon js).map (fun ks => qarA7RegMon m H ks 0)).sum=
      -((qarA7Weight m js:ℕ):ℂ)*qarA7RegMon m H js 0 := by
  induction js with
  | nil => simp [ajDMon,qarA7Weight,qarA7RegMon]
  | cons j js ih =>
    simp only [ajDMon,List.map_cons,List.sum_cons,List.map_map,qarA7RegMon]
    change qarA7RegJet m H (j+1) 0 * qarA7RegMon m H js 0 +
      ((ajDMon js).map (fun ks => qarA7RegJet m H j 0 * qarA7RegMon m H ks 0)).sum = _
    rw [aj_list_sum_mul,ih,qar_a7_regjet_zero_succ,qar_a7_weight_cons]
    push_cast
    ring

theorem qar_a7_regvalue_diff_zero (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (N : ℕ)
    (h : ∀ a∈p, qarA7Weight m a.2=N) :
    qarA7RegValue m H (ajDiff p) 0=-(N:ℂ)*qarA7RegValue m H p 0 := by
  induction p with
  | nil => simp [qarA7RegValue,ajDiff]
  | cons a p ih =>
    have he : ajDiff (a::p)=(ajDMon a.2).map (fun js => (a.1,js))++ajDiff p := rfl
    rw [he,qar_a7_regvalue_append,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have hm : qarA7RegValue m H ((ajDMon a.2).map (fun js => (a.1,js))) 0 =
        a.1*((ajDMon a.2).map (fun js => qarA7RegMon m H js 0)).sum := by
      unfold qarA7RegValue
      rw [List.map_map]
      exact aj_list_sum_mul _ _ _
    rw [hm,qar_a7_regmon_diff_zero,h a List.mem_cons_self]
    change a.1*(-(N:ℂ)*qarA7RegMon m H a.2 0)+(-(N:ℂ))*qarA7RegValue m H p 0=
      -(N:ℂ)*(a.1*qarA7RegMon m H a.2 0+qarA7RegValue m H p 0)
    ring

theorem qar_a7_flow_zero_step (H : ℝ → ℂ) (j n : ℕ) :
    qarA7Flow H (j+1) n 0=-((2*n+j:ℕ):ℂ)*qarA7Flow H j n 0 :=
  qar_a7_regvalue_diff_zero 2 H _ _ (qar_a7_flow_weight_two j n)

theorem qar_a7_flow_initial (H : ℝ → ℂ) : qarA7Flow H 0 0 0=1 := by
  simp [qarA7Flow,qarA7RegValue,aoIter,ajGD,qarA7RegMon]

-- Multiply the actual Lenard equation by the common Laurent denominator
-- before taking its continuous extension through the singularity.
theorem qar_a7_lenard_regularized (V H : ℝ → ℂ) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hV : ∀ t∈U, V t=H t/(t:ℂ)^2) (n : ℕ) (t : ℝ) (ht : t∈U) :
    qarA7Flow H 1 (n+1) t=qarA7Flow H 3 n t-4*H t*qarA7Flow H 1 n t-
      2*qarA7RegJet 2 H 1 t*qarA7Flow H 0 n t := by
  have hj := fun j => qar_a7_regjet_scaled V H 2 (by omega) hH U hU hU0 hV j t ht
  have hF := qar_a7_flow_scaled V H t hj
  have h0 : H t=(t:ℂ)^2*V t := by simpa [qarA7RegJet,agActual] using hj 0
  have h1 : qarA7RegJet 2 H 1 t=(t:ℂ)^3*agActual V 1 t := by simpa using hj 1
  have hp1 : (t:ℂ)^2*(t:ℂ)^(2*n+1)=(t:ℂ)^(2*n+3) := by rw [← pow_add] ; congr 1 ; omega
  have hp2 : (t:ℂ)^3*(t:ℂ)^(2*n+0)=(t:ℂ)^(2*n+3) := by rw [← pow_add] ; congr 1 ; omega
  have hm1 : 4*((t:ℂ)^2*V t)*((t:ℂ)^(2*n+1)*aoF V 1 n t)=
      (t:ℂ)^(2*n+3)*(4*V t*aoF V 1 n t) := by rw [← hp1]; ring
  have hm2 : 2*((t:ℂ)^3*agActual V 1 t)*((t:ℂ)^(2*n+0)*aoF V 0 n t)=
      (t:ℂ)^(2*n+3)*(2*agActual V 1 t*aoF V 0 n t) := by rw [← hp2]; ring
  rw [hF 1 (n+1),hF 3 n,hF 1 n,hF 0 n,h0,h1,hm1,hm2,
    show 2*(n+1)+1=2*n+3 by omega,
    ao_lenard_all_orders V t (fun j => qar_a7_actual_differentiable V H 2 (by omega) hH U hU hU0 hV j t ht) n]
  ring

theorem qar_a7_lenard_at_pole (V H : ℝ → ℂ) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^2) (n : ℕ) :
    qarA7Flow H 1 (n+1) 0=qarA7Flow H 3 n 0-4*H 0*qarA7Flow H 1 n 0-
      2*qarA7RegJet 2 H 1 0*qarA7Flow H 0 n 0 := by
  apply qar_a7_punctured_eq_zero (qarA7Flow H 1 (n+1))
    (fun t => qarA7Flow H 3 n t-4*H t*qarA7Flow H 1 n t-2*qarA7RegJet 2 H 1 t*qarA7Flow H 0 n t)
    (qar_a7_flow_smooth H hH 1 (n+1)).continuous.continuousAt
  · exact (((qar_a7_flow_smooth H hH 3 n).continuous.sub
      ((continuous_const.mul hH.continuous).mul (qar_a7_flow_smooth H hH 1 n).continuous)).sub
      ((continuous_const.mul (qar_a7_regjet_smooth 2 H hH 1).continuous).mul
        (qar_a7_flow_smooth H hH 0 n).continuous)).continuousAt
  · filter_upwards [hnear] with t ht
    exact qar_a7_lenard_regularized V H hH U hU hU0 hV n t ht

theorem qar_a7_pole_coefficient_recurrence (V H : ℝ → ℂ) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^2) (n : ℕ) :
    ((n:ℂ)+1)*qarA7Flow H 0 (n+1) 0 =
      2*(2*(n:ℂ)+1)*((n:ℂ)*((n:ℂ)+1)-H 0)*qarA7Flow H 0 n 0 := by
  have h := qar_a7_lenard_at_pole V H hH U hU hU0 hnear hV n
  have h3 : qarA7Flow H 3 n 0 = -((2*n+2:ℕ):ℂ)*qarA7Flow H 2 n 0 := qar_a7_flow_zero_step H 2 n
  have h2 : qarA7Flow H 2 n 0 = -((2*n+1:ℕ):ℂ)*qarA7Flow H 1 n 0 := qar_a7_flow_zero_step H 1 n
  rw [h3,h2,qar_a7_flow_zero_step H 0 (n+1),qar_a7_flow_zero_step H 0 n,
    qar_a7_regjet_zero_succ 2 H 0] at h
  simp only [qarA7RegJet, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_zero] at h
  linear_combination -(1/2:ℂ)*h

-- A general dominance lemma. The highest order contribution is isolated
-- before taking the limit, so no division or evaluation at the pole occurs.
theorem qar_a7_stationary_dominant_zero (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^m)
    (n N : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0)
    (hb : ∀ i, 0 < i → i≤n → ∀ a∈aoIter 1 (ajGD i), qarA7Weight m a.2≤N)
    (hl : ∀ i, 0 < i → i < n → ∀ a∈aoIter 1 (ajGD i), qarA7Weight m a.2 < N) :
    qarA7Clear m H (aoIter 1 (ajGD n)) N 0=0 := by
  let F := fun i t => qarA7Clear m H (aoIter 1 (ajGD i)) N t
  let L := fun t => F n t+∑ i ∈ Finset.range (n-1), c (i+1)*F (i+1) t
  have hF (i : ℕ) : Continuous (F i) := qar_a7_clear_continuous m H hH _ N
  have hL : Continuous L := (hF n).add
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (hF (i+1))))
  have hz : L 0=0 := by
    apply qar_a7_punctured_eq_zero L (fun _ => 0) hL.continuousAt continuous_const.continuousAt
    filter_upwards [hnear] with t ht
    have hj := fun j => qar_a7_regjet_scaled V H m hm hH U hU hU0 hV j t ht
    have hscale (i : ℕ) (hi : 0 < i) (hin : i≤n) : F i t=(t:ℂ)^N*aoF V 1 i t :=
      qar_a7_clear_actual V H m _ N t hj (hb i hi hin)
    have hsum : (∑ i ∈ Finset.range (n-1), c (i+1)*F (i+1) t)=
        (t:ℂ)^N*(∑ i ∈ Finset.range (n-1), c (i+1)*aoF V 1 (i+1) t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_range.mp hi
      rw [hscale (i+1) (by omega) (by omega)]
      ring
    change F n t+(∑ i ∈ Finset.range (n-1), c (i+1)*F (i+1) t)=0
    rw [hscale n hn le_rfl,hsum,← mul_add,← ax30_stationary_sum,hs t ht,mul_zero]
  have hsum : (∑ i ∈ Finset.range (n-1), c (i+1)*F (i+1) 0)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [show F (i+1) 0=0 from qar_a7_clear_zero_strict m H _ N (hl (i+1) (by omega) (by omega)),mul_zero]
  change F n 0+(∑ i ∈ Finset.range (n-1), c (i+1)*F (i+1) 0)=0 at hz
  rw [hsum,add_zero] at hz
  exact hz

theorem qar_a7_double_pole_stationary_flow_zero (V H : ℝ → ℂ) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^2)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) :
    qarA7Flow H 1 n 0=0 := by
  have h := qar_a7_stationary_dominant_zero V H 2 (by omega) hH U hU hU0 hnear hV n (2*n+1) hn c hs
    (fun i _ hi a ha => by rw [qar_a7_flow_weight_two 1 i a ha]; omega)
    (fun i _ hi a ha => by rw [qar_a7_flow_weight_two 1 i a ha]; omega)
  rw [qar_a7_clear_zero_homogeneous 2 H _ _ (qar_a7_flow_weight_two 1 n)] at h
  exact h

theorem qar_a7_recurrence_root (A : ℕ → ℂ) (p : ℂ) (hA : A 0=1)
    (hrec : ∀ n : ℕ, ((n:ℂ)+1)*A (n+1)=2*(2*(n:ℂ)+1)*((n:ℂ)*((n:ℂ)+1)-p)*A n)
    (n : ℕ) (hz : A n=0) : ∃ k < n, p=(k:ℂ)*((k:ℂ)+1) := by
  induction n with
  | zero => rw [hA] at hz; exact (one_ne_zero hz).elim
  | succ n ih =>
    have he := hrec n
    rw [hz,mul_zero] at he
    rcases mul_eq_zero.mp he.symm with h|h
    · rcases mul_eq_zero.mp h with hh|hh
      · rcases mul_eq_zero.mp hh with h2|hn
        · norm_num at h2
        · have hn' : (2*(n:ℂ)+1)≠0 := by exact_mod_cast (show 2*n+1≠0 by omega)
          exact (hn' hn).elim
      · exact ⟨n,by omega,(sub_eq_zero.mp hh).symm⟩
    · obtain ⟨k,hk,he⟩ := ih h
      exact ⟨k,by omega,he⟩

theorem qar_a7_double_pole_quantized (V H : ℝ → ℂ) (hH : atSmooth H)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^2)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) :
    ∃ k < n, H 0=(k:ℂ)*((k:ℂ)+1) := by
  have h := qar_a7_double_pole_stationary_flow_zero V H hH U hU hU0 hnear hV n hn c hs
  rw [qar_a7_flow_zero_step H 0 n] at h
  have hN : ((2*n+0:ℕ):ℂ)≠0 := by exact_mod_cast (show 2*n+0≠0 by omega)
  have hz := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hN)
  exact qar_a7_recurrence_root (fun k => qarA7Flow H 0 k 0) (H 0) (qar_a7_flow_initial H)
    (qar_a7_pole_coefficient_recurrence V H hH U hU hU0 hnear hV) n hz

theorem qar_a7_double_pole_nonzero_quantized (V H : ℝ → ℂ) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^2)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) :
    ∃ k, 0 < k ∧ k < n ∧ H 0=(k:ℂ)*((k:ℂ)+1) := by
  obtain ⟨k,hk,he⟩ := qar_a7_double_pole_quantized V H hH U hU hU0 hnear hV n hn c hs
  refine ⟨k,?_,hk,he⟩
  by_contra hh
  have hk0 : k=0 := by omega
  exact h0 (by simpa [hk0] using he)

end LaurentPoleA7

/-! A7. Exclusion of every finite pole order other than two. The proof uses
    the actual homogeneous weights of the Gel'fand-Dikii hierarchy. -/
section PoleOrderA7
open Filter Topology Set
open scoped BigOperators
set_option maxHeartbeats 8000000

theorem qar_a7_flow_nonempty (i : ℕ) (a : ℂ × List ℕ) (ha : a∈aoIter 1 (ajGD i)) :
    0 < a.2.length := by
  have hg := qar_a4_iter_grade 1 i a ha
  rcases a with ⟨c,js⟩
  cases js with
  | nil => simp at hg
  | cons j js => simp

theorem qar_a7_simple_weight_bound (i : ℕ) (a : ℂ × List ℕ) (ha : a∈aoIter 1 (ajGD i)) :
    qarA7Weight 1 a.2≤2*i := by
  have hg := (qar_a4_iter_grade 1 i a ha).2
  have hl := qar_a7_flow_nonempty i a ha
  unfold qarA7Weight
  omega

theorem qar_a7_high_weight_formula (k i : ℕ) (a : ℂ × List ℕ) (ha : a∈aoIter 1 (ajGD i)) :
    qarA7Weight (2+k) a.2=2*i+1+k*a.2.length := by
  have hg := (qar_a4_iter_grade 1 i a ha).2
  unfold qarA7Weight
  rw [Nat.add_mul]
  omega

theorem qar_a7_high_weight_bound (k i : ℕ) (a : ℂ × List ℕ) (ha : a∈aoIter 1 (ajGD i)) :
    qarA7Weight (2+k) a.2≤(2+k)*i+1 := by
  have hl := Nat.mul_le_mul_left k (qar_a4_iter_length_bound 1 i a ha)
  rw [qar_a7_high_weight_formula k i a ha,Nat.add_mul]
  omega

theorem qar_a7_high_weight_top_iff (k i : ℕ) (hk : 0 < k) (a : ℂ × List ℕ)
    (ha : a∈aoIter 1 (ajGD i)) :
    qarA7Weight (2+k) a.2=(2+k)*i+1 ↔ a.2.length=i := by
  rw [qar_a7_high_weight_formula k i a ha,Nat.add_mul]
  constructor
  · intro h
    by_contra hn
    have hl : a.2.length < i := lt_of_le_of_ne (qar_a4_iter_length_bound 1 i a ha) hn
    have hh := Nat.mul_lt_mul_of_pos_left hl hk
    omega
  · intro h
    rw [h]
    omega

theorem qar_a7_clear_cons (m : ℕ) (H : ℝ → ℂ) (a : ℂ × List ℕ) (p : ajPoly) (N : ℕ) (t : ℝ) :
    qarA7Clear m H (a::p) N t=a.1*qarA7RegMon m H a.2 t*(t:ℂ)^(N-qarA7Weight m a.2)+qarA7Clear m H p N t := rfl

theorem qar_a7_simple_pole_impossible (V H : ℝ → ℂ) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^1)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) : False := by
  have hz := qar_a7_stationary_dominant_zero V H 1 (by omega) hH U hU hU0 hnear hV n (2*n) hn c hs
    (fun i _ hi a ha => (qar_a7_simple_weight_bound i a ha).trans (by omega))
    (fun i _ hi a ha => lt_of_le_of_lt (qar_a7_simple_weight_bound i a ha) (by omega))
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal n hn
  change qarA7Clear 1 H (ajDiff (ajGD n)) (2*n) 0=0 at hz
  rw [hp,qar_a7_clear_cons] at hz
  have hl : ∀ a∈p, qarA7Weight 1 a.2 < 2*n := by
    intro a ha
    obtain ⟨h1,h2⟩ := hg a ha
    unfold qarA7Weight
    omega
  have hw : qarA7Weight 1 [2*n-1]=2*n := by simp [qarA7Weight]; omega
  rw [qar_a7_clear_zero_strict 1 H p (2*n) hl,hw,Nat.sub_self,pow_zero,mul_one,add_zero] at hz
  change (-2:ℂ)*(qarA7RegJet 1 H (2*n-1) 0*1)=0 at hz
  exact (mul_ne_zero (by norm_num) (mul_ne_zero (qar_a7_regjet_zero_nonzero 1 (by omega) H h0 _) one_ne_zero)) hz

theorem qar_a7_regmon_zero_sum (m : ℕ) (H : ℝ → ℂ) (js : List ℕ) (h : js.sum=0) :
    qarA7RegMon m H js 0=(H 0)^js.length := by
  induction js with
  | nil => simp [qarA7RegMon]
  | cons j js ih =>
    simp only [List.sum_cons] at h
    have hj : j=0 := by omega
    have hs : js.sum=0 := by omega
    subst j
    simp only [qarA7RegMon,qarA7RegJet,List.length_cons,ih hs,pow_succ']

theorem qar_a7_regmon_one_sum (m : ℕ) (H : ℝ → ℂ) (js : List ℕ) (h : js.sum=1) :
    qarA7RegMon m H js 0=(H 0)^(js.length-1)*qarA7RegJet m H 1 0 := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    simp only [List.sum_cons] at h
    by_cases hj : j=0
    · subst j
      have hs : js.sum=1 := by omega
      have hl : 0 < js.length := by cases js with | nil => simp at hs | cons a l => simp
      change H 0 * qarA7RegMon m H js 0=(H 0)^js.length*qarA7RegJet m H 1 0
      rw [ih hs]
      have he : (H 0)^js.length=(H 0)^(js.length-1)*H 0 := by
        conv_lhs => rw [show js.length=js.length-1+1 by omega]
        rw [pow_succ]
      rw [he]
      ring
    · have hj' : j=1 := by omega
      have hs : js.sum=0 := by omega
      subst j
      simp only [qarA7RegMon,List.length_cons,Nat.add_sub_cancel,qar_a7_regmon_zero_sum m H js hs]
      ring

theorem qar_a7_clear_zero_top_sum (m : ℕ) (H : ℝ → ℂ) (p : ajPoly) (N n : ℕ) (M : ℂ)
    (hb : ∀ a∈p, qarA7Weight m a.2≤N)
    (he : ∀ a∈p, qarA7Weight m a.2=N ↔ a.2.length=n)
    (hm : ∀ a∈p, a.2.length=n → qarA7RegMon m H a.2 0=M) :
    qarA7Clear m H p N 0=qarA4TopSum p n*M := by
  induction p with
  | nil => simp [qarA7Clear,qarA4TopSum]
  | cons a p ih =>
    have hh := ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      (fun b hb' => he b (List.mem_cons_of_mem _ hb'))
      (fun b hb' => hm b (List.mem_cons_of_mem _ hb'))
    rw [qar_a7_clear_cons,hh]
    change a.1*qarA7RegMon m H a.2 0*(↑(0:ℝ):ℂ)^(N-qarA7Weight m a.2)+qarA4TopSum p n*M=
      ((if a.2.length=n then a.1 else 0)+qarA4TopSum p n)*M
    by_cases hl : a.2.length=n
    · rw [(he a List.mem_cons_self).mpr hl,Nat.sub_self,pow_zero,mul_one,hm a List.mem_cons_self hl,ite_eq_left hl]
      ring
    · have hn : qarA7Weight m a.2≠N := fun h => hl ((he a List.mem_cons_self).mp h)
      have hlt : qarA7Weight m a.2 < N := lt_of_le_of_ne (hb a List.mem_cons_self) hn
      have hsub : N-qarA7Weight m a.2≠0 := by omega
      rw [Complex.ofReal_zero,zero_pow hsub,mul_zero,ite_eq_right hl]
      ring

theorem qar_a7_high_pole_top_value (H : ℝ → ℂ) (k n : ℕ) (hk : 0 < k) :
    qarA7Clear (2+k) H (aoIter 1 (ajGD n)) ((2+k)*n+1) 0 =
      ((n:ℂ)*qarA4PureCoefficient n)*((H 0)^(n-1)*qarA7RegJet (2+k) H 1 0) := by
  have h := qar_a7_clear_zero_top_sum (2+k) H (aoIter 1 (ajGD n)) ((2+k)*n+1) n
    ((H 0)^(n-1)*qarA7RegJet (2+k) H 1 0)
    (qar_a7_high_weight_bound k n) (qar_a7_high_weight_top_iff k n hk)
    (by
      intro a ha he
      have hg := (qar_a4_iter_grade 1 n a ha).2
      have hs : a.2.sum=1 := by omega
      rw [qar_a7_regmon_one_sum _ _ _ hs,he])
  change qarA7Clear (2+k) H (ajDiff (ajGD n)) ((2+k)*n+1) 0=_
  change qarA7Clear (2+k) H (ajDiff (ajGD n)) ((2+k)*n+1) 0=_ at h
  rw [h]
  change qarA4TopSum (ajDiff (ajGD n)) n * _ = _
  rw [qar_a4_top_sum_diff]
  rfl

theorem qar_a7_high_pole_impossible (V H : ℝ → ℂ) (hH : atSmooth H) (h0 : H 0≠0)
    (k : ℕ) (hk : 0 < k) (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^(2+k))
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) : False := by
  have hz := qar_a7_stationary_dominant_zero V H (2+k) (by omega) hH U hU hU0 hnear hV n ((2+k)*n+1) hn c hs
    (fun i _ hi a ha => (qar_a7_high_weight_bound k i a ha).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2+k) hi) 1))
    (fun i _ hi a ha => lt_of_le_of_lt (qar_a7_high_weight_bound k i a ha)
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < 2+k)) 1))
  rw [qar_a7_high_pole_top_value H k n hk] at hz
  have hn' : (n:ℂ)≠0 := by exact_mod_cast (ne_of_gt hn)
  exact (mul_ne_zero (mul_ne_zero hn' (qar_a4_pure_coefficient_nonzero n))
    (mul_ne_zero (pow_ne_zero _ h0) (qar_a7_regjet_zero_nonzero (2+k) (by omega) H h0 1))) hz

theorem qar_a7_finite_pole_order_two (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^m)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) : m=2 := by
  by_contra hne
  by_cases h1 : m=1
  · subst m
    exact qar_a7_simple_pole_impossible V H hH h0 U hU hU0 hnear hV n hn c hs
  · obtain ⟨k,hk,hkm⟩ : ∃ k : ℕ, 0 < k ∧ m=2+k := ⟨m-2,by omega,by omega⟩
    subst m
    exact qar_a7_high_pole_impossible V H hH h0 k hk U hU hU0 hnear hV n hn c hs

theorem qar_a7_finite_pole_quantization (V H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U, t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hV : ∀ t∈U, V t=H t/(t:ℂ)^m)
    (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (hs : ∀ t∈U, ajValue V (ajStationary n c) t=0) :
    m=2 ∧ ∃ k, 0 < k ∧ k < n ∧ H 0=(k:ℂ)*((k:ℂ)+1) := by
  have he := qar_a7_finite_pole_order_two V H m hm hH h0 U hU hU0 hnear hV n hn c hs
  subst m
  exact ⟨rfl,qar_a7_double_pole_nonzero_quantized V H hH h0 U hU hU0 hnear hV n hn c hs⟩

end PoleOrderA7

section EBPDistributionA7
open Filter Topology MeasureTheory Set Metric
open scoped BigOperators SchwartzMap InnerProductSpace ENNReal Pointwise FourierTransform Topology NNReal MeasureTheory Polynomial LinearPMap Asymptotics
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 32768

abbrev avSpatial := EuclideanSpace ℝ (Fin 3)

abbrev avSpaceTime := WithLp 2 (ℝ × avSpatial)

noncomputable def avEnergy (m : ℝ) (p : avSpatial) : ℝ := Real.sqrt (‖p‖^2+m^2)

noncomputable def avShellPoint (m : ℝ) (p : avSpatial) : avSpaceTime :=
  WithLp.toLp 2 (avEnergy m p,p)

noncomputable def avMassSymbol (m : ℝ) (q : avSpaceTime) : ℝ :=
  q.ofLp.1^2-‖q.ofLp.2‖^2-m^2

noncomputable def avShellWeight (m : ℝ) (p : avSpatial) : ℝ :=
  1/(4*Real.pi*avEnergy m p)

noncomputable def avPhysicalShell (m : ℝ) : Measure avSpaceTime :=
  Measure.map (avShellPoint m) (volume.withDensity (fun p => ENNReal.ofReal (avShellWeight m p)))

noncomputable def avShellMeasure (m : ℝ) (ν : Measure avSpatial) : Measure avSpaceTime :=
  Measure.map (avShellPoint m) ν

theorem av_energy_square (m : ℝ) (p : avSpatial) : avEnergy m p^2=‖p‖^2+m^2 :=
  Real.sq_sqrt (by positivity)

theorem av_energy_nonnegative (m : ℝ) (p : avSpatial) : 0≤avEnergy m p := Real.sqrt_nonneg _

theorem av_massless_energy (p : avSpatial) : avEnergy 0 p=‖p‖ := by
  simp [avEnergy]

theorem av_shell_weight_nonnegative (m : ℝ) (p : avSpatial) : 0≤avShellWeight m p := by
  unfold avShellWeight
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (av_energy_nonnegative m p))

theorem av_shell_point_mass (m : ℝ) (p : avSpatial) : avMassSymbol m (avShellPoint m p)=0 := by
  change avEnergy m p^2-‖p‖^2-m^2=0
  rw [av_energy_square]
  ring

theorem av_shell_point_future (m : ℝ) (p : avSpatial) : 0≤(avShellPoint m p).ofLp.1 :=
  av_energy_nonnegative m p

theorem av_energy_continuous (m : ℝ) : Continuous (avEnergy m) :=
  Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

theorem av_shell_point_continuous (m : ℝ) : Continuous (avShellPoint m) := by
  change Continuous (fun p : avSpatial => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).symm (avEnergy m p,p))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).symm.continuous.comp
    ((av_energy_continuous m).prodMk continuous_id)

theorem av_mass_symbol_continuous (m : ℝ) : Continuous (avMassSymbol m) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial
  change Continuous (fun q : avSpaceTime => (e q).1^2-‖(e q).2‖^2-m^2)
  exact (((continuous_fst.comp e.continuous).pow 2).sub
    (((continuous_snd.comp e.continuous).norm).pow 2)).sub continuous_const

theorem av_shell_ae_mass (m : ℝ) (ν : Measure avSpatial) :
    ∀ᵐ q ∂(avShellMeasure m ν), avMassSymbol m q=0 := by
  unfold avShellMeasure
  rw [ae_map_iff (av_shell_point_continuous m).measurable.aemeasurable
    (isClosed_eq (av_mass_symbol_continuous m) continuous_const).measurableSet]
  exact Filter.Eventually.of_forall (av_shell_point_mass m)

theorem av_shell_ae_future (m : ℝ) (ν : Measure avSpatial) :
    ∀ᵐ q ∂(avShellMeasure m ν), 0≤q.ofLp.1 := by
  unfold avShellMeasure
  have hc : Continuous (fun q : avSpaceTime => q.ofLp.1) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).continuous
  rw [ae_map_iff (av_shell_point_continuous m).measurable.aemeasurable
    (isClosed_le continuous_const hc).measurableSet]
  exact Filter.Eventually.of_forall (av_shell_point_future m)

theorem av_physical_shell_mass (m : ℝ) : ∀ᵐ q ∂(avPhysicalShell m), avMassSymbol m q=0 :=
  av_shell_ae_mass m _

theorem av_physical_shell_future (m : ℝ) : ∀ᵐ q ∂(avPhysicalShell m), 0≤q.ofLp.1 :=
  av_shell_ae_future m _

theorem av_measure_multiplier_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [μ.HasTemperateGrowth] (g : E → ℂ)
    (hg : Function.HasTemperateGrowth g) (hz : ∀ᵐ x ∂μ, g x=0) :
    TemperedDistribution.smulLeftCLM ℂ g (μ.toTemperedDistribution)=0 := by
  ext f
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  have he := Measure.toTemperedDistribution_apply μ (SchwartzMap.smulLeftCLM ℂ g f)
  change μ.toTemperedDistribution (SchwartzMap.smulLeftCLM ℂ g f) = 0
  rw [he]
  have h : (fun x => (SchwartzMap.smulLeftCLM ℂ g f) x) =ᵐ[μ] (fun _ => (0:ℂ)) := by
    filter_upwards [hz] with x hx
    rw [SchwartzMap.smulLeftCLM_apply_apply hg,hx,zero_smul]
  rw [integral_congr_ae h,MeasureTheory.integral_zero]

theorem av_distribution_multiplier_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E → ℂ) (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hinv : ∀ x, g x*h x=1) (W : TemperedDistribution E ℂ) :
    TemperedDistribution.smulLeftCLM ℂ h (TemperedDistribution.smulLeftCLM ℂ g W)=W := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg hh]
  have he : g*h=(fun _ : E => (1:ℂ)) := funext hinv
  rw [he,TemperedDistribution.smulLeftCLM_const,one_smul]

noncomputable def avDecay {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) : ℝ :=
  ((1+‖x‖)^n)⁻¹

theorem av_decay_eq_rpow {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    avDecay n x=(1+‖x‖)^(-(n:ℝ)) := by
  rw [Real.rpow_neg (by positivity : 0≤1+‖x‖),Real.rpow_natCast]
  rfl

theorem av_decay_positive {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    0<avDecay n x := by unfold avDecay; positivity

theorem av_decay_le_one {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    avDecay n x≤1 := by
  unfold avDecay
  have h : 1≤(1+‖x‖)^n := one_le_pow₀ (by linarith [norm_nonneg x] : 1≤1+‖x‖)
  exact inv_le_one_of_one_le₀ h

theorem av_decay_continuous {E : Type*} [NormedAddCommGroup E] (n : ℕ) :
    Continuous (avDecay (E:=E) n) := by
  unfold avDecay
  exact ((continuous_const.add continuous_norm).pow n).inv₀ (fun x =>
    ne_of_gt (pow_pos (by linarith [norm_nonneg x] : 0 < 1+‖x‖) n))

theorem av_decay_norm_comparison {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (n : ℕ) (x : E) (y : F) (h : ‖x‖≤‖y‖) : avDecay n y≤avDecay n x := by
  unfold avDecay
  have h' : (1+‖x‖)^n≤(1+‖y‖)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  exact inv_le_inv₀ (by positivity) (by positivity) |>.2 h'

theorem av_energy_ge_abs_mass (m : ℝ) (p : avSpatial) : |m|≤avEnergy m p := by
  have h := av_energy_square m p
  have h₁ := av_energy_nonnegative m p
  have h₂ : |m|^2=m^2 := sq_abs m
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt h₁ hlt) h₁)
  nlinarith only [h,h₂,hp,sq_nonneg ‖p‖]

theorem av_shell_norm_ge_spatial (m : ℝ) (p : avSpatial) : ‖p‖≤‖avShellPoint m p‖ :=
  WithLp.norm_snd_le ℝ (avShellPoint m p)

theorem av_shell_weight_measurable (m : ℝ) : Measurable (avShellWeight m) := by
  unfold avShellWeight
  exact measurable_const.div (measurable_const.mul (av_energy_continuous m).measurable)

theorem av_massless_weight_eq (p : avSpatial) :
    avShellWeight 0 p=(4*Real.pi)⁻¹*‖p‖⁻¹ := by
  rw [avShellWeight,av_massless_energy,one_div,mul_inv_rev]
  ring

theorem av_massive_weight_bound (m : ℝ) (hm : m≠0) (p : avSpatial) :
    avShellWeight m p≤(4*Real.pi*|m|)⁻¹ := by
  have hp : 0<4*Real.pi*|m| := by positivity
  have hq : 4*Real.pi*|m|≤4*Real.pi*avEnergy m p :=
    mul_le_mul_of_nonneg_left (av_energy_ge_abs_mass m p) (by positivity)
  unfold avShellWeight
  rw [one_div]
  exact (inv_le_inv₀ (by linarith : 0<4*Real.pi*avEnergy m p) hp).2 hq

theorem av_massless_weight_ball (R : ℝ) :
    IntegrableOn (avShellWeight 0) (Metric.ball (0:avSpatial) R) volume := by
  have hd : 1≤Module.finrank ℝ avSpatial := by simp [avSpatial]
  have hdim : (1:ℝ)<(Module.finrank ℝ avSpatial:ℝ) := by norm_num [avSpatial]
  apply integrableOn_ball_of_norm_le_rpow (μ:=volume) (C:=(4*Real.pi)⁻¹) hd hdim
  · apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (av_shell_weight_nonnegative 0 p),av_massless_weight_eq,Real.rpow_neg_one]
  · exact (av_shell_weight_measurable 0).aestronglyMeasurable

theorem av_volume_decay_integrable :
    ∃ n : ℕ, Integrable (avDecay (E:=avSpatial) n) volume := by
  let μ : Measure avSpatial := volume
  refine ⟨μ.integrablePower,?_⟩
  have h := μ.integrable_pow_neg_integrablePower
  have he : avDecay (E:=avSpatial) μ.integrablePower =
      (fun p : avSpatial => (1+‖p‖)^(-(μ.integrablePower:ℝ))) :=
    funext (av_decay_eq_rpow _)
  rw [he]
  exact h

noncomputable def avWeightedShell (n : ℕ) (m : ℝ) (p : avSpatial) : ℝ :=
  avDecay n (avShellPoint m p)*avShellWeight m p

theorem av_weighted_shell_measurable (n : ℕ) (m : ℝ) : Measurable (avWeightedShell n m) :=
  ((av_decay_continuous n).measurable.comp (av_shell_point_continuous m).measurable).mul
    (av_shell_weight_measurable m)

theorem av_weighted_shell_nonnegative (n : ℕ) (m : ℝ) (p : avSpatial) :
    0≤avWeightedShell n m p := mul_nonneg (av_decay_positive n _).le (av_shell_weight_nonnegative m p)

theorem av_massless_weighted_integrable (n : ℕ)
    (hn : Integrable (avDecay (E:=avSpatial) n) volume) :
    Integrable (avWeightedShell n 0) volume := by
  let s : Set avSpatial := Metric.ball 0 1
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hi : IntegrableOn (avWeightedShell n 0) s volume := by
    apply (av_massless_weight_ball 1).mono'
    · exact (av_weighted_shell_measurable n 0).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p
      rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n 0 p)]
      unfold avWeightedShell
      calc
        avDecay n (avShellPoint 0 p)*avShellWeight 0 p≤1*avShellWeight 0 p :=
          mul_le_mul_of_nonneg_right (av_decay_le_one n _) (av_shell_weight_nonnegative 0 p)
        _=avShellWeight 0 p := one_mul _
  have ho : IntegrableOn (avWeightedShell n 0) sᶜ volume := by
    have hbound : IntegrableOn (fun p : avSpatial => (4*Real.pi)⁻¹*avDecay n p) sᶜ volume :=
      (hn.const_mul _).integrableOn
    apply hbound.mono'
    · exact (av_weighted_shell_measurable n 0).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hs.compl] with p hp
      have hp' : 1≤‖p‖ := by
        change p∉Metric.ball (0:avSpatial) 1 at hp
        simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hp
      have hInv : ‖p‖⁻¹≤1 := inv_le_one_of_one_le₀ hp'
      have hw : avShellWeight 0 p≤(4*Real.pi)⁻¹ := by
        rw [av_massless_weight_eq]
        calc
          _ ≤ (4*Real.pi)⁻¹*1 := mul_le_mul_of_nonneg_left hInv (by positivity)
          _ = _ := mul_one _
      rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n 0 p)]
      unfold avWeightedShell
      calc
        avDecay n (avShellPoint 0 p)*avShellWeight 0 p≤avDecay n p*((4*Real.pi)⁻¹) :=
          mul_le_mul (av_decay_norm_comparison n p _ (av_shell_norm_ge_spatial 0 p)) hw
            (av_shell_weight_nonnegative 0 p) (av_decay_positive n p).le
        _=(4*Real.pi)⁻¹*avDecay n p := mul_comm _ _
  have h := hi.union ho
  rw [Set.union_compl_self,integrableOn_univ] at h
  exact h

theorem av_massive_weighted_integrable (n : ℕ) (m : ℝ) (hm : m≠0)
    (hn : Integrable (avDecay (E:=avSpatial) n) volume) : Integrable (avWeightedShell n m) volume := by
  apply (hn.const_mul ((4*Real.pi*|m|)⁻¹)).mono'
  · exact (av_weighted_shell_measurable n m).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n m p)]
    unfold avWeightedShell
    calc
      avDecay n (avShellPoint m p)*avShellWeight m p≤avDecay n p*((4*Real.pi*|m|)⁻¹) :=
        mul_le_mul (av_decay_norm_comparison n p _ (av_shell_norm_ge_spatial m p))
          (av_massive_weight_bound m hm p) (av_shell_weight_nonnegative m p) (av_decay_positive n p).le
      _=(4*Real.pi*|m|)⁻¹*avDecay n p := mul_comm _ _

theorem av_physical_shell_temperate (m : ℝ) : (avPhysicalShell m).HasTemperateGrowth := by
  obtain ⟨n,hn⟩ := av_volume_decay_integrable
  have hw : Integrable (avWeightedShell n m) volume := by
    by_cases hm : m=0
    · subst m
      exact av_massless_weighted_integrable n hn
    · exact av_massive_weighted_integrable n m hm hn
  constructor
  refine ⟨n,?_⟩
  have hdecay : Integrable (avDecay (E:=avSpaceTime) n) (avPhysicalShell m) := by
    unfold avPhysicalShell
    rw [integrable_map_measure (av_decay_continuous n).aestronglyMeasurable
      (av_shell_point_continuous m).measurable.aemeasurable]
    rw [integrable_withDensity_iff ((av_shell_weight_measurable m).ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    convert hw using 1 ; (funext p; simp [avWeightedShell, ENNReal.toReal_ofReal (av_shell_weight_nonnegative m p), mul_comm])
  have he : avDecay (E:=avSpaceTime) n =
      (fun q : avSpaceTime => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
  rw [he] at hdecay
  exact hdecay

theorem av_mass_symbol_temperate (m : ℝ) : Function.HasTemperateGrowth (fun q : avSpaceTime => (avMassSymbol m q:ℂ)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial
  let f : avSpaceTime →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ avSpatial).comp e.toContinuousLinearMap
  let g : avSpaceTime →L[ℝ] avSpatial := (ContinuousLinearMap.snd ℝ ℝ avSpatial).comp e.toContinuousLinearMap
  have hf : Function.HasTemperateGrowth (fun q : avSpaceTime => (f q)^2) := f.hasTemperateGrowth.fun_pow 2
  have hg : Function.HasTemperateGrowth (fun q : avSpaceTime => ‖g q‖^2) :=
    (Function.hasTemperateGrowth_norm_sq avSpatial).comp g.hasTemperateGrowth
  have h := (hf.fun_sub hg).fun_sub (Function.HasTemperateGrowth.const (m^2))
  exact Complex.hasTemperateGrowth_ofReal.comp h

abbrev avPairSpace := WithLp 2 (avSpaceTime × avSpaceTime)

noncomputable def avPairFirst : avPairSpace →L[ℝ] avSpaceTime :=
  (ContinuousLinearMap.fst ℝ avSpaceTime avSpaceTime).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).toContinuousLinearMap

noncomputable def avPairSecond : avPairSpace →L[ℝ] avSpaceTime :=
  (ContinuousLinearMap.snd ℝ avSpaceTime avSpaceTime).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).toContinuousLinearMap

noncomputable def avPairEmbed (q : avSpaceTime) : avPairSpace := WithLp.toLp 2 (q,-q)

theorem av_pair_first (q : avSpaceTime) : avPairFirst (avPairEmbed q)=q := rfl

theorem av_pair_second (q : avSpaceTime) : avPairSecond (avPairEmbed q)=-q := rfl

theorem av_pair_embed_continuous : Continuous avPairEmbed := by
  change Continuous (fun q : avSpaceTime =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm (q,-q))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm.continuous.comp
    (continuous_id.prodMk continuous_id.neg)

theorem av_pair_norm_ge (q : avSpaceTime) : ‖q‖≤‖avPairEmbed q‖ := by
  exact WithLp.norm_fst_le avSpaceTime (avPairEmbed q)

noncomputable def avPairShell (m : ℝ) : Measure avPairSpace :=
  Measure.map avPairEmbed (avPhysicalShell m)

theorem av_pair_shell_temperate (m : ℝ) : (avPairShell m).HasTemperateGrowth := by
  let μ := avPhysicalShell m
  let : μ.HasTemperateGrowth := av_physical_shell_temperate m
  let n := μ.integrablePower
  have hd : Integrable (avDecay (E:=avSpaceTime) n) μ := by
    have he : avDecay (E:=avSpaceTime) n =
        (fun q : avSpaceTime => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  have hi : Integrable (fun q => avDecay n (avPairEmbed q)) μ := by
    apply hd.mono'
    · exact ((av_decay_continuous n).comp av_pair_embed_continuous).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro q
      rw [Real.norm_eq_abs, abs_of_pos (av_decay_positive n _)]
      exact av_decay_norm_comparison n q (avPairEmbed q) (av_pair_norm_ge q)
  have hj : Integrable (avDecay (E:=avPairSpace) n) (avPairShell m) := by
    unfold avPairShell
    rw [integrable_map_measure (av_decay_continuous n).aestronglyMeasurable
      av_pair_embed_continuous.measurable.aemeasurable]
    exact hi
  constructor
  refine ⟨n, ?_⟩
  have he : avDecay (E:=avPairSpace) n =
      (fun q : avPairSpace => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
  rw [he] at hj
  exact hj

noncomputable def avPairSpectrum (m : ℝ) : TemperedDistribution avPairSpace ℂ := by
  letI := av_pair_shell_temperate m
  exact (avPairShell m).toTemperedDistribution

noncomputable def avPairVacuum (m : ℝ) : TemperedDistribution avPairSpace ℂ :=
  FourierTransform.fourier (avPairSpectrum m)

theorem av_pair_spectrum_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairSpectrum m f=∫ q, f q ∂(avPairShell m) := by
  let := av_pair_shell_temperate m
  exact Measure.toTemperedDistribution_apply _ f

theorem av_pair_vacuum_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum m f=∫ q, FourierTransform.fourier f q ∂(avPairShell m) := by
  unfold avPairVacuum
  rw [TemperedDistribution.fourier_apply,av_pair_spectrum_eval]

theorem av_mass_symbol_even (m : ℝ) (q : avSpaceTime) : avMassSymbol m (-q)=avMassSymbol m q := by
  change (-q.ofLp.1)^2-‖-q.ofLp.2‖^2-m^2=q.ofLp.1^2-‖q.ofLp.2‖^2-m^2
  rw [norm_neg,neg_sq]

theorem av_pair_first_mass (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avMassSymbol m (avPairFirst q)=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avMassSymbol m (avPairFirst q)=0} :=
    (isClosed_eq ((av_mass_symbol_continuous m).comp avPairFirst.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [av_physical_shell_mass m] with q hq
  exact hq

theorem av_pair_second_mass (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avMassSymbol m (avPairSecond q)=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avMassSymbol m (avPairSecond q)=0} :=
    (isClosed_eq ((av_mass_symbol_continuous m).comp avPairSecond.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [av_physical_shell_mass m] with q hq
  rw [av_pair_second,av_mass_symbol_even]
  exact hq

theorem av_pair_total_momentum (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avPairFirst q+avPairSecond q=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avPairFirst q+avPairSecond q=0} :=
    (isClosed_eq (avPairFirst.continuous.add avPairSecond.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  exact Filter.Eventually.of_forall (fun q => by rw [av_pair_first,av_pair_second,add_neg_cancel])

theorem av_pair_first_multiplier (m : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avPairSpace => (avMassSymbol m (avPairFirst q):ℂ))
      (avPairSpectrum m)=0 := by
  let := av_pair_shell_temperate m
  apply av_measure_multiplier_zero (avPairShell m) _
    ((av_mass_symbol_temperate m).comp avPairFirst.hasTemperateGrowth)
  filter_upwards [av_pair_first_mass m] with q hq
  simp [hq]

theorem av_pair_second_multiplier (m : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avPairSpace => (avMassSymbol m (avPairSecond q):ℂ))
      (avPairSpectrum m)=0 := by
  let := av_pair_shell_temperate m
  apply av_measure_multiplier_zero (avPairShell m) _
    ((av_mass_symbol_temperate m).comp avPairSecond.hasTemperateGrowth)
  filter_upwards [av_pair_second_mass m] with q hq
  simp [hq]

noncomputable def avPairFieldOp (m : ℝ) (P : avPairSpace →L[ℝ] avSpaceTime)
    (W : TemperedDistribution avPairSpace ℂ) : TemperedDistribution avPairSpace ℂ :=
  FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ
    (fun q : avPairSpace => (avMassSymbol m (P q):ℂ)) (FourierTransformInv.fourierInv W))

theorem av_pair_first_field_equation (m : ℝ) :
    avPairFieldOp m avPairFirst (avPairVacuum m)=0 := by
  unfold avPairFieldOp avPairVacuum
  rw [show FourierTransformInv.fourierInv (FourierTransform.fourier (avPairSpectrum m))=avPairSpectrum m by simp,
    av_pair_first_multiplier]
  simp

theorem av_pair_second_field_equation (m : ℝ) :
    avPairFieldOp m avPairSecond (avPairVacuum m)=0 := by
  unfold avPairFieldOp avPairVacuum
  rw [show FourierTransformInv.fourierInv (FourierTransform.fourier (avPairSpectrum m))=avPairSpectrum m by simp,
    av_pair_second_multiplier]
  simp

noncomputable def avPairWeight (g : avSpaceTime → ℂ) (q : avPairSpace) : ℂ :=
  g (avPairFirst q)*g (avPairSecond q)

theorem av_pair_weight_temperate (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (avPairWeight g) :=
  (hg.comp avPairFirst.hasTemperateGrowth).fun_mul (hg.comp avPairSecond.hasTemperateGrowth)

theorem av_pair_weight_inverse (g h : avSpaceTime → ℂ) (hi : ∀ q, g q*h q=1)
    (q : avPairSpace) : avPairWeight g q*avPairWeight h q=1 := by
  unfold avPairWeight
  calc
    g (avPairFirst q)*g (avPairSecond q)*(h (avPairFirst q)*h (avPairSecond q)) =
      (g (avPairFirst q)*h (avPairFirst q))*(g (avPairSecond q)*h (avPairSecond q)) := by ring
    _ = 1 := by simp only [hi,one_mul]

noncomputable def avPairConformal (g : avSpaceTime → ℂ) (W : TemperedDistribution avPairSpace ℂ) :
    TemperedDistribution avPairSpace ℂ := TemperedDistribution.smulLeftCLM ℂ (avPairWeight g) W

theorem av_pair_conformal_eval (g : avSpaceTime → ℂ) (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) :
    avPairConformal g W f = W (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) := by
  exact TemperedDistribution.smulLeftCLM_apply_apply _ _ _

theorem av_pair_conformal_reversible (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ) :
    avPairConformal h (avPairConformal g W)=W :=
  av_distribution_multiplier_inverse _ _ (av_pair_weight_temperate g hg)
    (av_pair_weight_temperate h hh) (av_pair_weight_inverse g h hi) W

theorem av_pair_conformal_injective (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) : Function.Injective (avPairConformal g) := by
  intro W V he
  have h' := congrArg (avPairConformal h) he
  rw [av_pair_conformal_reversible g h hg hh hi, av_pair_conformal_reversible g h hg hh hi] at h'
  exact h'

theorem av_decay_split_bound (N M : ℕ) (x y r : ℝ)
    (hx : 0≤x) (hy : 0≤y) (h : x+y≤r) :
    ((1+r)^(N+M))⁻¹ ≤ ((1+x)^N)⁻¹ * ((1+y)^M)⁻¹ := by
  have hr : 0≤r := by linarith
  have h₁ : (1+x)^N ≤ (1+r)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₂ : (1+y)^M ≤ (1+r)^M := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [← pow_add] at hh
  rw [← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 hh

theorem av_scaled_decay (c x : ℝ) (n : ℕ) (hc : 0<c) (hc1 : c≤1) (hx : 0≤x) :
    ((1+c*x)^n)⁻¹ ≤ (c^n)⁻¹*((1+x)^n)⁻¹ := by
  have h : c*(1+x) ≤ 1+c*x := by linarith
  have hp := pow_le_pow_left₀ (mul_nonneg hc.le (by linarith : 0≤1+x)) h n
  rw [mul_pow] at hp
  rw [← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 hp

theorem av_schwartz_decay_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A * avDecay n x := by
  let A := (2:ℝ)^n * (Finset.Iic (n,0)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℂ m.1 m.2) f
  refine ⟨A,by positivity,?_⟩
  intro x
  have h : (1+‖x‖)^n * ‖f x‖ ≤ A := by
    simpa [A] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl f x
  unfold avDecay
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0<(1+‖x‖)^n)]
  simpa [mul_comm] using h

theorem av_translation_decay_bound {E : Type*} [NormedAddCommGroup E] (q p : E) (n : ℕ) :
    avDecay n (p-q) ≤ (1+‖q‖)^n * avDecay n p := by
  have h : ‖p‖ ≤ ‖p-q‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ ‖p-q‖+‖q‖ := norm_add_le _ _
  have hh : 1+‖p‖ ≤ (1+‖q‖)*(1+‖p-q‖) := by
    nlinarith only [h,mul_nonneg (norm_nonneg q) (norm_nonneg (p-q))]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+‖p‖) hh n
  rw [mul_pow] at hp
  unfold avDecay
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul] using hp

theorem av_shell_translation_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]
    (f : SchwartzMap E ℂ) (q : E) : Integrable (fun p => f (p-q)) μ := by
  let n := μ.integrablePower
  have hM : Integrable (avDecay (E:=E) n) μ := by
    have he : avDecay (E:=E) n = (fun p : E => (1+‖p‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform f n
  apply (hM.const_mul (A*(1+‖q‖)^n)).mono'
  · exact (f.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    calc
      ‖f (p-q)‖ ≤ A*avDecay n (p-q) := hf _
      _ ≤ A*((1+‖q‖)^n*avDecay n p) := mul_le_mul_of_nonneg_left (av_translation_decay_bound q p n) hA
      _ = _ := by ring

theorem av_separated_profile_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q p : E) (c A : ℝ) (N M : ℕ) (hc : 0<c) (hc1 : c≤1) (hA : 0≤A)
    (hsep : c*(‖q‖+‖p‖)≤‖p-q‖)
    (f : SchwartzMap E ℂ) (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x) :
    ‖f (p-q)‖ ≤ (A*(c^N)⁻¹*(c^M)⁻¹)*avDecay N q*avDecay M p := by
  have hs := av_decay_split_bound N M (c*‖q‖) (c*‖p‖) ‖p-q‖
    (mul_nonneg hc.le (norm_nonneg _)) (mul_nonneg hc.le (norm_nonneg _)) (by linarith)
  have hq := av_scaled_decay c ‖q‖ N hc hc1 (norm_nonneg q)
  have hp := av_scaled_decay c ‖p‖ M hc hc1 (norm_nonneg p)
  calc
    ‖f (p-q)‖ ≤ A*avDecay (N+M) (p-q) := hf _
    _ ≤ A*(((1+c*‖q‖)^N)⁻¹*((1+c*‖p‖)^M)⁻¹) := mul_le_mul_of_nonneg_left hs hA
    _ ≤ A*(((c^N)⁻¹*avDecay N q)*((c^M)⁻¹*avDecay M p)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hq hp (by positivity)
        (mul_nonneg (by positivity) (av_decay_positive N q).le)) hA
    _ = _ := by ring

theorem av_separated_convolution_rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]
    (f : SchwartzMap E ℂ) (S : Set E) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hsep : ∀ q∈S, ∀ᵐ p ∂μ, c*(‖q‖+‖p‖)≤‖p-q‖) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q∈S, ‖∫ p, f (p-q) ∂μ‖≤C*avDecay N q := by
  let M := μ.integrablePower
  have hM : Integrable (avDecay (E:=E) M) μ := by
    have he : avDecay (E:=E) M = (fun p : E => (1+‖p‖)^(-(M:ℝ))) := funext (av_decay_eq_rpow M)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform f (N+M)
  let B := A*(c^N)⁻¹*(c^M)⁻¹
  have hB : 0≤B := by unfold B; positivity
  let I := ∫ p, avDecay M p ∂μ
  have hI : 0≤I := integral_nonneg (fun p => (av_decay_positive M p).le)
  refine ⟨B*I,mul_nonneg hB hI,?_⟩
  intro q hq
  have hi := av_shell_translation_integrable μ f q
  calc
    _ ≤ ∫ p, ‖f (p-q)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (B*avDecay N q)*avDecay M p ∂μ := by
      apply integral_mono_ae hi.norm (hM.const_mul _)
      filter_upwards [hsep q hq] with p hp
      exact av_separated_profile_bound q p c A N M hc hc1 hA hp f hf
    _ = _ := by rw [integral_const_mul]; change (B*avDecay N q)*I=B*I*avDecay N q; ring

noncomputable def avLocalPhase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) : ℂ := Complex.exp ((↑(2*Real.pi*inner ℝ x q):ℂ)*Complex.I)

theorem av25_cos_growth : Function.HasTemperateGrowth Real.cos := by
  refine ⟨Real.contDiff_cos, fun n => ⟨0, 1, fun x => ?_⟩⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_cos_le_one n x

theorem av25_sin_growth : Function.HasTemperateGrowth Real.sin := by
  refine ⟨Real.contDiff_sin, fun n => ⟨0, 1, fun x => ?_⟩⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_sin_le_one n x

theorem av_local_phase_temperate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) : Function.HasTemperateGrowth (avLocalPhase q) := by
  have h : Function.HasTemperateGrowth (fun x : E => 2*Real.pi*inner ℝ x q) := by
    have he : (fun x : E => inner ℝ x q) = (fun x => (innerSL ℝ q) x) := by
      funext x
      rw [innerSL_apply_apply,real_inner_comm x q]
    have hinner : Function.HasTemperateGrowth (fun x : E => inner ℝ x q) := by
      rw [he]
      exact (innerSL ℝ q).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const (2*Real.pi)).fun_mul hinner
  have hc := Complex.hasTemperateGrowth_ofReal.comp (av25_cos_growth.comp h)
  have hs := Complex.hasTemperateGrowth_ofReal.comp (av25_sin_growth.comp h)
  have he : avLocalPhase q = (fun x => (Real.cos (2*Real.pi*inner ℝ x q):ℂ)+
      (Real.sin (2*Real.pi*inner ℝ x q):ℂ)*Complex.I) := by
    funext x
    unfold avLocalPhase
    exact Complex.exp_ofReal_mul_I _
  rw [he]
  exact hc.fun_add (hs.fun_mul (Function.HasTemperateGrowth.const Complex.I))

noncomputable def avLocalizedTest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (avLocalPhase q) f

theorem av_localized_test_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) (f : SchwartzMap E ℂ) : avLocalizedTest q f x=avLocalPhase q x*f x := by
  unfold avLocalizedTest
  simp [SchwartzMap.smulLeftCLM_apply_apply (av_local_phase_temperate q),smul_eq_mul]

theorem av_localized_fourier_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q p : E) (f : SchwartzMap E ℂ) :
    FourierTransform.fourier (avLocalizedTest q f) p = FourierTransform.fourier f (p-q) := by
  change (FourierTransform.fourier (avLocalizedTest q f : E → ℂ)) p =
    (FourierTransform.fourier (f : E → ℂ)) (p-q)
  rw [Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [av_localized_test_eval,avLocalPhase,inner_sub_right]
  simp only [smul_eq_mul,← mul_assoc,← Complex.exp_add]
  have he : (↑(-2*Real.pi*inner ℝ x p):ℂ)*Complex.I +
      (↑(2*Real.pi*inner ℝ x q):ℂ)*Complex.I =
      (↑(-2*Real.pi*(inner ℝ x p-inner ℝ x q)):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]

theorem av_pair_localized_eval (m : ℝ) (q : avPairSpace) (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum m (avLocalizedTest q f)=∫ p, FourierTransform.fourier f (p-q) ∂(avPairShell m) := by
  rw [av_pair_vacuum_eval]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => av_localized_fourier_shift q p f)

theorem av_pair_sum_separation (q p : avPairSpace) (d : ℝ)
    (hq : d*‖q‖≤‖avPairFirst q+avPairSecond q‖)
    (hp : avPairFirst p+avPairSecond p=0) : (d/2)*‖q‖≤‖p-q‖ := by
  have h₁ := WithLp.norm_fst_le avSpaceTime (p-q)
  have h₂ := WithLp.norm_snd_le avSpaceTime (p-q)
  change ‖avPairFirst (p-q)‖≤‖p-q‖ at h₁
  change ‖avPairSecond (p-q)‖≤‖p-q‖ at h₂
  have he : avPairFirst (p-q)+avPairSecond (p-q)=-(avPairFirst q+avPairSecond q) := by
    rw [map_sub,map_sub]
    calc
      avPairFirst p-avPairFirst q+(avPairSecond p-avPairSecond q) =
          (avPairFirst p+avPairSecond p)-(avPairFirst q+avPairSecond q) := by abel
      _ = _ := by rw [hp,zero_sub]
  have h := norm_add_le (avPairFirst (p-q)) (avPairSecond (p-q))
  rw [he,norm_neg] at h
  linarith

theorem av_pair_sum_full_separation (q p : avPairSpace) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (hq : d*‖q‖≤‖avPairFirst q+avPairSecond q‖)
    (hp : avPairFirst p+avPairSecond p=0) : (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := av_pair_sum_separation q p d hq hp
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hmul,hr,norm_nonneg (p-q)]

theorem av_pair_localized_rapid (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤‖avPairFirst q+avPairSecond q‖ →
      ‖avPairVacuum m (avLocalizedTest q f)‖≤C*avDecay N q := by
  let := av_pair_shell_temperate m
  obtain ⟨C,hC,h⟩ := av_separated_convolution_rapid (avPairShell m) (FourierTransform.fourier f)
    {q | d*‖q‖≤‖avPairFirst q+avPairSecond q‖} (d/8) (by linarith) (by linarith)
    (fun q hq => by
      filter_upwards [av_pair_total_momentum m] with p hp
      exact av_pair_sum_full_separation q p d hd hd1 hq hp) N
  exact ⟨C,hC,fun q hq => by rw [av_pair_localized_eval]; exact h q hq⟩

theorem ax29_massless_null (p : avSpaceTime) (hp : avMassSymbol 0 p=0) (ht : 0≤p.ofLp.1) :
    p.ofLp.1=‖p.ofLp.2‖ := by
  unfold avMassSymbol at hp
  have hsq : p.ofLp.1^2=‖p.ofLp.2‖^2 := by linarith
  have he : (p.ofLp.1-‖p.ofLp.2‖)*(p.ofLp.1+‖p.ofLp.2‖)=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp he with h | h
  · linarith
  · linarith [norm_nonneg p.ofLp.2]

theorem ax29_massless_ae_null : ∀ᵐ p ∂(avPhysicalShell 0), p.ofLp.1=‖p.ofLp.2‖ := by
  filter_upwards [av_physical_shell_mass 0,av_physical_shell_future 0] with p hp ht
  exact ax29_massless_null p hp ht

theorem ax29_null_gap (q p : avSpaceTime) (hp : p.ofLp.1=‖p.ofLp.2‖) :
    |q.ofLp.1-‖q.ofLp.2‖|≤2*‖p-q‖ := by
  have ht := WithLp.norm_fst_le ℝ (p-q)
  have hs := WithLp.norm_snd_le ℝ (p-q)
  change ‖p.ofLp.1-q.ofLp.1‖≤‖p-q‖ at ht
  change ‖p.ofLp.2-q.ofLp.2‖≤‖p-q‖ at hs
  rw [Real.norm_eq_abs] at ht
  have hsp : |‖p.ofLp.2‖-‖q.ofLp.2‖|≤‖p.ofLp.2-q.ofLp.2‖ := by
    rw [abs_le]
    constructor
    · have h := norm_sub_norm_le q.ofLp.2 p.ofLp.2
      rw [norm_sub_rev] at h
      linarith
    · exact norm_sub_norm_le _ _
  have he : q.ofLp.1-‖q.ofLp.2‖ = -(p.ofLp.1-q.ofLp.1)+(‖p.ofLp.2‖-‖q.ofLp.2‖) := by rw [← hp]; ring
  rw [he]
  calc
    _ ≤ |-(p.ofLp.1-q.ofLp.1)|+|‖p.ofLp.2‖-‖q.ofLp.2‖| := abs_add_le _ _
    _ ≤ 2*‖p-q‖ := by rw [abs_neg]; linarith

theorem ax29_pair_first_null : ∀ᵐ p ∂(avPairShell 0),
    (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖ := by
  unfold avPairShell
  have hs : MeasurableSet {p : avPairSpace | (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖} := by
    apply IsClosed.measurableSet
    apply isClosed_eq <;> fun_prop
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [ax29_massless_ae_null] with p hp
  simpa only [Set.mem_ofPred_eq,av_pair_first] using hp

theorem ax29_pair_null_full_separation (q p : avPairSpace) (d : ℝ) (hd : 0<d) (hd1 : d≤1)
    (hq : d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|)
    (hp : (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖) :
    (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := ax29_null_gap (avPairFirst q) (avPairFirst p) hp
  have h₁ := WithLp.norm_fst_le avSpaceTime (p-q)
  change ‖avPairFirst (p-q)‖≤‖p-q‖ at h₁
  rw [map_sub] at h₁
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖=‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hq,h₁,hmul,hr,norm_nonneg (p-q)]

theorem ax29_pair_null_rapid (f : SchwartzMap avPairSpace ℂ) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| →
      ‖avPairVacuum 0 (avLocalizedTest q f)‖≤C*avDecay N q := by
  let := av_pair_shell_temperate 0
  obtain ⟨C,hC,h⟩ := av_separated_convolution_rapid (avPairShell 0) (FourierTransform.fourier f)
    {q | d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|} (d/8) (by linarith) (by linarith)
    (fun q hq => by
      filter_upwards [ax29_pair_first_null] with p hp
      exact ax29_pair_null_full_separation q p d hd hd1 hq hp) N
  exact ⟨C,hC,fun q hq => by rw [av_pair_localized_eval]; exact h q hq⟩

theorem ax29_conformal_localized_commute (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (q : avPairSpace) (f : SchwartzMap avPairSpace ℂ) :
    SchwartzMap.smulLeftCLM ℂ (avPairWeight g) (avLocalizedTest q f) =
      avLocalizedTest q (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) := by
  ext x
  unfold avLocalizedTest
  simp only [SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg),
    SchwartzMap.smulLeftCLM_apply_apply (av_local_phase_temperate q),smul_eq_mul]
  ring

theorem ax29_conformal_null_rapid (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| →
      ‖avPairConformal g (avPairVacuum 0) (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := ax29_pair_null_rapid (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) d hd hd1 N
  exact ⟨C,hC,fun q hq => by rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg]; exact h q hq⟩

theorem ax29_conformal_antidiagonal_rapid (m : ℝ) (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤‖avPairFirst q+avPairSecond q‖ →
      ‖avPairConformal g (avPairVacuum m) (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := av_pair_localized_rapid m (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) d hd hd1 N
  exact ⟨C,hC,fun q hq => by rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg]; exact h q hq⟩

noncomputable def ax46Regular (R : SchwartzMap avPairSpace ℂ) :
    TemperedDistribution avPairSpace ℂ :=
  SchwartzMap.toTemperedDistributionCLM avPairSpace ℂ volume R

theorem ax46_regular_eval (R f : SchwartzMap avPairSpace ℂ) :
    ax46Regular R f = ∫ x, f x * R x := by
  simp only [ax46Regular, SchwartzMap.toTemperedDistributionCLM_apply_apply, smul_eq_mul]

def ax46Rapid (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ q∈S,
    ‖W (avLocalizedTest q f)‖≤C*avDecay N q

theorem ax46_rapid_mono (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) {S T : Set avPairSpace}
    (h : ax46Rapid W f S) (hST : T⊆S) : ax46Rapid W f T := by
  intro N
  obtain ⟨C,hC,hb⟩ := h N
  exact ⟨C,hC,fun q hq => hb q (hST hq)⟩

theorem ax46_rapid_add (W V : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) (hV : ax46Rapid V f S) : ax46Rapid (W+V) f S := by
  intro N
  obtain ⟨A,hA,ha⟩ := hW N
  obtain ⟨B,hB,hb⟩ := hV N
  refine ⟨A+B,add_nonneg hA hB,fun q hq => ?_⟩
  change ‖W (avLocalizedTest q f)+V (avLocalizedTest q f)‖≤(A+B)*avDecay N q
  calc
    _ ≤ ‖W (avLocalizedTest q f)‖+‖V (avLocalizedTest q f)‖ := norm_add_le _ _
    _ ≤ A*avDecay N q+B*avDecay N q := add_le_add (ha q hq) (hb q hq)
    _ = _ := by ring

theorem ax46_rapid_neg (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) : ax46Rapid (-W) f S := by
  intro N
  obtain ⟨C,hC,h⟩ := hW N
  refine ⟨C,hC,fun q hq => ?_⟩
  change ‖-W (avLocalizedTest q f)‖≤C*avDecay N q
  simpa only [norm_neg] using h q hq

theorem ax46_rapid_sub (W V : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) (hV : ax46Rapid V f S) : ax46Rapid (W-V) f S := by
  rw [sub_eq_add_neg]
  exact ax46_rapid_add W (-V) f S hW (ax46_rapid_neg V f S hV)

noncomputable def ax46RelativeState (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : TemperedDistribution avPairSpace ℂ := H+ax46Regular R

theorem ax46_subtraction (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : ax46RelativeState H R-H=ax46Regular R := by
  unfold ax46RelativeState
  abel

noncomputable def ax46Diagonal (x : avSpaceTime) : avPairSpace := WithLp.toLp 2 (x,x)

noncomputable def ax47RegularDirection (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) : Prop :=
  ∃ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) ∧
    f x ≠ 0 ∧ ∃ S : Set avPairSpace, IsOpen S ∧ k ∈ S ∧
      (0 : avPairSpace) ∉ S ∧
      (∀ q ∈ S, ∀ t : ℝ, 0 < t → t • q ∈ S) ∧ ax46Rapid W f S

def ax47Wavefront (W : TemperedDistribution avPairSpace ℂ) : Set (avPairSpace × avPairSpace) :=
  {p | p.2 ≠ 0 ∧ ¬ ax47RegularDirection W p.1 p.2}

theorem ax47_regular_direction_scale (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) (t : ℝ) (ht : 0<t) :
    ax47RegularDirection W x (t • k) ↔ ax47RegularDirection W x k := by
  constructor
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    have h := hs (t • k) hk t⁻¹ (inv_pos.mpr ht)
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] at h
    exact ⟨f,hf,hx,S,ho,h,hz,hs,hr⟩
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hs k hk t ht,hz,hs,hr⟩

theorem ax47_regular_direction_open (W : TemperedDistribution avPairSpace ℂ) :
    IsOpen {p : avPairSpace × avPairSpace | ax47RegularDirection W p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ax47RegularDirection W p.1 p.2 at hp
  obtain ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩ := hp
  have hU : IsOpen {x : avPairSpace | f x ≠ 0} :=
    isOpen_ne_fun f.continuous continuous_const
  apply Filter.mem_of_superset ((hU.prod ho).mem_nhds ⟨hx,hk⟩)
  intro q hq
  exact ⟨f,hf,hq.1,S,ho,hq.2,hz,hs,hr⟩

theorem ax49_cutoff_exists (x : avPairSpace) (r : ℝ) (hr : 0<r) :
    ∃ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) ∧
      f x=1 ∧ Function.support (f : avPairSpace → ℂ) ⊆ Metric.ball x r := by
  let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  have hc : HasCompactSupport (fun y => (b y : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall x r) (isCompact_closedBall x r)
    intro y hy
    have hb : y ∈ Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hy (by change (b y : ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hb
    exact Metric.ball_subset_closedBall hb
  let f := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨f,hc,?_,?_⟩
  · change (b x : ℂ)=1
    rw [b.one_of_mem_closedBall (by change dist x x≤r/2; rw [dist_self]; linarith)]
    norm_num
  · intro y hy
    have hb : y ∈ Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hy (by change (b y : ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hb
    exact hb

theorem ax49_conformal_regular_forward (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) (hx : avPairWeight g x≠0)
    (h : ax47RegularDirection (avPairConformal g W) x k) :
    ax47RegularDirection W x k := by
  obtain ⟨f,hf,hfx,S,ho,hk,hz,hs,hr⟩ := h
  let F := SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f
  have he : (F : avPairSpace → ℂ) = avPairWeight g * (f : avPairSpace → ℂ) := by
    funext y
    exact SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg) f y
  have hF : HasCompactSupport (F : avPairSpace → ℂ) := by
    rw [he]
    exact hf.mul_left
  refine ⟨F,hF,?_,S,ho,hk,hz,hs,?_⟩
  · rw [he]
    exact mul_ne_zero hx hfx
  · intro N
    obtain ⟨C,hC,hb⟩ := hr N
    refine ⟨C,hC,fun q hq => ?_⟩
    have heq := hb q hq
    rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg] at heq
    exact heq

theorem ax49_conformal_regular_iff (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) :
    ax47RegularDirection (avPairConformal g W) x k ↔ ax47RegularDirection W x k := by
  have hw := av_pair_weight_inverse g h hi x
  have hgx : avPairWeight g x≠0 := by
    intro hz
    rw [hz,zero_mul] at hw
    exact zero_ne_one hw
  have hhx : avPairWeight h x≠0 := by
    intro hz
    rw [hz,mul_zero] at hw
    exact zero_ne_one hw
  constructor
  · exact ax49_conformal_regular_forward g hg W x k hgx
  · intro hr
    apply ax49_conformal_regular_forward h hh (avPairConformal g W) x k hhx
    rw [av_pair_conformal_reversible g h hg hh hi]
    exact hr

theorem ax49_conformal_wavefront (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ) :
    ax47Wavefront (avPairConformal g W) = ax47Wavefront W := by
  ext p
  change (p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g W) p.1 p.2) ↔
    (p.2≠0 ∧ ¬ ax47RegularDirection W p.1 p.2)
  rw [ax49_conformal_regular_iff g h hg hh hi W]

theorem ax49_conic_exclusion (W : TemperedDistribution avPairSpace ℂ)
    (G : avPairSpace → ℝ) (hG : Continuous G) (h0 : G 0=0)
    (hhom : ∀ q (t : ℝ), 0<t → G (t • q)=t*G q)
    (hdec : ∀ (f : SchwartzMap avPairSpace ℂ) (d : ℝ), 0<d → d≤1 → ∀ N : ℕ,
      ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤G q →
      ‖W (avLocalizedTest q f)‖≤C*avDecay N q)
    (x k : avPairSpace) (hk : k≠0) (hgap : 0<G k) : ax47RegularDirection W x k := by
  obtain ⟨f,hf,hfx,_⟩ := ax49_cutoff_exists x 1 (by norm_num)
  let d : ℝ := min 1 (G k/(2*‖k‖))
  have hkn : 0<‖k‖ := norm_pos_iff.mpr hk
  have hd : 0<d := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hd1 : d≤1 := min_le_left _ _
  have hdk : d*‖k‖<G k := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (G k/(2*‖k‖))) hkn.le
    have he : G k/(2*‖k‖)*‖k‖=G k/2 := by field_simp [ne_of_gt hkn]
    change d*‖k‖≤G k/(2*‖k‖)*‖k‖ at hh
    rw [he] at hh
    linarith
  let S : Set avPairSpace := {q | d*‖q‖<G q}
  have ho : IsOpen S := isOpen_lt (continuous_const.mul continuous_norm) hG
  have hz : (0 : avPairSpace)∉S := by
    change ¬ d*‖(0 : avPairSpace)‖<G 0
    simp [h0]
  have hs : ∀ q∈S, ∀ t : ℝ, 0<t → t • q∈S := by
    intro q hq t ht
    change d*‖q‖<G q at hq
    change d*‖t • q‖<G (t • q)
    rw [hhom q t ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    calc
      d*(t*‖q‖)=t*(d*‖q‖) := by ring
      _ < t*G q := mul_lt_mul_of_pos_left hq ht
  refine ⟨f,hf,by rw [hfx]; exact one_ne_zero,S,ho,hdk,hz,hs,?_⟩
  intro N
  obtain ⟨C,hC,hb⟩ := hdec f d hd hd1 N
  exact ⟨C,hC,fun q hq => hb q (show d*‖q‖≤G q from le_of_lt hq)⟩

noncomputable def ax49AntiGap (q : avPairSpace) : ℝ := ‖avPairFirst q+avPairSecond q‖

theorem ax49_antidiagonal_exclusion (m : ℝ) (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (x k : avPairSpace) (hk : k≠0)
    (hgap : avPairFirst k+avPairSecond k≠0) :
    ax47RegularDirection (avPairConformal g (avPairVacuum m)) x k := by
  apply ax49_conic_exclusion _ ax49AntiGap
  · exact (avPairFirst.continuous.add avPairSecond.continuous).norm
  · simp [ax49AntiGap]
  · intro q t ht
    unfold ax49AntiGap
    rw [map_smul,map_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  · exact ax29_conformal_antidiagonal_rapid m g hg
  · exact hk
  · exact norm_pos_iff.mpr hgap

theorem ax49_wavefront_antidiagonal (m : ℝ) (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (p : avPairSpace × avPairSpace)
    (hp : p∈ax47Wavefront (avPairConformal g (avPairVacuum m))) :
    avPairFirst p.2+avPairSecond p.2=0 := by
  change p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g (avPairVacuum m)) p.1 p.2 at hp
  by_contra hn
  exact hp.2 (ax49_antidiagonal_exclusion m g hg p.1 p.2 hp.1 hn)

noncomputable def ax49NullGap (q : avPairSpace) : ℝ :=
  |(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|

theorem ax49_null_exclusion (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (x k : avPairSpace) (hk : k≠0)
    (hgap : (avPairFirst k).ofLp.1≠‖(avPairFirst k).ofLp.2‖) :
    ax47RegularDirection (avPairConformal g (avPairVacuum 0)) x k := by
  apply ax49_conic_exclusion _ ax49NullGap
  · unfold ax49NullGap
    fun_prop
  · simp [ax49NullGap]
  · intro q t ht
    unfold ax49NullGap
    rw [map_smul]
    change |t*(avPairFirst q).ofLp.1-‖t • (avPairFirst q).ofLp.2‖| =
      t*|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,← mul_sub,abs_mul,abs_of_pos ht]
  · exact ax29_conformal_null_rapid g hg
  · exact hk
  · exact abs_pos.mpr (sub_ne_zero.mpr hgap)

theorem ax49_wavefront_future_null (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (p : avPairSpace × avPairSpace)
    (hp : p∈ax47Wavefront (avPairConformal g (avPairVacuum 0))) :
    avPairFirst p.2+avPairSecond p.2=0 ∧
      (avPairFirst p.2).ofLp.1=‖(avPairFirst p.2).ofLp.2‖ := by
  refine ⟨ax49_wavefront_antidiagonal 0 g hg p hp,?_⟩
  change p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g (avPairVacuum 0)) p.1 p.2 at hp
  by_contra hn
  exact hp.2 (ax49_null_exclusion g hg p.1 p.2 hp.1 hn)

def SmoothDifference (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) : Prop :=
  ∀ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) →
    W f - V f = ∫ x, f x * K x

theorem ax79_localized_compact (q : avPairSpace) (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) :
    HasCompactSupport (avLocalizedTest q f : avPairSpace → ℂ) := by
  have he : (avLocalizedTest q f : avPairSpace → ℂ) = avLocalPhase q * (f : avPairSpace → ℂ) := by
    funext x
    exact av_localized_test_eval q x f
  rw [he]
  exact hf.mul_left

noncomputable def ax79CutProduct (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) : SchwartzMap avPairSpace ℂ :=
  (hf.mul_right (f' := K)).toSchwartzMap (f.smooth'.mul hK)

theorem ax79_cut_product_eval (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (x : avPairSpace) :
    ax79CutProduct f hf K hK x = f x * K x := rfl

theorem ax79_localized_difference_fourier (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (q : avPairSpace) :
    W (avLocalizedTest q f) - V (avLocalizedTest q f) =
      FourierTransform.fourier (ax79CutProduct f hf K hK) (-q) := by
  rw [h _ (ax79_localized_compact q f hf)]
  change (∫ x, avLocalizedTest q f x * K x) =
    FourierTransform.fourier (ax79CutProduct f hf K hK : avPairSpace → ℂ) (-q)
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [av_localized_test_eval, ax79_cut_product_eval]
  have hphase : -2 * Real.pi * inner ℝ x (-q) = 2 * Real.pi * inner ℝ x q := by
    rw [inner_neg_right]
    ring
  rw [hphase]
  simp only [avLocalPhase, smul_eq_mul]
  ring

theorem ax79_localized_difference_bound (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : avPairSpace,
      ‖W (avLocalizedTest q f) - V (avLocalizedTest q f)‖ ≤ C * avDecay N q := by
  obtain ⟨C,hC,hb⟩ := av_schwartz_decay_uniform
    (FourierTransform.fourier (ax79CutProduct f hf K hK)) N
  refine ⟨C,hC,fun q => ?_⟩
  rw [ax79_localized_difference_fourier W V K hK h f hf q]
  simpa [avDecay] using hb (-q)

theorem ax79_smooth_difference_rapid (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (S : Set avPairSpace) :
    ax46Rapid (W-V) f S := by
  intro N
  obtain ⟨C,hC,hb⟩ := ax79_localized_difference_bound W V K hK h f hf N
  exact ⟨C,hC,fun q _ => hb q⟩

theorem ax79_local_rapid_transfer (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (S : Set avPairSpace) :
    ax46Rapid W f S ↔ ax46Rapid V f S := by
  have hd := ax79_smooth_difference_rapid W V K hK h f hf S
  constructor
  · intro hw
    have he : W - (W-V) = V := by abel
    rw [← he]
    exact ax46_rapid_sub W (W-V) f S hw hd
  · intro hv
    have he : V + (W-V) = W := by abel
    rw [← he]
    exact ax46_rapid_add V (W-V) f S hv hd

theorem ax79_regular_direction_transfer (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) (x k : avPairSpace) :
    ax47RegularDirection W x k ↔ ax47RegularDirection V x k := by
  constructor
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hk,hz,hs,(ax79_local_rapid_transfer W V K hK h f hf S).mp hr⟩
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hk,hz,hs,(ax79_local_rapid_transfer W V K hK h f hf S).mpr hr⟩

theorem ax79_wavefront_local_smooth_transfer (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) : ax47Wavefront W = ax47Wavefront V := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ ax47RegularDirection W p.1 p.2) ↔
    (p.2 ≠ 0 ∧ ¬ ax47RegularDirection V p.1 p.2)
  rw [ax79_regular_direction_transfer W V K hK h]

theorem ax79_schwartz_difference (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : SmoothDifference (ax46RelativeState H R) H R := by
  intro f _
  change (ax46RelativeState H R - H) f = _
  rw [ax46_subtraction, ax46_regular_eval]

theorem ax79_relative_wavefront (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : ax47Wavefront (ax46RelativeState H R) = ax47Wavefront H :=
  ax79_wavefront_local_smooth_transfer _ _ R R.smooth' (ax79_schwartz_difference H R)

theorem ax79_conformal_smooth_difference (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (h : SmoothDifference W V K) :
    SmoothDifference (avPairConformal g W) (avPairConformal g V)
      (fun x => avPairWeight g x * K x) := by
  intro f hf
  let F := SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f
  have he : (F : avPairSpace → ℂ) = avPairWeight g * (f : avPairSpace → ℂ) := by
    funext x
    exact SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg) f x
  have hF : HasCompactSupport (F : avPairSpace → ℂ) := by
    rw [he]
    exact hf.mul_left
  rw [av_pair_conformal_eval,av_pair_conformal_eval]
  change W F - V F = _
  rw [h F hF]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (F : avPairSpace → ℂ) x * K x = _
  rw [he]
  change (avPairWeight g x * f x) * K x = f x * (avPairWeight g x * K x)
  ring

theorem ax79_conformal_relative_wavefront (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (W V : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W V K) :
    ax47Wavefront (avPairConformal g W) = ax47Wavefront (avPairConformal g V) :=
  ax79_wavefront_local_smooth_transfer _ _ _ ((av_pair_weight_temperate g hg).1.mul hK)
    (ax79_conformal_smooth_difference g hg W V K h)

noncomputable def ax79ConjugateField (g h : avSpaceTime → ℂ)
    (P : avPairSpace →L[ℝ] avSpaceTime) (W : TemperedDistribution avPairSpace ℂ) :=
  avPairConformal g (avPairFieldOp 0 P (avPairConformal h W))

theorem ax79_conformal_zero (g : avSpaceTime → ℂ) :
    avPairConformal g (0 : TemperedDistribution avPairSpace ℂ) = 0 := by
  unfold avPairConformal
  exact map_zero _

theorem ax79_conjugate_field_transport (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ x, g x * h x = 1) (P : avPairSpace →L[ℝ] avSpaceTime)
    (W : TemperedDistribution avPairSpace ℂ) :
    ax79ConjugateField g h P (avPairConformal g W) = avPairConformal g (avPairFieldOp 0 P W) := by
  unfold ax79ConjugateField
  rw [av_pair_conformal_reversible g h hg hh hi]

theorem ax79_conjugate_field_iff (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ x, g x * h x = 1) (P : avPairSpace →L[ℝ] avSpaceTime)
    (W : TemperedDistribution avPairSpace ℂ) :
    ax79ConjugateField g h P (avPairConformal g W) = 0 ↔ avPairFieldOp 0 P W = 0 := by
  rw [ax79_conjugate_field_transport g h hg hh hi P W]
  constructor
  · intro he
    apply av_pair_conformal_injective g h hg hh hi
    rw [he,ax79_conformal_zero]
  · intro he
    rw [he,ax79_conformal_zero]

theorem ax79_conformal_vacuum_bisolution (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ x, g x * h x = 1) :
    ax79ConjugateField g h avPairFirst (avPairConformal g (avPairVacuum 0)) = 0 ∧
    ax79ConjugateField g h avPairSecond (avPairConformal g (avPairVacuum 0)) = 0 :=
  ⟨(ax79_conjugate_field_iff g h hg hh hi avPairFirst _).mpr (av_pair_first_field_equation 0),
   (ax79_conjugate_field_iff g h hg hh hi avPairSecond _).mpr (av_pair_second_field_equation 0)⟩

noncomputable def ax79SmoothJet : List avPairSpace → (avPairSpace → ℂ) → (avPairSpace → ℂ)
  | [], K => K
  | v::vs, K => fun x => fderiv ℝ (ax79SmoothJet vs K) x v

theorem ax79_smooth_jet (vs : List avPairSpace) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (ax79SmoothJet vs K) := by
  induction vs with
  | nil => exact hK
  | cons v vs ih =>
    change ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => fderiv ℝ (ax79SmoothJet vs K) x v)
    have hd : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fderiv ℝ (ax79SmoothJet vs K)) :=
      by
        apply contDiff_iff_forall_nat_le.mpr
        intro n _
        have hn : ContDiff ℝ ((n + 1 : ℕ) : WithTop ENat) (ax79SmoothJet vs K) :=
          contDiff_iff_forall_nat_le.mp ih (n + 1) (by simp)
        rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt] at hn
        obtain ⟨G,hG,hder⟩ := hn
        have he : fderiv ℝ (ax79SmoothJet vs K) = G := by
          funext x
          exact (hder x).fderiv
        rw [he]
        exact hG
    have hv : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun _ : avPairSpace => v) := contDiff_const
    exact hd.clm_apply hv

noncomputable def ax79LocalSplit (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (K : avPairSpace → ℂ) (x : avSpaceTime) : ℂ :=
  ∑ i ∈ Finset.range N, c i x * ax79SmoothJet (vs i) K (ax46Diagonal x)

theorem ax79_local_split_limit (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (x : avSpaceTime) :
    Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x * ax79SmoothJet (vs i) K q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax79LocalSplit N c vs K x)) := by
  have hc : Continuous (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x * ax79SmoothJet (vs i) K q) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (ax79_smooth_jet (vs i) K hK).continuous)
  exact hc.continuousAt

theorem ax79_relative_renormalization (W H : TemperedDistribution avPairSpace ℂ)
    (K : avPairSpace → ℂ) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W H K) (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (x : avSpaceTime) :
    ax47Wavefront W = ax47Wavefront H ∧
    Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x * ax79SmoothJet (vs i) K q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax79LocalSplit N c vs K x)) :=
  ⟨ax79_wavefront_local_smooth_transfer W H K hK h, ax79_local_split_limit N c vs K hK x⟩

theorem ax79_pair_schwartz_integrable (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    Integrable (f : avPairSpace → ℂ) (avPairShell m) := by
  let μ := avPairShell m
  let : μ.HasTemperateGrowth := av_pair_shell_temperate m
  let n := μ.integrablePower
  obtain ⟨C,hC,hb⟩ := av_schwartz_decay_uniform f n
  have hd : Integrable (avDecay (E:=avPairSpace) n) μ := by
    have he : avDecay (E:=avPairSpace) n = (fun x : avPairSpace => (1+‖x‖)^(-(n:ℝ))) :=
      funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  apply (hd.const_mul C).mono'
  · exact f.continuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall hb

theorem ax80_wavefront_scale (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) (r : ℝ) (hr : 0 < r) :
    (x,k) ∈ ax47Wavefront W ↔ (x,r • k) ∈ ax47Wavefront W := by
  change (k ≠ 0 ∧ ¬ ax47RegularDirection W x k) ↔
    (r • k ≠ 0 ∧ ¬ ax47RegularDirection W x (r • k))
  rw [ax47_regular_direction_scale W x k r hr]
  simp [ne_of_gt hr]

theorem ax80_singular_direction_closed (W : TemperedDistribution avPairSpace ℂ) :
    IsClosed {p : avPairSpace × avPairSpace | ¬ ax47RegularDirection W p.1 p.2} :=
  (ax47_regular_direction_open W).isClosed_compl

noncomputable def laplaceParameter (e t : ℝ) : ℂ := (e:ℂ)+2*(Real.pi:ℂ)*Complex.I*(t:ℂ)

noncomputable def radialPole (e t r : ℝ) : ℂ :=
  (laplaceParameter e t ^ 2+(2*(Real.pi:ℂ)*(r:ℂ))^2)⁻¹

theorem ax81_laplace_real (e t : ℝ) : (laplaceParameter e t).re=e := by
  simp [laplaceParameter,Complex.add_re,Complex.mul_re,Complex.mul_im]

theorem ax81_laplace_imag (e t : ℝ) : (laplaceParameter e t).im=2*Real.pi*t := by
  simp [laplaceParameter,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem ax81_laplace_ne (e t : ℝ) (he : 0<e) : laplaceParameter e t ≠ 0 := by
  intro hz
  have h := ax81_laplace_real e t
  rw [hz,Complex.zero_re] at h
  linarith

theorem ax81_radial_pole_factor (e t r : ℝ) (_he : 0<e) :
    radialPole e t r = ((laplaceParameter e (t-r))*(laplaceParameter e (t+r)))⁻¹ := by
  unfold radialPole laplaceParameter
  congr 1
  push_cast
  linear_combination ((2*(Real.pi:ℂ)*(r:ℂ))^2)*Complex.I_sq

theorem ax81_radial_exp_primitive (z : ℂ) (hz : z≠0) (p : ℝ) :
    HasDerivAt (fun s : ℝ => -Complex.exp (-z*(s:ℂ))/z)
      (Complex.exp (-z*(p:ℂ))) p := by
  have h := (((hasDerivAt_id p).ofReal_comp).const_mul (-z)).cexp.neg.div_const z
  apply h.congr_deriv
  simp only [id_eq,Complex.ofReal_one,mul_one]
  field_simp [hz]

theorem ax81_radial_exp_integral (z : ℂ) (hz : z≠0) (R : ℝ) :
    (∫ p in (0:ℝ)..R, Complex.exp (-z*(p:ℂ))) =
      (1-Complex.exp (-z*(R:ℂ)))/z := by
  have hc : Continuous (fun p : ℝ => Complex.exp (-z*(p:ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => ax81_radial_exp_primitive z hz p)
    hc.continuousOn.intervalIntegrable]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring

theorem ax81_radial_moment_primitive (z : ℂ) (hz : z≠0) (p : ℝ) :
    HasDerivAt (fun s : ℝ => -(z*(s:ℂ)+1)*Complex.exp (-z*(s:ℂ))/z^2)
      ((p:ℂ)*Complex.exp (-z*(p:ℂ))) p := by
  have h1 := (((hasDerivAt_id p).ofReal_comp).const_mul z).add_const 1
  have h2 := (((hasDerivAt_id p).ofReal_comp).const_mul (-z)).cexp
  have h := (h1.neg.mul h2).div_const (z^2)
  apply h.congr_deriv
  simp only [id_eq,Complex.ofReal_one,mul_one,Pi.neg_apply]
  field_simp [hz]
  ring

theorem ax81_radial_exp_decay (z : ℂ) (hz : 0<z.re) :
    Tendsto (fun p : ℝ => Complex.exp (-z*(p:ℂ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun p : ℝ => z.re*p) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hz).2 tendsto_id
  have hx : Tendsto (fun p : ℝ => Real.exp (-z.re*p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  apply squeeze_zero_norm (fun p => ?_) hx
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  simp

theorem ax81_radial_exp_limit (z : ℂ) (hz : 0<z.re) :
    Tendsto (fun R : ℝ => ∫ p in (0:ℝ)..R, Complex.exp (-z*(p:ℂ))) atTop (𝓝 (1/z)) := by
  have hn : z≠0 := by
    intro h
    rw [h,Complex.zero_re] at hz
    exact (lt_irrefl 0) hz
  have hc : Tendsto (fun _ : ℝ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub (ax81_radial_exp_decay z hz)).div_const z
  simpa only [ax81_radial_exp_integral z hn,sub_zero] using h

theorem ax81_radial_sine_limit (e t r : ℝ) (he : 0<e) (hr : r≠0) :
    Tendsto (fun R : ℝ =>
      ((∫ p in (0:ℝ)..R, Complex.exp (-laplaceParameter e (t-r)*(p:ℂ))) -
       (∫ p in (0:ℝ)..R, Complex.exp (-laplaceParameter e (t+r)*(p:ℂ)))) /
        (4*(Real.pi:ℂ)*Complex.I*(r:ℂ))) atTop (𝓝 (radialPole e t r)) := by
  have h1 := ax81_radial_exp_limit (laplaceParameter e (t-r)) (by rw [ax81_laplace_real]; exact he)
  have h2 := ax81_radial_exp_limit (laplaceParameter e (t+r)) (by rw [ax81_laplace_real]; exact he)
  have hn1 := ax81_laplace_ne e (t-r) he
  have hn2 := ax81_laplace_ne e (t+r) he
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  have h := (h1.sub h2).div_const (4*(Real.pi:ℂ)*Complex.I*(r:ℂ))
  have heq : (1/laplaceParameter e (t-r)-1/laplaceParameter e (t+r))/(4*(Real.pi:ℂ)*Complex.I*(r:ℂ)) = radialPole e t r := by
    rw [ax81_radial_pole_factor e t r he]
    field_simp [hn1,hn2,hp,hr',Complex.I_ne_zero]
    unfold laplaceParameter
    push_cast
    ring
  rw [heq] at h
  exact h

noncomputable def ax81ExpWeight (e : ℝ) (p : avPairSpace) : ℝ :=
  Real.exp (-e * ‖p‖)

theorem ax81_exp_weight_continuous (e : ℝ) : Continuous (ax81ExpWeight e) := by
  unfold ax81ExpWeight
  fun_prop

theorem ax81_exp_weight_le_one (e : ℝ) (he : 0 ≤ e) (p : avPairSpace) :
    0 < ax81ExpWeight e p ∧ ax81ExpWeight e p ≤ 1 := by
  unfold ax81ExpWeight
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (norm_nonneg _))⟩

theorem ax81_exp_weight_tendsto (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (p : avPairSpace) : Tendsto (fun n => ax81ExpWeight (e n) p) atTop (𝓝 1) := by
  have h : Continuous (fun r : ℝ => Real.exp (-r * ‖p‖)) := by fun_prop
  have ht := (h.continuousAt (x:= (0:ℝ))).tendsto.comp he
  simpa [ax81ExpWeight,Function.comp_def] using ht

noncomputable def ax81ExpPairing (m e : ℝ) (f : SchwartzMap avPairSpace ℂ) : ℂ :=
  ∫ p, (ax81ExpWeight e p : ℂ) * FourierTransform.fourier f p ∂(avPairShell m)

theorem ax81_exp_pairing_integrable (m e : ℝ) (he : 0 ≤ e) (f : SchwartzMap avPairSpace ℂ) :
    Integrable (fun p => (ax81ExpWeight e p : ℂ) * FourierTransform.fourier f p) (avPairShell m) := by
  apply (ax79_pair_schwartz_integrable m (FourierTransform.fourier f)).norm.mono'
  · exact ((Complex.continuous_ofReal.comp (ax81_exp_weight_continuous e)).mul
      (FourierTransform.fourier f).continuous).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    obtain ⟨hp,hb⟩ := ax81_exp_weight_le_one e he p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (FourierTransform.fourier f p))

theorem ax81_exp_pairing_tendsto (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (e : ℕ → ℝ) (hn : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ax81ExpPairing m (e n) f) atTop (𝓝 (avPairVacuum m f)) := by
  rw [av_pair_vacuum_eval]
  unfold ax81ExpPairing
  let F := FourierTransform.fourier f
  change Tendsto (fun n => ∫ p, (ax81ExpWeight (e n) p : ℂ) * F p ∂(avPairShell m))
    atTop (𝓝 (∫ p, F p ∂(avPairShell m)))
  apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
  · intro n
    exact (ax81_exp_pairing_integrable m (e n) (hn n) f).aestronglyMeasurable
  · exact (ax79_pair_schwartz_integrable m F).norm
  · intro n
    apply Filter.Eventually.of_forall
    intro p
    obtain ⟨hp,hb⟩ := ax81_exp_weight_le_one (e n) (hn n) p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (F p))
  · apply Filter.Eventually.of_forall
    intro p
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (ax81_exp_weight_tendsto e he p)).mul_const (F p)
    simpa [Function.comp_def] using h

theorem ax82_shell_pullback (m : ℝ) (F : avPairSpace → ℂ) (hF : Continuous F) :
    (∫ q, F q ∂(avPairShell m)) =
      ∫ p : avSpatial, (avShellWeight m p : ℂ) * F (avPairEmbed (avShellPoint m p)) := by
  unfold avPairShell avPhysicalShell
  rw [integral_map av_pair_embed_continuous.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ x, (F ∘ avPairEmbed) x ∂(Measure.map (avShellPoint m)
    (volume.withDensity fun p => ENNReal.ofReal (avShellWeight m p)))) = _
  rw [integral_map (av_shell_point_continuous m).measurable.aemeasurable
    (hF.comp av_pair_embed_continuous).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [integral_withDensity_eq_integral_toReal_smul (av_shell_weight_measurable m).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    dsimp only
    rw [ENNReal.toReal_ofReal (av_shell_weight_nonnegative m p)]
    rfl)

theorem ax82_regulated_spatial_eval (m e : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    ax81ExpPairing m e f = ∫ p : avSpatial, (avShellWeight m p : ℂ) *
      ((ax81ExpWeight e (avPairEmbed (avShellPoint m p)) : ℂ) *
        FourierTransform.fourier f (avPairEmbed (avShellPoint m p))) := by
  unfold ax81ExpPairing
  exact ax82_shell_pullback m _ ((Complex.continuous_ofReal.comp
    (ax81_exp_weight_continuous e)).mul (FourierTransform.fourier f).continuous)

theorem ax82_angular_integral (z : ℂ) (hz : z ≠ 0) :
    (∫ u in (-1:ℝ)..1, Complex.exp (-z*(u:ℂ))) =
      (Complex.exp z - Complex.exp (-z))/z := by
  have hc : Continuous (fun u : ℝ => Complex.exp (-z*(u:ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ => ax81_radial_exp_primitive z hz p) hc.continuousOn.intervalIntegrable]
  simp only [Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg,neg_neg]
  ring

noncomputable def angularFrequency (p r : ℝ) : ℂ :=
  2*(Real.pi:ℂ)*Complex.I*(p:ℂ)*(r:ℂ)

theorem ax82_angular_frequency_ne (p r : ℝ) (hp : p ≠ 0) (hr : r ≠ 0) :
    angularFrequency p r ≠ 0 := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  unfold angularFrequency
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi)
    Complex.I_ne_zero) hp') hr'

theorem ax82_angular_radial_integrand (e t p r : ℝ) (hp : p ≠ 0) (hr : r ≠ 0) :
    (p:ℂ) * Complex.exp (-laplaceParameter e t*(p:ℂ)) *
      ((1:ℂ)/2 * (∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency p r*(u:ℂ)))) =
    (Complex.exp (-laplaceParameter e (t-r)*(p:ℂ)) -
      Complex.exp (-laplaceParameter e (t+r)*(p:ℂ))) / (4*(Real.pi:ℂ)*Complex.I*(r:ℂ)) := by
  rw [ax82_angular_integral _ (ax82_angular_frequency_ne p r hp hr)]
  have h1 : -laplaceParameter e t*(p:ℂ)+angularFrequency p r =
      -laplaceParameter e (t-r)*(p:ℂ) := by
    unfold laplaceParameter angularFrequency
    push_cast
    ring
  have h2 : -laplaceParameter e t*(p:ℂ)+ -angularFrequency p r =
      -laplaceParameter e (t+r)*(p:ℂ) := by
    unfold laplaceParameter angularFrequency
    push_cast
    ring
  rw [← h1,← h2,Complex.exp_add,Complex.exp_add]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  unfold angularFrequency
  field_simp [hp',hr',hpi,Complex.I_ne_zero]
  ring

-- Pole geometry independent of the regulator. The sign convention is the
-- existing Fourier convention. No wavefront equality is asserted here.

noncomputable def nullDenominator (t r : ℝ) : ℂ :=
  laplaceParameter 0 t ^ 2 + (2*(Real.pi:ℂ)*(r:ℂ))^2

theorem ax82_null_denominator (t r : ℝ) :
    nullDenominator t r = (4*Real.pi^2*(r^2-t^2) : ℝ) := by
  unfold nullDenominator laplaceParameter
  push_cast
  linear_combination ((2*(Real.pi:ℂ)*(t:ℂ))^2)*Complex.I_sq

theorem ax82_null_denominator_zero (t r : ℝ) :
    nullDenominator t r = 0 ↔ r^2=t^2 := by
  rw [ax82_null_denominator]
  constructor
  · intro h
    have h' : (4*Real.pi^2*(r^2-t^2) : ℝ)=0 := by exact_mod_cast h
    have hp : 4*Real.pi^2 ≠ 0 := ne_of_gt (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hp)
  · intro h
    simp [h]

theorem ax82_offcone_pole_limit (t r : ℝ) (h : r^2 ≠ t^2) :
    Tendsto (fun e : ℝ => radialPole e t r) (𝓝 0)
      (𝓝 ((nullDenominator t r)⁻¹)) := by
  have hn : nullDenominator t r ≠ 0 := fun hz => h ((ax82_null_denominator_zero t r).mp hz)
  have hc : Continuous (fun e : ℝ => laplaceParameter e t ^ 2+(2*(Real.pi:ℂ)*(r:ℂ))^2) := by
    unfold laplaceParameter
    fun_prop
  have ht : Tendsto (fun e : ℝ => laplaceParameter e t ^ 2+(2*(Real.pi:ℂ)*(r:ℂ))^2)
      (𝓝 0) (𝓝 (nullDenominator t r)) := hc.continuousAt
  exact ht.inv₀ hn

-- Full radiation classification for *arbitrary* differentiable isotropic
-- conserved stresses with equal trace, not merely the constructed family.

noncomputable def reducedAngular (e t r p : ℝ) : ℂ :=
  (p:ℂ) * Complex.exp (-laplaceParameter e t*(p:ℂ)) *
    ((1:ℂ)/2 * (∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency p r*(u:ℂ))))

theorem ax82b_reduced_integrand (e t r p : ℝ) (hr : r≠0) :
    reducedAngular e t r p =
      (Complex.exp (-laplaceParameter e (t-r)*(p:ℂ)) -
       Complex.exp (-laplaceParameter e (t+r)*(p:ℂ))) /
        (4*(Real.pi:ℂ)*Complex.I*(r:ℂ)) := by
  by_cases hp : p=0
  · subst p
    simp [reducedAngular]
  · exact ax82_angular_radial_integrand e t p r hp hr

theorem ax82b_reduced_integral (e t r R : ℝ) (hr : r≠0) :
    (∫ p in (0:ℝ)..R, reducedAngular e t r p) =
      ((∫ p in (0:ℝ)..R, Complex.exp (-laplaceParameter e (t-r)*(p:ℂ))) -
       (∫ p in (0:ℝ)..R, Complex.exp (-laplaceParameter e (t+r)*(p:ℂ)))) /
        (4*(Real.pi:ℂ)*Complex.I*(r:ℂ)) := by
  have h : reducedAngular e t r = fun p : ℝ =>
      (Complex.exp (-laplaceParameter e (t-r)*(p:ℂ)) -
       Complex.exp (-laplaceParameter e (t+r)*(p:ℂ))) /
        (4*(Real.pi:ℂ)*Complex.I*(r:ℂ)) :=
    funext (fun p => ax82b_reduced_integrand e t r p hr)
  rw [h]
  have h1 : Continuous (fun p : ℝ => Complex.exp (-laplaceParameter e (t-r)*(p:ℂ))) := by fun_prop
  have h2 : Continuous (fun p : ℝ => Complex.exp (-laplaceParameter e (t+r)*(p:ℂ))) := by fun_prop
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub h1.continuousOn.intervalIntegrable h2.continuousOn.intervalIntegrable]

theorem ax82b_reduced_radial_limit (e t r : ℝ) (he : 0<e) (hr : r≠0) :
    Tendsto (fun R : ℝ => ∫ p in (0:ℝ)..R, reducedAngular e t r p)
      atTop (𝓝 (radialPole e t r)) := by
  simpa only [ax82b_reduced_integral e t r _ hr] using ax81_radial_sine_limit e t r he hr

-- At zero separation the angular integral has a removable singularity.

theorem ax82b_reduced_axis (e t p : ℝ) :
    reducedAngular e t 0 p = (p:ℂ)*Complex.exp (-laplaceParameter e t*(p:ℂ)) := by
  norm_num [reducedAngular,angularFrequency]

theorem ax83_dim : Module.finrank ℝ avSpatial = 3 := by
  simp [avSpatial]

theorem ax83_polar_measure :
    MeasurePreserving (homeomorphUnitSphereProd avSpatial)
      (Measure.comap Subtype.val (volume : Measure avSpatial))
      ((volume : Measure avSpatial).toSphere.prod (Measure.volumeIoiPow 2)) := by
  simpa only [ax83_dim, Nat.reduceSub] using
    (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure avSpatial))

theorem ax83_unit_ball : (volume : Measure avSpatial) (Metric.ball 0 1) =
    ENNReal.ofReal (Real.pi*4/3) := by
  simp



theorem ax83_unit_ball_real : (volume : Measure avSpatial).real (Metric.ball 0 1) =
    Real.pi*4/3 := by
  unfold Measure.real
  rw [ax83_unit_ball, ENNReal.toReal_ofReal (by positivity)]

theorem ax83_sphere_area : (volume : Measure avSpatial).toSphere.real Set.univ = 4*Real.pi := by
  rw [Measure.toSphere_real_apply_univ, ax83_dim, ax83_unit_ball_real]
  norm_num [nsmul_eq_mul]
  ring

theorem ax83_radial_integrable (f : ℝ → ℂ) :
    Integrable (fun p : avSpatial => f ‖p‖) ↔
      IntegrableOn (fun r : ℝ => r^2 • f r) (Set.Ioi 0) := by
  simpa only [ax83_dim, Nat.reduceSub] using
    (integrable_fun_norm_addHaar (volume : Measure avSpatial) (f := f))

theorem ax83_shell_norm_sq (m : ℝ) (p : avSpatial) :
    ‖avShellPoint m p‖^2 = 2*‖p‖^2+m^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖avEnergy m p‖^2+‖p‖^2 = _
  rw [Real.norm_eq_abs, abs_of_nonneg (av_energy_nonnegative m p), av_energy_square]
  ring

theorem ax83_pair_norm_sq (q : avSpaceTime) : ‖avPairEmbed q‖^2 = 2*‖q‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖q‖^2+‖-q‖^2 = _
  rw [norm_neg]
  ring

theorem ax83_pair_shell_norm_sq (m : ℝ) (p : avSpatial) :
    ‖avPairEmbed (avShellPoint m p)‖^2 = 4*‖p‖^2+2*m^2 := by
  rw [ax83_pair_norm_sq, ax83_shell_norm_sq]
  ring

theorem ax83_massless_pair_norm (p : avSpatial) :
    ‖avPairEmbed (avShellPoint 0 p)‖ = 2*‖p‖ := by
  have h := ax83_pair_shell_norm_sq 0 p
  have h1 := norm_nonneg (avPairEmbed (avShellPoint 0 p))
  have h2 := norm_nonneg p
  have hs : (‖avPairEmbed (avShellPoint 0 p)‖ - 2*‖p‖) *
      (‖avPairEmbed (avShellPoint 0 p)‖ + 2*‖p‖) = 0 := by nlinarith
  rcases mul_eq_zero.mp hs with hs | hs <;> linarith

theorem ax83_regulator_massless (e : ℝ) (p : avSpatial) :
    ax81ExpWeight e (avPairEmbed (avShellPoint 0 p)) = Real.exp (-(2*e)*‖p‖) := by
  unfold ax81ExpWeight
  rw [ax83_massless_pair_norm]
  congr 1
  ring

theorem ax83_regulator_half (e : ℝ) (p : avSpatial) :
    ax81ExpWeight (e/2) (avPairEmbed (avShellPoint 0 p)) = Real.exp (-e*‖p‖) := by
  rw [ax83_regulator_massless]
  ring_nf

theorem ax83_massless_weight (p : avSpatial) :
    avShellWeight 0 p = 1/(4*Real.pi*‖p‖) := by
  unfold avShellWeight
  rw [av_massless_energy]

theorem ax83_massless_pairing (e : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    ax81ExpPairing 0 (e/2) f = ∫ p : avSpatial, (avShellWeight 0 p : ℂ) *
      ((Real.exp (-e*‖p‖) : ℂ) * FourierTransform.fourier f (avPairEmbed (avShellPoint 0 p))) := by
  simp only [ax82_regulated_spatial_eval, ax83_regulator_half]

theorem ax83_massless_pairing_limit (f : SchwartzMap avPairSpace ℂ)
    (e : ℕ → ℝ) (hn : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p : avSpatial, (avShellWeight 0 p : ℂ) *
      ((Real.exp (-e n*‖p‖) : ℂ) * FourierTransform.fourier f (avPairEmbed (avShellPoint 0 p))))
      atTop (𝓝 (avPairVacuum 0 f)) := by
  have hh : Tendsto (fun n => e n/2) atTop (𝓝 0) := by
    simpa using he.div_const 2
  simpa only [ax83_massless_pairing] using
    ax81_exp_pairing_tendsto 0 f (fun n => e n/2) (fun n => div_nonneg (hn n) (by norm_num)) hh

-- Actual spatial volume reduction for every radial mass-shell amplitude.

noncomputable def dampedWeight (e : ℝ) (p : avSpatial) : ℂ :=
  (avShellWeight 0 p : ℂ) * (Real.exp (-e*‖p‖) : ℂ)

noncomputable def radialWeight (e r : ℝ) : ℂ :=
  ((1/(4*Real.pi*r) : ℝ) : ℂ) * (Real.exp (-e*r) : ℂ)

theorem ax84_damped_radial (e : ℝ) (p : avSpatial) :
    dampedWeight e p = radialWeight e ‖p‖ := by
  simp only [dampedWeight, radialWeight, ax83_massless_weight]

theorem ax84_damped_norm (e : ℝ) (p : avSpatial) :
    ‖dampedWeight e p‖ = avShellWeight 0 p * Real.exp (-e*‖p‖) := by
  unfold dampedWeight
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (av_shell_weight_nonnegative 0 p), abs_of_pos (Real.exp_pos _)]

theorem ax84_damped_measurable (e : ℝ) : Measurable (dampedWeight e) := by
  unfold dampedWeight
  exact (Complex.continuous_ofReal.measurable.comp (av_shell_weight_measurable 0)).mul
    (Complex.continuous_ofReal.measurable.comp
      (show Continuous (fun p : avSpatial => Real.exp (-e*‖p‖)) by fun_prop).measurable)

theorem ax84_exp_domination (e r : ℝ) (he : 0<e) (_hr : 0≤r) :
    r * Real.exp (-e*r) ≤ (2/e)*Real.exp (-(e/2)*r) := by
  have h := Real.add_one_le_exp (e*r/2)
  have h1 : r ≤ (2/e)*Real.exp (e*r/2) := by
    rw [show (2/e)*Real.exp (e*r/2) = (2*Real.exp (e*r/2))/e by ring]
    apply (le_div_iff₀ he).2
    linarith
  calc
    r*Real.exp (-e*r) ≤ ((2/e)*Real.exp (e*r/2))*Real.exp (-e*r) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2/e)*Real.exp (-(e/2)*r) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring

theorem ax84_radial_moment_integrable (e : ℝ) (he : 0<e) :
    IntegrableOn (fun r : ℝ => r*Real.exp (-e*r)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun r : ℝ => (2/e)*Real.exp (-(e/2)*r)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(e/2)) (by linarith) 0).const_mul _
  apply h.mono'
  · exact (show Continuous (fun r : ℝ => r*Real.exp (-e*r)) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)]
    exact ax84_exp_domination e r he (le_of_lt hr)

theorem ax84_radial_complex_integrable (e : ℝ) (he : 0<e) :
    IntegrableOn (fun r : ℝ => (r:ℂ)*(Real.exp (-e*r):ℂ)) (Set.Ioi 0) := by
  apply (ax84_radial_moment_integrable e he).mono'
  · exact (show Continuous (fun r : ℝ => (r:ℂ)*(Real.exp (-e*r):ℂ)) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < r from hr), abs_of_pos (Real.exp_pos _)]
    exact le_rfl

theorem ax84_damped_integrable (e : ℝ) (he : 0<e) : Integrable (dampedWeight e) := by
  have h : IntegrableOn (fun r : ℝ => r^2 • radialWeight e r) (Set.Ioi 0) := by
    have h0 := (ax84_radial_complex_integrable e he).const_mul ((4*(Real.pi:ℂ))⁻¹)
    apply h0.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
    simp only [radialWeight, Complex.real_smul]
    push_cast
    field_simp [hr',hp]
  have hv := (ax83_radial_integrable (radialWeight e)).2 h
  simpa only [← ax84_damped_radial] using hv

theorem ax84_phase_norm (x q : avPairSpace) :
    ‖avLocalPhase (-q) x‖ = 1 := by
  unfold avLocalPhase
  rw [Complex.norm_exp]
  simp

theorem ax84_phase_continuous (q : avPairSpace) : Continuous (avLocalPhase (-q)) := by
  unfold avLocalPhase
  fun_prop

theorem ax84_phase_joint : Continuous (fun z : avPairSpace × avPairSpace =>
    avLocalPhase (-z.2) z.1) := by
  unfold avLocalPhase
  fun_prop

noncomputable def shellFrequency (p : avSpatial) : avPairSpace :=
  avPairEmbed (avShellPoint 0 p)

noncomputable def regulatedIntegrand (e : ℝ) (x : avPairSpace) (p : avSpatial) : ℂ :=
  dampedWeight e p * avLocalPhase (-shellFrequency p) x

noncomputable def regulatedKernel (e : ℝ) (x : avPairSpace) : ℂ :=
  ∫ p : avSpatial, regulatedIntegrand e x p

theorem ax84_frequency_continuous : Continuous shellFrequency :=
  av_pair_embed_continuous.comp (av_shell_point_continuous 0)

theorem ax84_regulated_norm (e : ℝ) (x : avPairSpace) (p : avSpatial) :
    ‖regulatedIntegrand e x p‖ = ‖dampedWeight e p‖ := by
  rw [regulatedIntegrand, norm_mul, ax84_phase_norm, mul_one]

theorem ax84_regulated_measurable (e : ℝ) (x : avPairSpace) :
    Measurable (regulatedIntegrand e x) := by
  unfold regulatedIntegrand
  apply (ax84_damped_measurable e).mul
  exact (ax84_phase_joint.comp (continuous_const.prodMk ax84_frequency_continuous)).measurable

noncomputable def jointTest (e : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (z : avSpatial × avPairSpace) : ℂ := regulatedIntegrand e z.2 z.1 * f z.2

theorem ax84_joint_measurable (e : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    Measurable (jointTest e f) := by
  unfold jointTest regulatedIntegrand
  exact (((ax84_damped_measurable e).comp measurable_fst).mul
    (ax84_phase_joint.comp (continuous_snd.prodMk
      (ax84_frequency_continuous.comp continuous_fst))).measurable).mul
      (f.continuous.measurable.comp measurable_snd)

theorem ax84_joint_norm (e : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (z : avSpatial × avPairSpace) : ‖jointTest e f z‖ = ‖dampedWeight e z.1‖*‖f z.2‖ := by
  rw [jointTest, norm_mul, ax84_regulated_norm]

theorem ax84_joint_integrable (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ) :
    Integrable (jointTest e f) ((volume : Measure avSpatial).prod (volume : Measure avPairSpace)) := by
  have hf : Integrable (f : avPairSpace → ℂ) (volume : Measure avPairSpace) := f.integrable
  have h := (ax84_damped_integrable e he).norm.mul_prod hf.norm
  apply h.mono'
  · exact (ax84_joint_measurable e f).aestronglyMeasurable
  · exact Eventually.of_forall (fun z => (ax84_joint_norm e f z).le)

theorem ax84_fourier_phase (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) :
    FourierTransform.fourier f q = ∫ x : avPairSpace, avLocalPhase (-q) x * f x := by
  change FourierTransform.fourier (f : avPairSpace → ℂ) q = _
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have hphase : -2*Real.pi*inner ℝ x q = 2*Real.pi*inner ℝ x (-q) := by
      rw [inner_neg_right]
      ring
    dsimp only
    rw [hphase]
    simp only [avLocalPhase, smul_eq_mul])

theorem ax84_inner_test (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (p : avSpatial) :
    (∫ x : avPairSpace, jointTest e f (p,x)) =
      dampedWeight e p * FourierTransform.fourier f (shellFrequency p) := by
  rw [ax84_fourier_phase]
  unfold jointTest regulatedIntegrand
  simp only [mul_assoc, integral_const_mul]

theorem ax84_pairing_configuration (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ) :
    ax81ExpPairing 0 (e/2) f = ∫ x : avPairSpace, regulatedKernel e x * f x := by
  rw [ax83_massless_pairing]
  calc
    (∫ p : avSpatial, (avShellWeight 0 p : ℂ) *
        ((Real.exp (-e*‖p‖) : ℂ) * FourierTransform.fourier f (avPairEmbed (avShellPoint 0 p)))) =
        ∫ p : avSpatial, ∫ x : avPairSpace, jointTest e f (p,x) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        dsimp only
        rw [ax84_inner_test]
        simp only [dampedWeight, shellFrequency, mul_assoc])
    _ = ∫ x : avPairSpace, ∫ p : avSpatial, jointTest e f (p,x) :=
      integral_integral_swap (ax84_joint_integrable e he f)
    _ = ∫ x : avPairSpace, regulatedKernel e x * f x := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        simp only [jointTest, regulatedKernel, integral_mul_const])

theorem ax84_configuration_boundary (f : SchwartzMap avPairSpace ℂ)
    (e : ℕ → ℝ) (hp : ∀ n, 0<e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : avPairSpace, regulatedKernel (e n) x * f x)
      atTop (𝓝 (avPairVacuum 0 f)) := by
  have h := ax83_massless_pairing_limit f e (fun n => (hp n).le) he
  have h' : (fun n => ∫ x : avPairSpace, regulatedKernel (e n) x * f x) =
      fun n => ∫ p : avSpatial, (avShellWeight 0 p : ℂ) *
        ((Real.exp (-e n*‖p‖) : ℂ) * FourierTransform.fourier f (avPairEmbed (avShellPoint 0 p))) := by
    funext n
    rw [← ax84_pairing_configuration (e n) (hp n) f, ax83_massless_pairing]
  rw [h']
  exact h

-- Actual improper Bochner integral of the already reduced angular amplitude.

theorem ax84_laplace_integrable (e t : ℝ) (he : 0<e) :
    IntegrableOn (fun p : ℝ => Complex.exp (-laplaceParameter e t*(p:ℂ))) (Set.Ioi 0) := by
  apply integrableOn_exp_mul_complex_Ioi
  simp only [Complex.neg_re, ax81_laplace_real]
  linarith

theorem ax84_reduced_integrable (e t r : ℝ) (he : 0<e) (hr : r≠0) :
    IntegrableOn (reducedAngular e t r) (Set.Ioi 0) := by
  have h := ((ax84_laplace_integrable e (t-r) he).sub
    (ax84_laplace_integrable e (t+r) he)).mul_const
      ((4*(Real.pi:ℂ)*Complex.I*(r:ℂ))⁻¹)
  apply h.congr
  exact Eventually.of_forall (fun p => by
    change (Complex.exp (-laplaceParameter e (t-r)*(p:ℂ)) -
      Complex.exp (-laplaceParameter e (t+r)*(p:ℂ))) *
      (4*(Real.pi:ℂ)*Complex.I*(r:ℂ))⁻¹ = reducedAngular e t r p
    rw [ax82b_reduced_integrand e t r p hr, div_eq_mul_inv])

theorem ax84_reduced_improper (e t r : ℝ) (he : 0<e) (hr : r≠0) :
    (∫ p in Set.Ioi (0:ℝ), reducedAngular e t r p) = radialPole e t r := by
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (ax84_reduced_integrable e t r he hr) tendsto_id)
    (ax82b_reduced_radial_limit e t r he hr)

-- The two-particle frequency condition has no zero first component.

theorem ax84_kernel_continuous (e : ℝ) (he : 0<e) : Continuous (regulatedKernel e) := by
  unfold regulatedKernel
  apply continuous_of_dominated (bound := fun p : avSpatial => ‖dampedWeight e p‖)
  · intro x
    exact (ax84_regulated_measurable e x).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall (fun p => (ax84_regulated_norm e x p).le)
  · exact (ax84_damped_integrable e he).norm
  · exact Eventually.of_forall (fun p => by
      unfold regulatedIntegrand
      exact continuous_const.mul (ax84_phase_continuous (shellFrequency p)))

noncomputable def separation (x : avPairSpace) : avSpaceTime := avPairFirst x-avPairSecond x

theorem ax84_pair_inner_difference (x : avPairSpace) (q : avSpaceTime) :
    inner ℝ x (avPairEmbed q) = inner ℝ (separation x) q := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (avPairFirst x) q + inner ℝ (avPairSecond x) (-q) =
    inner ℝ (avPairFirst x-avPairSecond x) q
  rw [inner_sub_left, inner_neg_right]
  ring

theorem ax84_pair_phase_difference (x : avPairSpace) (q : avSpaceTime) :
    avLocalPhase (-(avPairEmbed q)) x = avLocalPhase (-q) (separation x) := by
  unfold avLocalPhase
  rw [inner_neg_right, inner_neg_right, ax84_pair_inner_difference]

noncomputable def differenceKernel (e : ℝ) (z : avSpaceTime) : ℂ :=
  ∫ p : avSpatial, dampedWeight e p * avLocalPhase (-(avShellPoint 0 p)) z

theorem ax84_kernel_difference (e : ℝ) (x : avPairSpace) :
    regulatedKernel e x = differenceKernel e (separation x) := by
  unfold regulatedKernel regulatedIntegrand shellFrequency differenceKernel
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    dsimp only
    rw [ax84_pair_phase_difference])

theorem ax84_complex_moment_norm (e t r : ℝ) (hr : 0≤r) :
    ‖(r:ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))‖ = r*Real.exp (-e*r) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, ax81_laplace_real]

theorem ax84_complex_moment_integrable (e t : ℝ) (he : 0<e) :
    IntegrableOn (fun r : ℝ => (r:ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))) (Set.Ioi 0) := by
  apply (ax84_radial_moment_integrable e he).mono'
  · exact (show Continuous (fun r : ℝ => (r:ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (ax84_complex_moment_norm e t r (le_of_lt hr)).le

noncomputable def momentPrimitive (e t r : ℝ) : ℂ :=
  -(laplaceParameter e t*(r:ℂ)+1)*Complex.exp (-laplaceParameter e t*(r:ℂ))/laplaceParameter e t^2

theorem ax84_moment_primitive_integrable (e t : ℝ) (he : 0<e) :
    IntegrableOn (momentPrimitive e t) (Set.Ioi 0) := by
  have h := (((ax84_complex_moment_integrable e t he).const_mul (laplaceParameter e t)).add
    (ax84_laplace_integrable e t he)).neg.mul_const ((laplaceParameter e t)^2)⁻¹
  apply h.congr
  exact Eventually.of_forall (fun r => by
    dsimp only
    unfold momentPrimitive
    simp only [div_eq_mul_inv, Pi.neg_apply, Pi.add_apply]
    ring)

theorem ax84_moment_primitive_decay (e t : ℝ) (he : 0<e) :
    Tendsto (momentPrimitive e t) atTop (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (f' := fun r : ℝ => (r:ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))) (a := 0)
  · intro r _
    exact ax81_radial_moment_primitive _ (ax81_laplace_ne e t he) r
  · exact ax84_complex_moment_integrable e t he
  · exact ax84_moment_primitive_integrable e t he

theorem ax84_moment_improper (e t : ℝ) (he : 0<e) :
    (∫ r in Set.Ioi (0:ℝ), (r:ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))) =
      (laplaceParameter e t^2)⁻¹ := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (f := momentPrimitive e t)
    (fun r _ => ax81_radial_moment_primitive _ (ax81_laplace_ne e t he) r)
    (ax84_complex_moment_integrable e t he) (ax84_moment_primitive_decay e t he)
  simpa [momentPrimitive, div_eq_mul_inv] using h

theorem ax84_reduced_improper_all (e t r : ℝ) (he : 0<e) :
    (∫ p in Set.Ioi (0:ℝ), reducedAngular e t r p) = radialPole e t r := by
  by_cases hr : r=0
  · subst r
    simp only [ax82b_reduced_axis, ax84_moment_improper e t he]
    simp [radialPole]
  · exact ax84_reduced_improper e t r he hr

noncomputable abbrev UnitSphere := Metric.sphere (0:avSpatial) 1

abbrev PositiveRadius := Set.Ioi (0:ℝ)

noncomputable def sphereMeasure : Measure UnitSphere := (volume : Measure avSpatial).toSphere

noncomputable def radiusMeasure : Measure PositiveRadius := Measure.volumeIoiPow 2

theorem ax84_punctured_volume : (volume : Measure avSpatial).restrict ({0}ᶜ : Set avSpatial) = volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simp

theorem ax84_polar_full_integral (F : avSpatial → ℂ) :
    (∫ p : avSpatial, F p) =
      ∫ z : UnitSphere × PositiveRadius, F ((z.2:ℝ) • (z.1:avSpatial))
        ∂(sphereMeasure.prod radiusMeasure) := by
  let H := homeomorphUnitSphereProd avSpatial
  let G : UnitSphere × PositiveRadius → ℂ := fun z => F ((H.symm z : ({0}ᶜ : Set avSpatial)):avSpatial)
  have h := (ax83_polar_measure).integral_comp H.measurableEmbedding G
  have h1 : (fun p : ({0}ᶜ : Set avSpatial) => G (H p)) = fun p : ({0}ᶜ : Set avSpatial) => F (p:avSpatial) := by
    funext p
    simp [G]
  change (∫ p : ({0}ᶜ : Set avSpatial), G (H p) ∂(Measure.comap Subtype.val volume)) =
    ∫ z, G z ∂(sphereMeasure.prod radiusMeasure) at h
  rw [h1, integral_subtype_comap (measurableSet_singleton (0:avSpatial)).compl F,
    ax84_punctured_volume] at h
  simpa only [G, H, homeomorphUnitSphereProd_symm_apply_coe] using h

theorem ax84_polar_full_integrable (F : avSpatial → ℂ) (hF : Integrable F) :
    Integrable (fun z : UnitSphere × PositiveRadius => F ((z.2:ℝ) • (z.1:avSpatial)))
      (sphereMeasure.prod radiusMeasure) := by
  let H := homeomorphUnitSphereProd avSpatial
  let G : UnitSphere × PositiveRadius → ℂ := fun z => F ((H.symm z : ({0}ᶜ : Set avSpatial)):avSpatial)
  have h1 : (fun p : ({0}ᶜ : Set avSpatial) => G (H p)) = fun p : ({0}ᶜ : Set avSpatial) => F (p:avSpatial) := by
    funext p
    simp [G]
  have h2 : IntegrableOn F ({0}ᶜ : Set avSpatial) := hF.integrableOn
  rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:avSpatial)).compl] at h2
  change Integrable (fun p : ({0}ᶜ : Set avSpatial) => F (p:avSpatial))
    (Measure.comap Subtype.val volume) at h2
  rw [← h1] at h2
  have h2' : Integrable (G ∘ H) (Measure.comap Subtype.val (volume : Measure avSpatial)) := h2
  have h3 : Integrable G (sphereMeasure.prod radiusMeasure) :=
    (show Integrable (G ∘ H) (Measure.comap Subtype.val (volume : Measure avSpatial)) ↔
        Integrable G (sphereMeasure.prod radiusMeasure) from
      ax83_polar_measure.integrable_comp_emb H.measurableEmbedding).mp h2'
  simpa only [G, H, homeomorphUnitSphereProd_symm_apply_coe] using h3

theorem ax84_polar_iterated (F : avSpatial → ℂ) (hF : Integrable F) :
    (∫ p : avSpatial, F p) = ∫ r : PositiveRadius,
      (∫ u : UnitSphere, F ((r:ℝ) • (u:avSpatial)) ∂sphereMeasure) ∂radiusMeasure := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  let : SigmaFinite radiusMeasure := by unfold radiusMeasure; infer_instance
  rw [ax84_polar_full_integral F]
  exact integral_prod_symm _ (ax84_polar_full_integrable F hF)

noncomputable def spatialPhase (p y : avSpatial) : ℂ :=
  Complex.exp (-(↑(2*Real.pi*inner ℝ y p):ℂ)*Complex.I)

theorem ax85_phase_factor (t : ℝ) (y p : avSpatial) :
    avLocalPhase (-(avShellPoint 0 p)) (WithLp.toLp 2 (t,y)) =
      Complex.exp (-(angularFrequency ‖p‖ t)) * spatialPhase p y := by
  unfold avLocalPhase spatialPhase
  rw [inner_neg_right, WithLp.prod_inner_apply]
  change Complex.exp ((↑(2*Real.pi * -(inner ℝ t (avEnergy 0 p) + inner ℝ y p)):ℂ)*Complex.I) = _
  rw [Real.inner_apply, av_massless_energy, ← Complex.exp_add]
  congr 1
  unfold angularFrequency
  push_cast
  ring

theorem ax85_spatial_phase_norm (p y : avSpatial) : ‖spatialPhase p y‖ = 1 := by
  unfold spatialPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem ax85_spatial_phase_zero (p : avSpatial) : spatialPhase p 0 = 1 := by
  simp [spatialPhase]

theorem ax85_spatial_phase_continuous (y : avSpatial) : Continuous (fun p => spatialPhase p y) := by
  unfold spatialPhase
  fun_prop

theorem ax85_spatial_phase_smul (r : ℝ) (p y : avSpatial) :
    spatialPhase (r • p) y = Complex.exp (-angularFrequency r (inner ℝ y p)) := by
  unfold spatialPhase angularFrequency
  rw [inner_smul_right]
  congr 1
  push_cast
  ring

theorem ax85_difference_integrand (e t : ℝ) (y p : avSpatial) :
    dampedWeight e p * avLocalPhase (-(avShellPoint 0 p)) (WithLp.toLp 2 (t,y)) =
    ((avShellWeight 0 p:ℂ)*Complex.exp (-laplaceParameter e t*(‖p‖:ℂ))) * spatialPhase p y := by
  rw [ax85_phase_factor, dampedWeight, ← mul_assoc]
  congr 1
  rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold laplaceParameter angularFrequency
  push_cast
  ring

theorem ax85_difference_integral (e t : ℝ) (y : avSpatial) :
    differenceKernel e (WithLp.toLp 2 (t,y)) =
      ∫ p : avSpatial, ((avShellWeight 0 p:ℂ)*Complex.exp (-laplaceParameter e t*(‖p‖:ℂ))) * spatialPhase p y := by
  unfold differenceKernel
  apply integral_congr_ae
  exact Eventually.of_forall (ax85_difference_integrand e t y)

theorem ax85_difference_integrable (e t : ℝ) (he : 0<e) (y : avSpatial) :
    Integrable (fun p : avSpatial => ((avShellWeight 0 p:ℂ)*Complex.exp (-laplaceParameter e t*(‖p‖:ℂ))) * spatialPhase p y) := by
  apply (ax84_damped_integrable e he).norm.mono'
  · exact (((Complex.continuous_ofReal.measurable.comp (av_shell_weight_measurable 0)).mul
      (show Continuous (fun p : avSpatial => Complex.exp (-laplaceParameter e t*(‖p‖:ℂ))) by fun_prop).measurable).mul
      (ax85_spatial_phase_continuous y).measurable).aestronglyMeasurable
  · exact Eventually.of_forall (fun p => by
      rw [norm_mul, ax85_spatial_phase_norm, mul_one, norm_mul, Complex.norm_exp,
        ax84_damped_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (av_shell_weight_nonnegative 0 p)]
      simp [Complex.mul_re, ax81_laplace_real])

theorem ax85_unit_norm (u : UnitSphere) : ‖(u:avSpatial)‖ = 1 := by
  have h := u.property
  change dist (u : avSpatial) 0 = 1 at h
  rw [dist_zero_right] at h
  exact h

theorem ax85_sphere_radial_norm (r : PositiveRadius) (u : UnitSphere) :
    ‖(r:ℝ) • (u:avSpatial)‖ = (r:ℝ) := by
  have hr : 0 < (r:ℝ) := r.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ax85_unit_norm, mul_one]

noncomputable def angularAverage (r : ℝ) (y : avSpatial) : ℂ :=
  (4*(Real.pi:ℂ))⁻¹ * ∫ u : UnitSphere, spatialPhase (r • (u:avSpatial)) y ∂sphereMeasure

theorem ax85_polar_phase (e t : ℝ) (he : 0<e) (y : avSpatial) :
    differenceKernel e (WithLp.toLp 2 (t,y)) =
      ∫ r : PositiveRadius, (((1/(4*Real.pi*(r:ℝ)):ℝ):ℂ)*Complex.exp (-laplaceParameter e t*(r:ℂ))) *
        (∫ u : UnitSphere, spatialPhase ((r:ℝ) • (u:avSpatial)) y ∂sphereMeasure) ∂radiusMeasure := by
  rw [ax85_difference_integral e t y, ax84_polar_iterated _ (ax85_difference_integrable e t he y)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      dsimp only
      rw [ax83_massless_weight, ax85_sphere_radial_norm]))

-- Algebraic and analytic closure downstream of the explicit scalar angular
-- marginal. This hypothesis is NOT asserted to have been proved in 

def ScalarAngularMarginal : Prop :=
  ∀ (r : ℝ) (y : avSpatial), angularAverage r y =
    (1:ℂ)/2 * ∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency r ‖y‖*(u:ℂ))

theorem ax85_polar_angle_reduced (h : ScalarAngularMarginal) (e t : ℝ)
    (he : 0<e) (y : avSpatial) :
    differenceKernel e (WithLp.toLp 2 (t,y)) =
      ∫ r : PositiveRadius, ((r:ℂ)⁻¹ * Complex.exp (-laplaceParameter e t*(r:ℂ))) *
        ((1:ℂ)/2 * ∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency (r:ℝ) ‖y‖*(u:ℂ))) ∂radiusMeasure := by
  rw [ax85_polar_phase e t he y]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by
    dsimp only
    have hh := h (r:ℝ) y
    unfold angularAverage at hh
    rw [← hh]
    push_cast
    ring)

-- The actual off-cone denominator is a smooth quadratic expression, even
-- at zero spatial separation; no differentiability of the norm is assumed.

noncomputable def minkowskiSquare (z : avSpaceTime) : ℝ := ‖z.ofLp.2‖^2-z.ofLp.1^2

noncomputable def geometricDenominator (z : avSpaceTime) : ℂ :=
  ((4*Real.pi^2*minkowskiSquare z : ℝ):ℂ)

theorem ax85_geometric_denominator (z : avSpaceTime) :
    geometricDenominator z = nullDenominator z.ofLp.1 ‖z.ofLp.2‖ := by
  rw [ax82_null_denominator]
  rfl

theorem ax85_geometric_denominator_zero (z : avSpaceTime) :
    geometricDenominator z = 0 ↔ minkowskiSquare z = 0 := by
  unfold geometricDenominator
  rw [Complex.ofReal_eq_zero]
  have hp : 4*Real.pi^2 ≠ 0 := by positivity
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hp
  · intro h
    rw [h, mul_zero]

theorem ax85_minkowski_square_smul (c : ℝ) (z : avSpaceTime) :
    minkowskiSquare (c • z) = c^2*minkowskiSquare z := by
  unfold minkowskiSquare
  change ‖c • z.ofLp.2‖^2-(c*z.ofLp.1)^2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem ax85_geometric_pole_limit (z : avSpaceTime) (h : minkowskiSquare z ≠ 0) :
    Tendsto (fun e : ℝ => radialPole e z.ofLp.1 ‖z.ofLp.2‖) (𝓝 0)
      (𝓝 (geometricDenominator z)⁻¹) := by
  rw [ax85_geometric_denominator]
  exact ax82_offcone_pole_limit _ _ (fun he => h (sub_eq_zero.mpr he))

theorem ax85b_sphere_mass_real : sphereMeasure.real Set.univ = 4*Real.pi :=
  ax83_sphere_area

theorem ax85b_sphere_mass_complex : (∫ _u : UnitSphere, (1:ℂ) ∂sphereMeasure) = 4*(Real.pi:ℂ) := by
  rw [integral_const]
  change (sphereMeasure.real Set.univ : ℝ) • (1:ℂ) = _
  rw [ax85b_sphere_mass_real, Complex.real_smul]
  push_cast
  ring

theorem ax85b_angular_zero_space (r : ℝ) : angularAverage r (0:avSpatial) = 1 := by
  unfold angularAverage
  simp only [ax85_spatial_phase_zero, ax85b_sphere_mass_complex]
  have hp : 4*(Real.pi:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0<4*Real.pi by positivity))
  exact inv_mul_cancel₀ hp

theorem ax85b_angular_scalar_zero_space (r : ℝ) :
    angularAverage r (0:avSpatial) =
      (1:ℂ)/2 * ∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency r ‖(0:avSpatial)‖*(u:ℂ)) := by
  rw [ax85b_angular_zero_space]
  simp [angularFrequency]
  norm_num

theorem ax85b_radius_density (F : ℝ → ℂ) :
    (∫ r : PositiveRadius, F (r:ℝ) ∂radiusMeasure) =
      ∫ r in Set.Ioi (0:ℝ), r^2 • F r := by
  unfold radiusMeasure Measure.volumeIoiPow
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const 2).ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hh : (fun r : PositiveRadius => (ENNReal.ofReal ((r:ℝ)^2)).toReal • F (r:ℝ)) =
      fun r : PositiveRadius => (r:ℝ)^2 • F (r:ℝ) := by
    funext r
    rw [ENNReal.toReal_ofReal (sq_nonneg (r:ℝ))]
  rw [hh]
  exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r^2 • F r)

noncomputable def scalarRadialDensity (e t R r : ℝ) : ℂ :=
  (r:ℂ)⁻¹ * Complex.exp (-laplaceParameter e t*(r:ℂ)) *
    ((1:ℂ)/2 * ∫ u in (-1:ℝ)..1, Complex.exp (-angularFrequency r R*(u:ℂ)))

theorem ax85b_radial_density_cancel (e t R r : ℝ) (hr : r ≠ 0) :
    r^2 • scalarRadialDensity e t R r = reducedAngular e t R r := by
  unfold scalarRadialDensity reducedAngular
  rw [Complex.real_smul]
  push_cast
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp [hc]

theorem ax85b_radial_density_integral (e t R : ℝ) :
    (∫ r : PositiveRadius, scalarRadialDensity e t R (r:ℝ) ∂radiusMeasure) =
      ∫ r in Set.Ioi (0:ℝ), reducedAngular e t R r := by
  rw [ax85b_radius_density]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  exact ax85b_radial_density_cancel e t R r (ne_of_gt (show 0<r from hr))

-- The following exact formula is conditional ONLY on the same angular
-- marginal as  That marginal is not a theorem of this file.

theorem ax85b_exact_difference (h : ScalarAngularMarginal) (e t : ℝ) (he : 0<e) (y : avSpatial) :
    differenceKernel e (WithLp.toLp 2 (t,y)) = radialPole e t ‖y‖ := by
  rw [ax85_polar_angle_reduced h e t he y]
  change (∫ r : PositiveRadius, scalarRadialDensity e t ‖y‖ (r:ℝ) ∂radiusMeasure) = _
  rw [ax85b_radial_density_integral, ax84_reduced_improper_all e t ‖y‖ he]

noncomputable def pairPole (e : ℝ) (x : avPairSpace) : ℂ :=
  radialPole e (separation x).ofLp.1 ‖(separation x).ofLp.2‖

theorem ax85b_exact_pair_kernel (h : ScalarAngularMarginal) (e : ℝ) (he : 0<e) (x : avPairSpace) :
    regulatedKernel e x = pairPole e x := by
  rw [ax84_kernel_difference]
  unfold pairPole
  have hh := ax85b_exact_difference h e (separation x).ofLp.1 he (separation x).ofLp.2
  exact hh

theorem ax85b_exact_pairing (h : ScalarAngularMarginal) (e : ℝ) (he : 0<e)
    (f : SchwartzMap avPairSpace ℂ) :
    ax81ExpPairing 0 (e/2) f = ∫ x : avPairSpace, pairPole e x * f x := by
  rw [ax84_pairing_configuration e he]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by dsimp only; rw [ax85b_exact_pair_kernel h e he x])

theorem ax85b_pole_distribution_boundary (h : ScalarAngularMarginal) (f : SchwartzMap avPairSpace ℂ)
    (e : ℕ → ℝ) (hp : ∀ n, 0<e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : avPairSpace, pairPole (e n) x * f x) atTop
      (𝓝 (avPairVacuum 0 f)) := by
  have hh := ax84_configuration_boundary f e hp he
  have hfun : (fun n => ∫ x : avPairSpace, regulatedKernel (e n) x * f x) =
      fun n => ∫ x : avPairSpace, pairPole (e n) x * f x := by
    funext n
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only; rw [ax85b_exact_pair_kernel h (e n) (hp n) x])
  rwa [hfun] at hh

theorem ax85b_laplace_norm_lower (e t : ℝ) :
    |2*Real.pi*t| ≤ ‖laplaceParameter e t‖ := by
  simpa only [ax81_laplace_imag] using Complex.abs_im_le_norm (laplaceParameter e t)

theorem ax85b_pole_factor_lower (e t r : ℝ) :
    |4*Real.pi^2*(r^2-t^2)| ≤ ‖laplaceParameter e (t-r)*laplaceParameter e (t+r)‖ := by
  have h1 := ax85b_laplace_norm_lower e (t-r)
  have h2 := ax85b_laplace_norm_lower e (t+r)
  have hh := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul, ← norm_mul] at hh
  have heq : (2*Real.pi*(t-r))*(2*Real.pi*(t+r)) = -(4*Real.pi^2*(r^2-t^2)) := by ring
  rw [heq, abs_neg] at hh
  exact hh

theorem ax85b_pole_uniform_bound (e t r δ : ℝ) (he : 0<e) (hδ : 0<δ)
    (hgap : δ ≤ |4*Real.pi^2*(r^2-t^2)|) : ‖radialPole e t r‖ ≤ δ⁻¹ := by
  rw [ax81_radial_pole_factor e t r he, norm_inv]
  have hh := hgap.trans (ax85b_pole_factor_lower e t r)
  exact (inv_le_inv₀ (lt_of_lt_of_le hδ hh) hδ).2 hh

noncomputable def pairDenominator (x : avPairSpace) : ℂ := geometricDenominator (separation x)

noncomputable def offConeKernel (x : avPairSpace) : ℂ := (pairDenominator x)⁻¹

theorem ax85b_pair_pole_limit (x : avPairSpace) (hx : pairDenominator x ≠ 0) :
    Tendsto (fun e : ℝ => pairPole e x) (𝓝 0) (𝓝 (offConeKernel x)) := by
  apply ax85_geometric_pole_limit
  intro hh
  apply hx
  exact (ax85_geometric_denominator_zero (separation x)).2 hh

theorem ax85b_pair_pole_bound (x : avPairSpace) (e δ : ℝ) (he : 0<e) (hδ : 0<δ)
    (hx : δ ≤ ‖pairDenominator x‖) : ‖pairPole e x‖ ≤ δ⁻¹ := by
  apply ax85b_pole_uniform_bound _ _ _ _ he hδ
  unfold pairDenominator geometricDenominator minkowskiSquare at hx
  rwa [Complex.norm_real, Real.norm_eq_abs] at hx

-- Equality of the off-cone vacuum restriction with its rational density.
-- The explicit positive gap is a property of the support of the test;
-- it is not an extra hypothesis on the vacuum distribution. The remaining
-- angular marginal is still an explicit hypothesis here.

theorem ax85b_offcone_distribution (h : ScalarAngularMarginal) (f : SchwartzMap avPairSpace ℂ)
    (δ : ℝ) (hδ : 0<δ) (hf : ∀ x, f x ≠ 0 → δ ≤ ‖pairDenominator x‖)
    (e : ℕ → ℝ) (hp : ∀ n, 0<e n) (he : Tendsto e atTop (𝓝 0)) :
    avPairVacuum 0 f = ∫ x : avPairSpace, offConeKernel x * f x := by
  have hlim := ax85b_pole_distribution_boundary h f e hp he
  have hlim2 : Tendsto (fun n => ∫ x : avPairSpace, pairPole (e n) x * f x) atTop
      (𝓝 (∫ x : avPairSpace, offConeKernel x * f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : avPairSpace => δ⁻¹ * ‖f x‖)
    · intro n
      have hc : Continuous (regulatedKernel (e n)) := ax84_kernel_continuous (e n) (hp n)
      have hfun : (fun x : avPairSpace => pairPole (e n) x * f x) =
          fun x : avPairSpace => regulatedKernel (e n) x * f x := by
        funext x
        rw [ax85b_exact_pair_kernel h (e n) (hp n) x]
      rw [hfun]
      exact (hc.mul f.continuous).aestronglyMeasurable
    · exact ((f.integrable (μ:=volume)).norm).const_mul δ⁻¹
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : f x = 0
      · simp [hx]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ax85b_pair_pole_bound x (e n) δ (hp n) hδ (hf x hx)) (norm_nonneg _)
    · apply Eventually.of_forall
      intro x
      by_cases hx : f x = 0
      · simp [hx]
      · have hn : pairDenominator x ≠ 0 := by
          intro hz
          have hh := hf x hx
          rw [hz, norm_zero] at hh
          exact (not_le_of_gt hδ) hh
        exact ((ax85b_pair_pole_limit x hn).comp he).mul_const (f x)
  exact tendsto_nhds_unique hlim hlim2

noncomputable def timeProjection : avSpaceTime →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ avSpatial).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).toContinuousLinearMap

noncomputable def spaceProjection : avSpaceTime →L[ℝ] avSpatial :=
  (ContinuousLinearMap.snd ℝ ℝ avSpatial).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).toContinuousLinearMap

theorem ax85c_separation_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) separation :=
  avPairFirst.contDiff.sub avPairSecond.contDiff

theorem ax85c_minkowski_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) minkowskiSquare := by
  change ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
    (fun z : avSpaceTime => ‖spaceProjection z‖^2-(timeProjection z)^2)
  exact (spaceProjection.contDiff.norm_sq ℝ).sub (timeProjection.contDiff.pow 2)

theorem ax85c_pair_denominator_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) pairDenominator := by
  have h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun x : avPairSpace => 4*Real.pi^2*minkowskiSquare (separation x)) :=
    contDiff_const.mul (ax85c_minkowski_smooth.comp ax85c_separation_smooth)
  exact Complex.ofRealCLM.contDiff.comp h

theorem ax85c_pair_denominator_continuous : Continuous pairDenominator :=
  ax85c_pair_denominator_smooth.continuous

theorem ax85c_offcone_smooth_at (x : avPairSpace) (hx : pairDenominator x ≠ 0) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) offConeKernel x :=
  ax85c_pair_denominator_smooth.contDiffAt.inv hx

-- A genuine compactly supported Schwartz cutoff, with a strictly positive
-- lower bound on the denominator throughout its topological support.

theorem ax85c_cutoff_gap (x : avPairSpace) (hx : pairDenominator x ≠ 0) :
    ∃ (f : SchwartzMap avPairSpace ℂ) (δ : ℝ),
      HasCompactSupport (f : avPairSpace → ℂ) ∧ f x = 1 ∧ 0<δ ∧
      ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖ := by
  let δ := ‖pairDenominator x‖/2
  have hn : 0 < ‖pairDenominator x‖ := norm_pos_iff.mpr hx
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hU : IsOpen {y : avPairSpace | δ < ‖pairDenominator y‖} :=
    isOpen_lt continuous_const ax85c_pair_denominator_continuous.norm
  have hxU : x ∈ {y : avPairSpace | δ < ‖pairDenominator y‖} := by
    change δ < ‖pairDenominator x‖
    dsimp [δ]
    linarith
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨f,hf,hfx,hfs⟩ := ax49_cutoff_exists x (R/2) (by positivity)
  refine ⟨f,δ,hf,hfx,hδ,?_⟩
  have hts : tsupport (f : avPairSpace → ℂ) ⊆ Metric.closedBall x (R/2) :=
    closure_minimal (hfs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  intro y hy
  have hyR : y ∈ Metric.ball x R := by
    have hb := hts hy
    rw [Metric.mem_closedBall] at hb
    rw [Metric.mem_ball]
    linarith
  exact le_of_lt (hRU hyR)

-- Smoothness of the cutoff times the pole is global, including at all
-- points of the cone: there the cutoff is identically zero locally.

theorem ax85c_cut_product_smooth (f : SchwartzMap avPairSpace ℂ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun y : avPairSpace => f y * offConeKernel y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport (f : avPairSpace → ℂ)
  · have hn : pairDenominator y ≠ 0 := by
      intro hz
      have hh := hg y hy
      rw [hz,norm_zero] at hh
      exact (not_le_of_gt hδ) hh
    exact f.smooth'.contDiffAt.mul (ax85c_offcone_smooth_at y hn)
  · have hU : (tsupport (f : avPairSpace → ℂ))ᶜ ∈ 𝓝 y :=
      isClosed_closure.isOpen_compl.mem_nhds hy
    have hc : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun _ : avPairSpace => (0:ℂ)) y :=
      contDiff_const.contDiffAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [hU] with z hz
    have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hfz]

noncomputable def cutOffCone (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖) :
    SchwartzMap avPairSpace ℂ :=
  (hf.mul_right (f' := offConeKernel)).toSchwartzMap (ax85c_cut_product_smooth f δ hδ hg)

theorem ax85c_cut_product_eval (f : SchwartzMap avPairSpace ℂ)
    (hf : HasCompactSupport (f : avPairSpace → ℂ)) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖) (x : avPairSpace) :
    cutOffCone f hf δ hδ hg x = f x * offConeKernel x := rfl

-- A concrete positive regulator sequence, rather than an extra existence
-- assumption in the microlocal statement.

theorem ax85c_regulator_sequence : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hn
  exact tendsto_inv_atTop_zero.comp ha

theorem ax85c_offcone_localized_fourier (h : ScalarAngularMarginal)
    (f : SchwartzMap avPairSpace ℂ) (hf : HasCompactSupport (f : avPairSpace → ℂ))
    (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖) (q : avPairSpace) :
    avPairVacuum 0 (avLocalizedTest q f) = FourierTransform.fourier (cutOffCone f hf δ hδ hg) (-q) := by
  have hgap : ∀ x, avLocalizedTest q f x ≠ 0 → δ ≤ ‖pairDenominator x‖ := by
    intro x hx
    apply hg x
    apply subset_closure
    change f x ≠ 0
    intro hz
    apply hx
    rw [av_localized_test_eval, hz, mul_zero]
  rw [ax85b_offcone_distribution h (avLocalizedTest q f) δ hδ hgap
    (fun n : ℕ => ((n:ℝ)+1)⁻¹) (fun n => by positivity) ax85c_regulator_sequence]
  rw [ax84_fourier_phase]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only
    rw [av_localized_test_eval, ax85c_cut_product_eval, neg_neg]
    ring)

theorem ax85c_offcone_rapid (h : ScalarAngularMarginal)
    (f : SchwartzMap avPairSpace ℂ) (hf : HasCompactSupport (f : avPairSpace → ℂ))
    (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ y ∈ tsupport (f : avPairSpace → ℂ), δ ≤ ‖pairDenominator y‖)
    (S : Set avPairSpace) : ax46Rapid (avPairVacuum 0) f S := by
  intro N
  obtain ⟨C,hC,hb⟩ := av_schwartz_decay_uniform
    (FourierTransform.fourier (cutOffCone f hf δ hδ hg)) N
  refine ⟨C,hC,fun q _ => ?_⟩
  rw [ax85c_offcone_localized_fourier h f hf δ hδ hg q]
  simpa [avDecay] using hb (-q)

theorem ax85c_offcone_regular (h : ScalarAngularMarginal) (x k : avPairSpace)
    (hx : pairDenominator x ≠ 0) (hk : k ≠ 0) :
    ax47RegularDirection (avPairVacuum 0) x k := by
  obtain ⟨f,δ,hf,hfx,hδ,hg⟩ := ax85c_cutoff_gap x hx
  refine ⟨f,hf,by rw [hfx]; exact one_ne_zero,{0}ᶜ,?_,?_,?_,?_,?_⟩
  · exact (isClosed_singleton : IsClosed ({0}:Set avPairSpace)).isOpen_compl
  · exact hk
  · simp
  · intro q hq t ht
    change t • q ≠ 0
    exact smul_ne_zero (ne_of_gt ht) (show q ≠ 0 from hq)
  · exact ax85c_offcone_rapid h f hf δ hδ hg _

theorem ax85c_wavefront_base_null (h : ScalarAngularMarginal) (x k : avPairSpace)
    (hk : (x,k) ∈ ax47Wavefront (avPairVacuum 0)) : minkowskiSquare (separation x) = 0 := by
  change k ≠ 0 ∧ ¬ ax47RegularDirection (avPairVacuum 0) x k at hk
  by_contra hx
  have hd : pairDenominator x ≠ 0 := fun hz => hx ((ax85_geometric_denominator_zero _).mp hz)
  exact hk.2 (ax85c_offcone_regular h x k hd hk.1)

abbrev Transverse := EuclideanSpace ℝ (Fin 2)

noncomputable def transversePart (x : avSpatial) : Transverse :=
  (WithLp.equiv 2 _).symm (fun j : Fin 2 => x j.succ)

noncomputable def axialSplit : avSpatial ≃ᵐ ℝ × Transverse :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem ax86_axial_split_apply (x : avSpatial) : axialSplit x = (x 0,transversePart x) := rfl

theorem ax86_axial_split_preserving : MeasurePreserving axialSplit := by
  have h₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have h₂ := (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
      (PiLp.volume_preserving_toLp (Fin 2))
  exact h₂.comp h₁

theorem ax86_axial_inner (x y : avSpatial) :
    inner ℝ x y = x 0 * y 0 + inner ℝ (transversePart x) (transversePart y) := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  simp [transversePart,mul_comm]

theorem ax86_axial_norm (x : avSpatial) : ‖x‖^2 = (x 0)^2+‖transversePart x‖^2 := by
  have h := ax86_axial_inner x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  simpa only [pow_two] using h

theorem ax86_align_unit (p : UnitSphere) :
    ∃ R : avSpatial ≃ₗᵢ[ℝ] avSpatial, R (p:avSpatial) = EuclideanSpace.single 0 (1:ℝ) := by
  let v : avSpatial := EuclideanSpace.single 0 (1:ℝ)
  have hv : ‖(p:avSpatial)‖ = ‖v‖ := by rw [ax85_unit_norm]; simp [v]
  refine ⟨(ℝ ∙ ((p:avSpatial)-v))ᗮ.reflection,?_⟩
  exact Submodule.reflection_sub hv

noncomputable def sphereHeight (p : avSpatial) (u : UnitSphere) : ℝ := inner ℝ p (u:avSpatial)

def positiveCap (p : avSpatial) (c : ℝ) : Set UnitSphere := {u | c < sphereHeight p u}

def solidCap (p : avSpatial) (c : ℝ) : Set avSpatial :=
  {x | ‖x‖ < 1 ∧ c*‖x‖ < inner ℝ p x}

theorem ax86_height_continuous (p : avSpatial) : Continuous (sphereHeight p) :=
  continuous_const.inner continuous_subtype_val

theorem ax86_height_bound (p u : UnitSphere) : |sphereHeight (p:avSpatial) u| ≤ 1 := by
  have h := abs_real_inner_le_norm (p:avSpatial) (u:avSpatial)
  rw [ax85_unit_norm p,ax85_unit_norm u,mul_one] at h
  exact h

theorem ax86_cap_measurable (p : avSpatial) (c : ℝ) : MeasurableSet (positiveCap p c) :=
  (isOpen_lt continuous_const (ax86_height_continuous p)).measurableSet

theorem ax86_solid_measurable (p : avSpatial) (c : ℝ) : MeasurableSet (solidCap p c) :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))).measurableSet

noncomputable def unitDirection (x : avSpatial) (hx : x ≠ 0) : UnitSphere :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

theorem ax86_direction_restore (x : avSpatial) (hx : x ≠ 0) :
    ‖x‖ • (unitDirection x hx : avSpatial) = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem ax86_height_factor (y : avSpatial) (hy : y ≠ 0) (u : UnitSphere) :
    inner ℝ y (u:avSpatial) = ‖y‖ * sphereHeight (unitDirection y hy : avSpatial) u := by
  change inner ℝ y (u:avSpatial) = ‖y‖ * inner ℝ (‖y‖⁻¹ • y) (u:avSpatial)
  rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_mul]

-- This equality uses the actual open radial cone in the definition of toSphere.

theorem ax86_cap_cone (p : avSpatial) (c : ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' positiveCap p c : Set avSpatial) = solidCap p c := by
  ext x
  constructor
  · rintro ⟨a,ha,_,⟨u,hu,rfl⟩,rfl⟩
    change c < inner ℝ p (u:avSpatial) at hu
    change ‖a • (u:avSpatial)‖ < 1 ∧ c*‖a • (u:avSpatial)‖ < inner ℝ p (a • (u:avSpatial))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha.1,ax85_unit_norm u,mul_one,real_inner_smul_right]
    exact ⟨ha.2,by nlinarith [mul_pos ha.1 (sub_pos.mpr hu)]⟩
  · intro hx
    change ‖x‖<1 ∧ c*‖x‖ < inner ℝ p x at hx
    have hn : x ≠ 0 := by
      intro h
      rw [h] at hx
      simp at hx
    let u := unitDirection x hn
    refine ⟨‖x‖,⟨norm_pos_iff.mpr hn,hx.1⟩,(u:avSpatial),⟨u,?_,rfl⟩,ax86_direction_restore x hn⟩
    change c < sphereHeight p u
    change c < inner ℝ p (‖x‖⁻¹ • x)
    rw [real_inner_smul_right,← div_eq_inv_mul,lt_div_iff₀ (norm_pos_iff.mpr hn)]
    exact hx.2

noncomputable def axialSection (c z : ℝ) : ℝ := min (1-z^2) ((z/c)^2-z^2)

theorem ax86_axial_section_nonnegative (c z : ℝ) (hc : 0 < c) (hc1 : c≤1)
    (hz : 0 ≤ z) (hz1 : z≤1) : 0 ≤ axialSection c z := by
  have hdiv : z ≤ z/c := (le_div_iff₀ hc).mpr (by nlinarith [mul_nonneg hz (sub_nonneg.mpr hc1)])
  have hsq : z^2≤(z/c)^2 := (sq_le_sq₀ hz (div_nonneg hz hc.le)).mpr hdiv
  have hsq1 : z^2≤(1:ℝ)^2 := (sq_le_sq₀ hz zero_le_one).mpr hz1
  unfold axialSection
  exact le_min (by nlinarith) (sub_nonneg.mpr hsq)

theorem ax86_axial_slice_ball (c z : ℝ) (hc : 0 < c) (hz : 0 < z) :
    {v : Transverse | z^2+‖v‖^2<1 ∧ c*Real.sqrt (z^2+‖v‖^2) < z} =
      ball 0 (Real.sqrt (axialSection c z)) := by
  ext v
  rw [mem_ball_zero_iff]
  have hs : 0 ≤ z^2+‖v‖^2 := by positivity
  have hzdiv : 0 < z/c := div_pos hz hc
  have he : c*Real.sqrt (z^2+‖v‖^2) < z ↔ z^2+‖v‖^2<(z/c)^2 := by
    rw [mul_comm c,← lt_div_iff₀ hc,← sq_lt_sq₀ (Real.sqrt_nonneg _) hzdiv.le,Real.sq_sqrt hs]
  simp only [mem_ofPred_eq,he,Real.lt_sqrt (norm_nonneg v),axialSection,lt_min_iff]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,by linarith⟩

theorem ax86_axial_slice_volume (c z : ℝ) (hc : 0 < c) (hc1 : c≤1) (hz : z∈Ioo (0:ℝ) 1) :
    (volume : Measure Transverse) {v | z^2+‖v‖^2<1 ∧ c*Real.sqrt (z^2+‖v‖^2) < z} =
      ENNReal.ofReal (Real.pi * axialSection c z) := by
  rw [ax86_axial_slice_ball c z hc hz.1,EuclideanSpace.volume_ball_fin_two]
  have h := ax86_axial_section_nonnegative c z hc hc1 hz.1.le hz.2.le
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt h,mul_comm Real.pi,ENNReal.ofReal_mul h]

theorem ax86_axial_slice_empty (c z : ℝ) (hc : 0 < c) (hz : z∉Ioo (0:ℝ) 1) :
    {v : Transverse | z^2+‖v‖^2<1 ∧ c*Real.sqrt (z^2+‖v‖^2) < z} = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  change z^2+‖v‖^2<1 ∧ c*Real.sqrt (z^2+‖v‖^2) < z at hv
  have hz0 : 0 < z := lt_of_le_of_lt (by positivity) hv.2
  have hz1 : z<1 := by nlinarith [sq_nonneg ‖v‖,sq_nonneg (z-1)]
  exact hz ⟨hz0,hz1⟩

-- Haar-preserving rotation followed by a genuine product decomposition.

theorem ax86_solid_slices (p : UnitSphere) (c : ℝ) (hc : 0 < c) (hc1 : c≤1) :
    (volume : Measure avSpatial) (solidCap (p:avSpatial) c) =
      ∫⁻ z in Ioo (0:ℝ) 1, ENNReal.ofReal (Real.pi*axialSection c z) := by
  obtain ⟨R,hR⟩ := ax86_align_unit p
  let G := axialSplit.symm
  have hpres := R.symm.measurePreserving.comp ax86_axial_split_preserving.symm
  have hm := ax86_solid_measurable (p:avSpatial) c
  rw [← hpres.measure_preimage hm.nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_apply (hpres.measurable hm),← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro z
  have hs (v : Transverse) : (z,v) ∈ (R.symm ∘ G) ⁻¹' solidCap (p:avSpatial) c ↔
      z^2+‖v‖^2<1 ∧ c*Real.sqrt (z^2+‖v‖^2) < z := by
    have hg : axialSplit (G (z,v)) = (z,v) := axialSplit.apply_symm_apply _
    rw [ax86_axial_split_apply] at hg
    have h0 : G (z,v) 0 = z := congrArg Prod.fst hg
    have h1 : transversePart (G (z,v)) = v := congrArg Prod.snd hg
    have hn := ax86_axial_norm (G (z,v))
    rw [h0,h1] at hn
    have hroot : Real.sqrt (z^2+‖v‖^2) = ‖G (z,v)‖ := by
      rw [← hn,Real.sqrt_sq (norm_nonneg _)]
    have hi : inner ℝ (p:avSpatial) (R.symm (G (z,v))) = z := by
      rw [← R.inner_map_map,R.apply_symm_apply,hR,EuclideanSpace.inner_single_left,h0]
      simp
    change (‖R.symm (G (z,v))‖<1 ∧ c*‖R.symm (G (z,v))‖ < inner ℝ (p:avSpatial) (R.symm (G (z,v)))) ↔ _
    rw [R.symm.norm_map,hi,hroot,← hn]
    simp [sq_lt_one_iff_abs_lt_one,abs_of_nonneg (norm_nonneg (G (z,v)))]
  change (volume : Measure Transverse) {v | (z,v) ∈ (R.symm ∘ G) ⁻¹' solidCap (p:avSpatial) c} = _
  simp_rw [hs]
  by_cases hz : z∈Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem hz,ax86_axial_slice_volume c z hc hc1 hz]
  · rw [Set.indicator_of_notMem hz,ax86_axial_slice_empty c z hc hz,measure_empty]

theorem ax86_axial_section_low (c z : ℝ) (hc : 0 < c) (hz : 0 ≤ z) (hzc : z ≤ c) :
    axialSection c z = (c⁻¹^2-1)*z^2 := by
  have hdiv : z/c≤1 := (div_le_one hc).mpr hzc
  have hs : (z/c)^2≤(1:ℝ)^2 := (sq_le_sq₀ (div_nonneg hz hc.le) zero_le_one).mpr hdiv
  rw [axialSection,min_eq_right (by linarith),div_eq_mul_inv]
  ring

theorem ax86_axial_section_high (c z : ℝ) (hc : 0 < c) (hcz : c ≤ z) :
    axialSection c z = 1-z^2 := by
  have hdiv : 1 ≤ z/c := (one_le_div hc).mpr hcz
  have hs : (1:ℝ)^2≤(z/c)^2 := (sq_le_sq₀ zero_le_one (zero_le_one.trans hdiv)).mpr hdiv
  exact min_eq_left (by linarith)

theorem ax86_axial_section_integral (c : ℝ) (hc : 0 < c) (hc1 : c≤1) :
    (∫ z in (0:ℝ)..1, axialSection c z) = (2/3)*(1-c) := by
  have H : Continuous (axialSection c) := by unfold axialSection; fun_prop
  have ha : (∫ z in (0:ℝ)..c, axialSection c z) = (c⁻¹^2-1)*(c^3/3) := by
    calc
      _ = ∫ z in (0:ℝ)..c, (c⁻¹^2-1)*z^2 := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hc.le] at hz
        exact ax86_axial_section_low c z hc hz.1 hz.2
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num
  have hb : (∫ z in c..1, axialSection c z) = (1-c)-(1-c^3)/3 := by
    calc
      _ = ∫ z in c..1, 1-z^2 := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hc1] at hz
        exact ax86_axial_section_high c z hc hz.1
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun z : ℝ => z^2)
          (continuous_const.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),integral_pow,intervalIntegral.integral_const]
        norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (H.intervalIntegrable 0 c) (H.intervalIntegrable c 1),ha,hb]
  field_simp [hc.ne']
  ring

-- The cap area is computed rather than introduced as a hypothesis.

theorem ax86_positive_cap_area (p : UnitSphere) (c : ℝ) (hc : 0 < c) (hc1 : c≤1) :
    sphereMeasure (positiveCap (p:avSpatial) c) = ENNReal.ofReal (2*Real.pi*(1-c)) := by
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ (ax86_cap_measurable _ _),ax86_cap_cone,ax86_solid_slices p c hc hc1]
  have hcont : Continuous (fun z : ℝ => Real.pi*axialSection c z) := by unfold axialSection; fun_prop
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable 0 1).1,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,ax86_axial_section_integral c hc hc1]
  · rw [ax83_dim]
    norm_num only [Nat.cast_ofNat]
    rw [← ENNReal.ofReal_ofNat (n:=3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg Real.pi_pos.le (ax86_axial_section_nonnegative c z hc hc1 hz.1.le hz.2)

theorem ax86_positive_cap_real (p : UnitSphere) (c : ℝ) (hc : 0 < c) (hc1 : c≤1) :
    sphereMeasure.real {u : UnitSphere | c < sphereHeight (p:avSpatial) u} = 2*Real.pi*(1-c) := by
  change (sphereMeasure (positiveCap (p:avSpatial) c)).toReal = _
  rw [ax86_positive_cap_area p c hc hc1,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hc1))]

noncomputable def antipode (p : UnitSphere) : UnitSphere :=
  ⟨-(p:avSpatial),by rw [mem_sphere_zero_iff_norm,norm_neg,ax85_unit_norm p]⟩

theorem ax86_height_antipode (p u : UnitSphere) :
    sphereHeight (antipode p:avSpatial) u = -sphereHeight (p:avSpatial) u := by
  change inner ℝ (-(p:avSpatial)) (u:avSpatial) = -inner ℝ (p:avSpatial) (u:avSpatial)
  rw [inner_neg_left]

-- The equator is not discarded by assumption; its area is controlled by
-- one-sided limits of genuine positive-height caps.

theorem ax86_hemisphere_lower (p : UnitSphere) :
    2*Real.pi ≤ sphereMeasure.real {u : UnitSphere | 0 < sphereHeight (p:avSpatial) u} := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  have hc : Continuous (fun s : ℝ => 2*Real.pi*(1-s)) := by fun_prop
  have hl : Tendsto (fun s : ℝ => 2*Real.pi*(1-s)) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi)) := by
    have ht := hc.continuousAt (x:=0)
    simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs h1
  rw [← ax86_positive_cap_real p s (show 0 < s from hs) h1.le]
  exact measureReal_mono (fun u hu => lt_trans (show 0 < s from hs) hu)

theorem ax86_positive_closed_cap (p : UnitSphere) (c : ℝ) (hc : 0 < c) (hc1 : c≤1) :
    sphereMeasure.real {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} = 2*Real.pi*(1-c) := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  apply le_antisymm
  · have hcont : Continuous (fun s : ℝ => 2*Real.pi*(1-s)) := by fun_prop
    have hlim : Tendsto (fun s : ℝ => 2*Real.pi*(1-s)) (𝓝[<] c) (𝓝 (2*Real.pi*(1-c))) :=
      (hcont.continuousAt (x:=c)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hc)] with s hs hs0
    rw [← ax86_positive_cap_real p s hs0 ((show s < c from hs).le.trans hc1)]
    exact measureReal_mono (fun u hu => lt_of_lt_of_le (show s < c from hs) hu)
  · rw [← ax86_positive_cap_real p c hc hc1]
    exact measureReal_mono (fun u hu => by
      exact le_of_lt (show c < sphereHeight (p : avSpatial) u from hu))

theorem ax86_cap_complement (p : UnitSphere) (c : ℝ) :
    sphereMeasure.real {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} +
      sphereMeasure.real {u : UnitSphere | -c < sphereHeight (antipode p:avSpatial) u} = 4*Real.pi := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  have he : {u : UnitSphere | -c < sphereHeight (antipode p:avSpatial) u} =
      {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u}ᶜ := by
    ext u
    simp [ax86_height_antipode]
  rw [he,measureReal_add_measureReal_compl (measurableSet_le measurable_const (ax86_height_continuous _).measurable),ax85b_sphere_mass_real]

theorem ax86_closed_cap (p : UnitSphere) (c : ℝ) (hc : -1 ≤ c) (hc1 : c≤1) :
    sphereMeasure.real {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} = 2*Real.pi*(1-c) := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  rcases lt_trichotomy c 0 with h|h|h
  · have he := ax86_cap_complement p c
    rw [ax86_positive_cap_real (antipode p) (-c) (neg_pos.mpr h) (by linarith)] at he
    linarith
  · subst c
    have he := ax86_cap_complement p 0
    have h1 := ax86_hemisphere_lower p
    have h2 := ax86_hemisphere_lower (antipode p)
    have h3 : sphereMeasure.real {u : UnitSphere | 0 < sphereHeight (p:avSpatial) u}≤
        sphereMeasure.real {u : UnitSphere | 0 ≤ sphereHeight (p:avSpatial) u} :=
      measureReal_mono (fun u hu => by
        exact le_of_lt (show 0 < sphereHeight (p : avSpatial) u from hu))
    simp only [neg_zero,sub_zero,mul_one] at he ⊢
    linarith
  · exact ax86_positive_closed_cap p c h hc1

-- Exact push-forward of the surface measure to the height interval.

theorem ax86_height_law (p : UnitSphere) :
    sphereMeasure.map (sphereHeight (p:avSpatial)) =
      ENNReal.ofReal (2*Real.pi) • (volume : Measure ℝ).restrict (Icc (-1:ℝ) 1) := by
  let : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  apply Measure.ext_of_Ici
  intro c
  rw [Measure.map_apply (ax86_height_continuous _).measurable measurableSet_Ici,
    smul_apply,Measure.restrict_apply measurableSet_Ici]
  change sphereMeasure {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} =
    ENNReal.ofReal (2*Real.pi) * volume (Ici c ∩ Icc (-1:ℝ) 1)
  have hI : Ici c ∩ Icc (-1:ℝ) 1 = Icc (max c (-1)) 1 := by
    ext z
    simp [and_left_comm,and_comm]
  rw [hI,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi),
    ← ENNReal.ofReal_toReal (measure_ne_top sphereMeasure {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u})]
  by_cases hlow : c < -1
  · have hU : {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} = univ :=
      eq_univ_of_forall (fun u => hlow.le.trans (abs_le.mp (ax86_height_bound p u)).1)
    rw [hU,← measureReal_def,ax85b_sphere_mass_real,max_eq_right hlow.le]
    congr 1
    ring
  · have hc : -1 ≤ c := le_of_not_gt hlow
    rw [max_eq_left hc]
    by_cases hhi : c≤1
    · rw [← measureReal_def,ax86_closed_cap p c hc hhi]
    · have hE : {u : UnitSphere | c ≤ sphereHeight (p:avSpatial) u} = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        exact hhi (hu.trans (abs_le.mp (ax86_height_bound p u)).2)
      have hnon : 2*Real.pi*(1-c)≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp [hE,ENNReal.ofReal_eq_zero.mpr hnon]

theorem ax86_height_integral (p : UnitSphere) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ u : UnitSphere, F (sphereHeight (p:avSpatial) u) ∂sphereMeasure) =
      (2*(Real.pi:ℂ)) * ∫ s in (-1:ℝ)..1, F s := by
  calc
    _ = ∫ s : ℝ, F s ∂(sphereMeasure.map (sphereHeight (p:avSpatial))) :=
      (integral_map (ax86_height_continuous _).measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [ax86_height_law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤2*Real.pi),
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
      simp [Complex.real_smul]

-- The angular hypothesis of AX85 is now the conclusion of an independent
-- measure-theoretic proof, not an axiom, argument or renamed assumption.

theorem ax86_scalar_angular_marginal : ScalarAngularMarginal := by
  intro r y
  by_cases hy : y=0
  · subst y
    exact ax85b_angular_scalar_zero_space r
  let p := unitDirection y hy
  let F : ℝ → ℂ := fun s => Complex.exp (-angularFrequency r ‖y‖*(s:ℂ))
  have hF : Continuous F := by unfold F; fun_prop
  have hf : (fun u : UnitSphere => spatialPhase (r • (u:avSpatial)) y) =
      fun u : UnitSphere => F (sphereHeight (p:avSpatial) u) := by
    funext u
    rw [ax85_spatial_phase_smul,ax86_height_factor y hy u]
    dsimp [F,p]
    congr 1
    unfold angularFrequency
    push_cast
    ring
  unfold angularAverage
  rw [hf,ax86_height_integral p F hF]
  change (4*(Real.pi:ℂ))⁻¹ * ((2*(Real.pi:ℂ)) * ∫ s in (-1:ℝ)..1, F s) = _
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  have hcoef : (4*(Real.pi:ℂ))⁻¹ * (2*(Real.pi:ℂ)) = (1:ℂ)/2 := by
    field_simp [hpi]
    ring
  rw [← mul_assoc,hcoef]

-- All of the previously conditional physical endpoints now use the
-- constructed angular theorem, with no angular premise in their signatures.

theorem ax86_exact_pair_kernel (e : ℝ) (he : 0 < e) (x : avPairSpace) :
    regulatedKernel e x = pairPole e x :=
  ax85b_exact_pair_kernel ax86_scalar_angular_marginal e he x

theorem ax86_exact_pairing (e : ℝ) (he : 0 < e) (f : SchwartzMap avPairSpace ℂ) :
    ax81ExpPairing 0 (e/2) f = ∫ x : avPairSpace, pairPole e x * f x :=
  ax85b_exact_pairing ax86_scalar_angular_marginal e he f

theorem ax86_pole_boundary (f : SchwartzMap avPairSpace ℂ) (e : ℕ → ℝ)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : avPairSpace, pairPole (e n) x * f x) atTop
      (𝓝 (avPairVacuum 0 f)) :=
  ax85b_pole_distribution_boundary ax86_scalar_angular_marginal f e hp he

theorem ax86_wavefront_base_null (x k : avPairSpace) (hk : (x,k)∈ax47Wavefront (avPairVacuum 0)) :
    minkowskiSquare (separation x)=0 :=
  ax85c_wavefront_base_null ax86_scalar_angular_marginal x k hk

theorem ax87_time_roots_null (a r : ℝ) :
    (volume : Measure ℝ) {t | r^2-(t-a)^2=0} = 0 := by
  have hs : {t : ℝ | r^2-(t-a)^2=0} ⊆ {a+r,a-r} := by
    intro t ht
    change r^2-(t-a)^2=0 at ht
    have hh : (t-a-r)*(t-a+r)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · have : t=a+r := by linarith
      simp [this]
    · have : t=a-r := by linarith
      simp [this]
  apply measure_mono_null hs
  rw [show ({a+r,a-r} : Set ℝ) = {a+r} ∪ {a-r} by
    ext t
    simp [or_comm]]
  exact measure_union_null (measure_singleton _) (measure_singleton _)

theorem ax87_flat_cone_null (b : avSpaceTime) :
    (volume : Measure (ℝ × avSpatial))
      {v | ‖v.2-b.ofLp.2‖^2-(v.1-b.ofLp.1)^2=0} = 0 := by
  let S : Set (ℝ × avSpatial) := {v | ‖v.2-b.ofLp.2‖^2-(v.1-b.ofLp.1)^2=0}
  have hc : Continuous (fun v : ℝ × avSpatial => ‖v.2-b.ofLp.2‖^2-(v.1-b.ofLp.1)^2) := by fun_prop
  have hm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  change ((volume : Measure ℝ).prod (volume : Measure avSpatial)) S=0
  rw [Measure.prod_apply_symm hm]
  have h : (fun y : avSpatial => (volume : Measure ℝ) ((fun t : ℝ => (t,y)) ⁻¹' S)) = fun _ => 0 := by
    funext y
    exact ax87_time_roots_null b.ofLp.1 ‖y-b.ofLp.2‖
  rw [h,lintegral_zero]

theorem ax87_translated_cone_null (b : avSpaceTime) :
    (volume : Measure avSpaceTime) {a | minkowskiSquare (a-b)=0} = 0 := by
  let S : Set (ℝ × avSpatial) := {v | ‖v.2-b.ofLp.2‖^2-(v.1-b.ofLp.1)^2=0}
  have hc : Continuous (fun v : ℝ × avSpatial => ‖v.2-b.ofLp.2‖^2-(v.1-b.ofLp.1)^2) := by fun_prop
  have hm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  have hp := WithLp.volume_preserving_ofLp ℝ avSpatial
  have h := ax87_flat_cone_null b
  change (volume : Measure (ℝ × avSpatial)) S=0 at h
  rw [← hp.map_eq,Measure.map_apply hp.measurable hm] at h
  exact h

theorem ax87_flat_pair_cone_null :
    (volume : Measure (avSpaceTime × avSpaceTime)) {v | minkowskiSquare (v.2-v.1)=0} = 0 := by
  let S : Set (avSpaceTime × avSpaceTime) := {v | minkowskiSquare (v.2-v.1)=0}
  have hc : Continuous (fun v : avSpaceTime × avSpaceTime => minkowskiSquare (v.2-v.1)) :=
    ax85c_minkowski_smooth.continuous.comp (continuous_snd.sub continuous_fst)
  have hm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  change ((volume : Measure avSpaceTime).prod (volume : Measure avSpaceTime)) S=0
  apply Measure.measure_prod_null_of_ae_null hm
  exact Eventually.of_forall (fun a => ax87_translated_cone_null a)

theorem ax87_minkowski_neg (z : avSpaceTime) : minkowskiSquare (-z)=minkowskiSquare z := by
  unfold minkowskiSquare
  change ‖-z.ofLp.2‖^2-(-z.ofLp.1)^2= _
  rw [norm_neg,neg_sq]

theorem ax87_pair_cone_null :
    (volume : Measure avPairSpace) {x | minkowskiSquare (separation x)=0} = 0 := by
  let S : Set (avSpaceTime × avSpaceTime) := {v | minkowskiSquare (v.2-v.1)=0}
  have hc : Continuous (fun v : avSpaceTime × avSpaceTime => minkowskiSquare (v.2-v.1)) :=
    ax85c_minkowski_smooth.continuous.comp (continuous_snd.sub continuous_fst)
  have hm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  have hp := WithLp.volume_preserving_ofLp avSpaceTime avSpaceTime
  have h := ax87_flat_pair_cone_null
  change (volume : Measure (avSpaceTime × avSpaceTime)) S=0 at h
  rw [← hp.map_eq,Measure.map_apply hp.measurable hm] at h
  have he : WithLp.ofLp ⁻¹' S = {x : avPairSpace | minkowskiSquare (separation x)=0} := by
    ext x
    change minkowskiSquare (avPairSecond x-avPairFirst x)=0 ↔ minkowskiSquare (avPairFirst x-avPairSecond x)=0
    rw [← neg_sub,ax87_minkowski_neg]
  rw [he] at h
  exact h

theorem ax87_denominator_ae_nonzero : ∀ᵐ x : avPairSpace ∂volume, pairDenominator x≠0 := by
  have h := ax87_pair_cone_null
  rw [ae_iff]
  simpa only [not_not, pairDenominator, ax85_geometric_denominator_zero] using h

-- The regulator multiplied by the actual geometric denominator is bounded
-- by one, including on the null cone itself.

theorem ax87_denominator_pole_bound (e : ℝ) (he : 0<e) (x : avPairSpace) :
    ‖pairDenominator x * pairPole e x‖ ≤ 1 := by
  let z := separation x
  let t := z.ofLp.1
  let r := ‖z.ofLp.2‖
  change ‖geometricDenominator z * radialPole e t r‖≤1
  rw [norm_mul,ax81_radial_pole_factor e t r he,norm_inv]
  have hh : ‖geometricDenominator z‖≤‖laplaceParameter e (t-r)*laplaceParameter e (t+r)‖ := by
    unfold geometricDenominator minkowskiSquare
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ax85b_pole_factor_lower e t r
  have hn : 0<‖laplaceParameter e (t-r)*laplaceParameter e (t+r)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (ax81_laplace_ne _ _ he) (ax81_laplace_ne _ _ he))
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ hn).2 (by simpa using hh)

theorem ax87_denominator_growth : Function.HasTemperateGrowth pairDenominator := by
  let s : avPairSpace →L[ℝ] avSpaceTime := avPairFirst-avPairSecond
  have ht := (timeProjection.comp s).hasTemperateGrowth.fun_pow 2
  have hs := (Function.hasTemperateGrowth_norm_sq avSpatial).comp (spaceProjection.comp s).hasTemperateGrowth
  have h := (Function.HasTemperateGrowth.const (4*Real.pi^2)).fun_mul (hs.fun_sub ht)
  exact Complex.hasTemperateGrowth_ofReal.comp h

noncomputable def denominatorTest (f : SchwartzMap avPairSpace ℂ) : SchwartzMap avPairSpace ℂ :=
  SchwartzMap.smulLeftCLM ℂ pairDenominator f

theorem ax87_denominator_test_eval (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace) :
    denominatorTest f x=pairDenominator x*f x := by
  unfold denominatorTest
  simp [SchwartzMap.smulLeftCLM_apply_apply ax87_denominator_growth,smul_eq_mul]

theorem ax87_denominator_boundary (f : SchwartzMap avPairSpace ℂ) (e : ℕ → ℝ)
    (hp : ∀ n,0<e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : avPairSpace, pairPole (e n) x*denominatorTest f x) atTop
      (𝓝 (∫ x : avPairSpace, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : avPairSpace => ‖f x‖)
  · intro n
    have hc : Continuous (pairPole (e n)) := by
      have hh : pairPole (e n)=regulatedKernel (e n) := by
        funext x
        exact (ax86_exact_pair_kernel (e n) (hp n) x).symm
      rw [hh]
      exact ax84_kernel_continuous (e n) (hp n)
    exact (hc.mul (denominatorTest f).continuous).aestronglyMeasurable
  · exact (f.integrable (μ:=volume)).norm
  · intro n
    apply Eventually.of_forall
    intro x
    rw [ax87_denominator_test_eval,← mul_assoc,mul_comm (pairPole (e n) x) (pairDenominator x),norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ax87_denominator_pole_bound (e n) (hp n) x)
  · filter_upwards [ax87_denominator_ae_nonzero] with x hx
    have hh := ((ax85b_pair_pole_limit x hx).comp he).mul_const (denominatorTest f x)
    rw [ax87_denominator_test_eval,offConeKernel,← mul_assoc,inv_mul_cancel₀ hx,one_mul] at hh
    simpa only [Function.comp_apply, ax87_denominator_test_eval] using hh

-- Global distributional identity D W = 1, not merely the off-cone formula.

theorem ax87_denominator_distribution (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum 0 (denominatorTest f)=∫ x : avPairSpace, f x := by
  let e : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hp : ∀ n,0<e n := fun n => by dsimp [e]; positivity
  exact tendsto_nhds_unique
    (ax86_pole_boundary (denominatorTest f) e hp ax85c_regulator_sequence)
    (ax87_denominator_boundary f e hp ax85c_regulator_sequence)

-- Geometry of conormals in the Euclidean identification of the cotangent
-- coordinates used by avLocalizedTest (positive modulation convention).

noncomputable def timeFlip (z : avSpaceTime) : avSpaceTime :=
  WithLp.toLp 2 (z.ofLp.1,-z.ofLp.2)

def FutureNull (q : avSpaceTime) : Prop := q.ofLp.1=‖q.ofLp.2‖ ∧ q≠0

def Aligned (z q : avSpaceTime) : Prop := z.ofLp.1 • q.ofLp.2 = -(q.ofLp.1 • z.ofLp.2)

def HadamardRelation : Set (avPairSpace × avPairSpace) :=
  {p | p.2≠0 ∧ minkowskiSquare (separation p.1)=0 ∧
    avPairFirst p.2+avPairSecond p.2=0 ∧ FutureNull (avPairFirst p.2) ∧
    Aligned (separation p.1) (avPairFirst p.2)}

theorem ax87_pair_ext (a b : avPairSpace) (h₁ : avPairFirst a=avPairFirst b)
    (h₂ : avPairSecond a=avPairSecond b) : a=b := by
  apply (WithLp.equiv 2 (avSpaceTime × avSpaceTime)).injective
  exact Prod.ext h₁ h₂

theorem ax87_spacetime_ext (a b : avSpaceTime) (h₁ : a.ofLp.1=b.ofLp.1)
    (h₂ : a.ofLp.2=b.ofLp.2) : a=b := by
  apply (WithLp.equiv 2 (ℝ × avSpatial)).injective
  exact Prod.ext h₁ h₂

theorem ax87_antidiagonal_embed (k : avPairSpace) (h : avPairFirst k+avPairSecond k=0) :
    k=avPairEmbed (avPairFirst k) := by
  apply ax87_pair_ext
  · rw [av_pair_first]
  · rw [av_pair_second]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

theorem ax87_antidiagonal_first_ne (k : avPairSpace) (hk : k≠0)
    (h : avPairFirst k+avPairSecond k=0) : avPairFirst k≠0 := by
  intro hz
  have he := ax87_antidiagonal_embed k h
  rw [hz] at he
  apply hk
  exact he.trans (by simp [avPairEmbed])

theorem ax87_future_time_pos (q : avSpaceTime) (hq : FutureNull q) : 0<q.ofLp.1 := by
  rw [hq.1]
  apply norm_pos_iff.mpr
  intro hz
  apply hq.2
  apply ax87_spacetime_ext
  · change q.ofLp.1 = 0
    rw [hq.1,hz,norm_zero]
  · exact hz

theorem ax87_null_time_ne (z : avSpaceTime) (hz : minkowskiSquare z=0) (hn : z≠0) : z.ofLp.1≠0 := by
  intro ht
  have hs : ‖z.ofLp.2‖^2=0 := by
    change ‖z.ofLp.2‖^2-z.ofLp.1^2=0 at hz
    rw [ht, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hz
    exact hz
  have hs' : z.ofLp.2=0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg z.ofLp.2]
  apply hn
  exact ax87_spacetime_ext z 0 ht hs'

theorem ax87_aligned_iff_ray (z q : avSpaceTime) (ht : z.ofLp.1≠0) :
    Aligned z q ↔ q=(q.ofLp.1/z.ofLp.1) • timeFlip z := by
  constructor
  · intro h
    apply ax87_spacetime_ext
    · change q.ofLp.1=q.ofLp.1/z.ofLp.1*z.ofLp.1
      field_simp
    · change q.ofLp.2=(q.ofLp.1/z.ofLp.1) • (-z.ofLp.2)
      unfold Aligned at h
      calc
        q.ofLp.2 = z.ofLp.1⁻¹ • (z.ofLp.1 • q.ofLp.2) := by rw [smul_smul,inv_mul_cancel₀ ht,one_smul]
        _ = z.ofLp.1⁻¹ • (-(q.ofLp.1 • z.ofLp.2)) := by rw [h]
        _ = (q.ofLp.1/z.ofLp.1) • (-z.ofLp.2) := by
          rw [smul_neg,smul_smul,smul_neg,div_eq_mul_inv,mul_comm q.ofLp.1]
  · intro h
    unfold Aligned
    nth_rw 1 [h]
    change z.ofLp.1 • ((q.ofLp.1/z.ofLp.1) • (-z.ofLp.2)) = -(q.ofLp.1 • z.ofLp.2)
    rw [smul_smul,show z.ofLp.1*(q.ofLp.1/z.ofLp.1)=q.ofLp.1 by field_simp,smul_neg]

theorem ax87_aligned_zero (q : avSpaceTime) : Aligned 0 q := by simp [Aligned]

theorem ax87_hadamard_upper_of_alignment
    (ha : ∀ x k : avPairSpace, (x,k)∈ax47Wavefront (avPairVacuum 0) →
      Aligned (separation x) (avPairFirst k)) :
    ax47Wavefront (avPairVacuum 0) ⊆ HadamardRelation := by
  intro p hp
  have hb := ax86_wavefront_base_null p.1 p.2 hp
  have hfreq : avPairFirst p.2+avPairSecond p.2=0 ∧
      (avPairFirst p.2).ofLp.1=‖(avPairFirst p.2).ofLp.2‖ := by
    have h1 : Function.HasTemperateGrowth (fun _ : avSpaceTime => (1:ℂ)) := Function.HasTemperateGrowth.const 1
    have he : avPairConformal (fun _ : avSpaceTime => (1:ℂ)) (avPairVacuum 0)=avPairVacuum 0 := by
      ext f
      rw [av_pair_conformal_eval]
      congr 1
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate _ h1)]
      simp [avPairWeight]
    apply ax49_wavefront_future_null _ h1 p
    rwa [he]
  have hn : p.2≠0 := hp.1
  exact ⟨hn,hb,hfreq.1,⟨hfreq.2,ax87_antidiagonal_first_ne p.2 hn hfreq.1⟩,ha p.1 p.2 hp⟩

theorem ax87_conformal_hadamard_of_reference (g gi : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hgi : Function.HasTemperateGrowth gi)
    (hinv : ∀ z, g z*gi z=1)
    (href : ax47Wavefront (avPairVacuum 0)=HadamardRelation) :
    ax47Wavefront (avPairConformal g (avPairVacuum 0))=HadamardRelation := by
  rw [ax49_conformal_wavefront g gi hg hgi hinv,href]

theorem ax87b_separation_add (x y : avPairSpace) :
    separation (x+y)=separation x+separation y := by
  unfold separation
  simp only [map_add]
  abel

theorem ax87b_separation_smul (a : ℝ) (x : avPairSpace) :
    separation (a • x)=a • separation x := by
  unfold separation
  simp only [map_smul,smul_sub]

theorem ax87b_separation_embed (q : avSpaceTime) :
    separation (avPairEmbed q)= (2:ℝ) • q := by
  rw [separation,av_pair_first,av_pair_second,sub_neg_eq_add,two_smul]

theorem ax87b_separation_shift (x : avPairSpace) (q : avSpaceTime) (s : ℝ) :
    separation (x+s • avPairEmbed q)=separation x+(2*s) • q := by
  rw [ax87b_separation_add,ax87b_separation_smul,ax87b_separation_embed,smul_smul,mul_comm s]

theorem ax87b_flip_time (q : avSpaceTime) : (timeFlip q).ofLp.1=q.ofLp.1 := rfl

theorem ax87b_flip_space (q : avSpaceTime) : (timeFlip q).ofLp.2= -q.ofLp.2 := rfl

theorem ax87b_flip_null (q : avSpaceTime) (hq : FutureNull q) :
    minkowskiSquare (timeFlip q)=0 := by
  unfold minkowskiSquare
  rw [ax87b_flip_time,ax87b_flip_space,norm_neg,hq.1,sub_self]

theorem ax87b_flip_ne (q : avSpaceTime) (hq : FutureNull q) : timeFlip q≠0 := by
  intro h
  have ht := congrArg (fun z : avSpaceTime => z.ofLp.1) h
  change q.ofLp.1=0 at ht
  exact (ne_of_gt (ax87_future_time_pos q hq)) ht

theorem ax87b_scaled_flip_aligned (q : avSpaceTime) (s : ℝ) : Aligned (s • timeFlip q) q := by
  unfold Aligned
  change (s*q.ofLp.1) • q.ofLp.2 = -(q.ofLp.1 • (s • (-q.ofLp.2)))
  simp only [smul_smul, smul_neg, neg_neg, mul_comm s]

-- Closure at nonzero covectors, rather than closure including the zero section.

theorem ax87b_wavefront_limit (W : TemperedDistribution avPairSpace ℂ)
    (x : ℕ → avPairSpace) (a k : avPairSpace) (hk : k≠0)
    (hx : Tendsto x atTop (𝓝 a))
    (h : ∀ n, (x n,k)∈ax47Wavefront W) : (a,k)∈ax47Wavefront W := by
  have hp : Tendsto (fun n => (x n,k)) atTop (𝓝 (a,k)) := hx.prodMk_nhds tendsto_const_nhds
  refine ⟨hk,?_⟩
  exact (ax80_singular_direction_closed W).mem_of_tendsto hp
    (Eventually.of_forall (fun n => (h n).2))

-- Every diagonal null covector is approached by explicit off-diagonal
-- geometrically aligned null covectors at the same fixed frequency.

theorem ax87b_diagonal_approximation (x k : avPairSpace)
    (hx : separation x=0) (hk : (x,k)∈HadamardRelation) :
    ∃ a : ℕ → avPairSpace, Tendsto a atTop (𝓝 x) ∧
      (∀ n, separation (a n)≠0) ∧ (∀ n, (a n,k)∈HadamardRelation) := by
  rcases hk with ⟨hn,_,ha,hq,_⟩
  let q := avPairFirst k
  let e : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  let a : ℕ → avPairSpace := fun n => x+e n • avPairEmbed (timeFlip q)
  have he : ∀ n, 0<e n := fun n => by dsimp [e]; positivity
  have hs : ∀ n, separation (a n)=(2*e n) • timeFlip q := by
    intro n
    dsimp only [a]
    rw [ax87b_separation_shift,hx,zero_add]
  refine ⟨a,?_,?_,?_⟩
  · have h := (tendsto_const_nhds (x:=x)).add
        (ax85c_regulator_sequence.smul (tendsto_const_nhds (x:=avPairEmbed (timeFlip q))))
    simpa [a,e] using h
  · intro n
    rw [hs]
    exact smul_ne_zero (by positivity) (ax87b_flip_ne q hq)
  · intro n
    refine ⟨hn,?_,ha,hq,?_⟩
    · rw [hs,ax85_minkowski_square_smul,ax87b_flip_null q hq,mul_zero]
    · rw [hs]
      exact ax87b_scaled_flip_aligned q _

-- A single off-diagonal lower inclusion suffices: no diagonal assumption.

theorem ax87b_lower_from_offdiagonal (W : TemperedDistribution avPairSpace ℂ)
    (h : ∀ x k : avPairSpace, separation x≠0 → (x,k)∈HadamardRelation →
      (x,k)∈ax47Wavefront W) : HadamardRelation ⊆ ax47Wavefront W := by
  intro p hp
  by_cases hz : separation p.1=0
  · obtain ⟨a,ha,hn,hr⟩ := ax87b_diagonal_approximation p.1 p.2 hz hp
    exact ax87b_wavefront_limit W a p.1 p.2 hp.1 ha (fun n => h _ _ (hn n) (hr n))
  · exact h _ _ hz hp

-- The remaining alignment premise need only be proved off the diagonal.

theorem ax87b_upper_from_offdiagonal
    (h : ∀ x k : avPairSpace, separation x≠0 → (x,k)∈ax47Wavefront (avPairVacuum 0) →
      Aligned (separation x) (avPairFirst k)) :
    ax47Wavefront (avPairVacuum 0) ⊆ HadamardRelation := by
  apply ax87_hadamard_upper_of_alignment
  intro x k hk
  by_cases hx : separation x=0
  · rw [hx]
    exact ax87_aligned_zero _
  · exact h x k hx hk

-- The positive null ray is unique at each non-diagonal base point.

theorem ax87b_aligned_positive_multiple (z p q : avSpaceTime)
    (hz : minkowskiSquare z=0) (hn : z≠0)
    (hp : FutureNull p) (hq : FutureNull q)
    (hap : Aligned z p) (haq : Aligned z q) :
    ∃ c : ℝ, 0<c ∧ q=c • p := by
  have ht := ax87_null_time_ne z hz hn
  have hpt := ax87_future_time_pos p hp
  have hqt := ax87_future_time_pos q hq
  have ep := (ax87_aligned_iff_ray z p ht).mp hap
  have eq := (ax87_aligned_iff_ray z q ht).mp haq
  refine ⟨q.ofLp.1/p.ofLp.1,div_pos hqt hpt,?_⟩
  calc
    q = (q.ofLp.1/z.ofLp.1) • timeFlip z := eq
    _ = (q.ofLp.1/p.ofLp.1) • ((p.ofLp.1/z.ofLp.1) • timeFlip z) := by
      rw [smul_smul,show q.ofLp.1/z.ofLp.1 = q.ofLp.1/p.ofLp.1*(p.ofLp.1/z.ofLp.1) by field_simp]
    _ = (q.ofLp.1/p.ofLp.1) • p := by rw [← ep]

theorem ax87b_embed_smul (s : ℝ) (q : avSpaceTime) : avPairEmbed (s • q)=s • avPairEmbed q := by
  apply ax87_pair_ext
  · rw [av_pair_first,map_smul,av_pair_first]
  · rw [av_pair_second,map_smul,av_pair_second,smul_neg]

theorem ax87b_unique_pair_ray (x k l : avPairSpace) (hx : separation x≠0)
    (hk : (x,k)∈HadamardRelation) (hl : (x,l)∈HadamardRelation) :
    ∃ c : ℝ, 0<c ∧ l=c • k := by
  rcases hk with ⟨_,hz,hak,hqk,halk⟩
  rcases hl with ⟨_,_,hal,hql,hall⟩
  obtain ⟨c,hc,he⟩ := ax87b_aligned_positive_multiple _ _ _ hz hx hqk hql halk hall
  refine ⟨c,hc,?_⟩
  calc
    l = avPairEmbed (avPairFirst l) := ax87_antidiagonal_embed l hal
    _ = avPairEmbed (c • avPairFirst k) := by rw [he]
    _ = c • k := by rw [ax87b_embed_smul,← ax87_antidiagonal_embed k hak]

-- Once conormal alignment is established, one singular direction at each
-- off-diagonal null point yields the entire positive ray by homogeneity.

theorem ax87b_offdiagonal_lower_from_one
    (hu : ax47Wavefront (avPairVacuum 0) ⊆ HadamardRelation)
    (hs : ∀ x : avPairSpace, separation x≠0 → minkowskiSquare (separation x)=0 →
      ∃ k : avPairSpace, (x,k)∈ax47Wavefront (avPairVacuum 0)) :
    ∀ x k : avPairSpace, separation x≠0 → (x,k)∈HadamardRelation →
      (x,k)∈ax47Wavefront (avPairVacuum 0) := by
  intro x k hx hk
  obtain ⟨l,hl⟩ := hs x hx hk.2.1
  obtain ⟨c,hc,he⟩ := ax87b_unique_pair_ray x l k hx (hu hl) hk
  rw [he]
  exact (ax80_wavefront_scale (avPairVacuum 0) x l c hc).mp hl

-- This is an explicitly conditional reduction, not a claim that the two
-- remaining analytic premises have already been proved.

theorem ax87b_hadamard_of_offdiagonal_alignment_and_singularity
    (ha : ∀ x k : avPairSpace, separation x≠0 → (x,k)∈ax47Wavefront (avPairVacuum 0) →
      Aligned (separation x) (avPairFirst k))
    (hs : ∀ x : avPairSpace, separation x≠0 → minkowskiSquare (separation x)=0 →
      ∃ k : avPairSpace, (x,k)∈ax47Wavefront (avPairVacuum 0)) :
    ax47Wavefront (avPairVacuum 0)=HadamardRelation := by
  have hu := ax87b_upper_from_offdiagonal ha
  exact Set.Subset.antisymm hu (ax87b_lower_from_offdiagonal _ (ax87b_offdiagonal_lower_from_one hu hs))

-- Direct configuration-space obstruction to a continuous extension.
-- The perturbation changes time away from the null cone, on either branch.

noncomputable def localProduct (f g : SchwartzMap avPairSpace ℂ) : SchwartzMap avPairSpace ℂ :=
  SchwartzMap.smulLeftCLM ℂ (f : avPairSpace → ℂ) g

theorem ax88_product_eval (f g : SchwartzMap avPairSpace ℂ) (x : avPairSpace) :
    localProduct f g x = f x * g x := by
  unfold localProduct
  rw [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

theorem ax88_product_comm (f g : SchwartzMap avPairSpace ℂ) :
    localProduct f g = localProduct g f := by
  ext x
  simp only [ax88_product_eval, mul_comm]

theorem ax88_denominator_comm (f g : SchwartzMap avPairSpace ℂ) :
    localProduct f (denominatorTest g) = denominatorTest (localProduct f g) := by
  ext x
  simp only [ax88_product_eval, ax87_denominator_test_eval]
  ring

theorem ax88_local_denominator (f g : SchwartzMap avPairSpace ℂ) :
    avPairVacuum 0 (localProduct f (denominatorTest g)) =
      ∫ x : avPairSpace, f x * g x := by
  rw [ax88_denominator_comm, ax87_denominator_distribution]
  apply integral_congr_ae
  exact Eventually.of_forall (ax88_product_eval f g)

-- Uniqueness of continuous densities tested against compact smooth real functions.
-- Uses Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff and OpenPos.

theorem ax88_continuous_test_unique (H : avPairSpace → ℂ) (hH : Continuous H)
    (h : ∀ g : avPairSpace → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g → HasCompactSupport g →
      ∫ x, g x • H x = 0) : H = 0 := by
  have hl : LocallyIntegrable H (volume : Measure avPairSpace) := hH.locallyIntegrable
  have ha : H =ᵐ[(volume : Measure avPairSpace)] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hl h
  exact Measure.eq_of_ae_eq ha hH continuous_const

-- A real smooth compact test may be used as a complex Schwartz test.

noncomputable def realTest (g : avPairSpace → ℝ) (hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g)
    (hc : HasCompactSupport g) : SchwartzMap avPairSpace ℂ := by
  have hk : HasCompactSupport (fun x => (g x : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [hz])
  exact hk.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)

-- The localized vacuum cannot be a continuous density at a null point.
-- The density premise describes the proposed regular representation, which
-- is contradicted, rather than a presumed Hadamard property.

theorem ax88_no_localized_continuous_density (f : SchwartzMap avPairSpace ℂ)
    (x : avPairSpace) (hx : minkowskiSquare (separation x) = 0)
    (hf : f x ≠ 0) (F : avPairSpace → ℂ) (hF : Continuous F)
    (hrep : ∀ g : SchwartzMap avPairSpace ℂ, HasCompactSupport (g : avPairSpace → ℂ) →
      avPairVacuum 0 (localProduct f g) = ∫ y, g y * F y) : False := by
  let H : avPairSpace → ℂ := fun y => pairDenominator y * F y - f y
  have hH : Continuous H := (ax85c_pair_denominator_continuous.mul hF).sub f.continuous
  have hz : H = 0 := by
    apply ax88_continuous_test_unique H hH
    intro g hg hc
    let G := realTest g hg hc
    have hG : ∀ y, G y = (g y : ℂ) := fun _ => rfl
    have hcG : HasCompactSupport (G : avPairSpace → ℂ) := by
      apply HasCompactSupport.of_support_subset_isCompact hc
      intro y hy
      apply subset_closure
      intro hz
      exact hy (by rw [hG,hz]; simp)
    have hcD : HasCompactSupport (denominatorTest G : avPairSpace → ℂ) := by
      have he : (denominatorTest G : avPairSpace → ℂ) = pairDenominator * (G : avPairSpace → ℂ) := by
        funext y
        exact ax87_denominator_test_eval G y
      rw [he]
      exact hcG.mul_left
    have he := (hrep (denominatorTest G) hcD).symm.trans (ax88_local_denominator f G)
    have h1 : HasCompactSupport (fun y => denominatorTest G y * F y) := hcD.mul_right
    have h2 : HasCompactSupport (fun y => f y * G y) := hcG.mul_left
    have hi1 := ((denominatorTest G).continuous.mul hF).integrable_of_hasCompactSupport h1 (μ:=volume)
    have hi2 := (f.continuous.mul G.continuous).integrable_of_hasCompactSupport h2 (μ:=volume)
    have hpt : (fun y => g y • H y) = (fun y => denominatorTest G y * F y - f y * G y) := by
      funext y
      rw [ax87_denominator_test_eval,hG]
      change (g y : ℂ) * (pairDenominator y * F y - f y) = _
      ring
    rw [hpt]
    exact (MeasureTheory.integral_sub hi1 hi2).trans (sub_eq_zero.mpr he)
  have hD : pairDenominator x = 0 := (ax85_geometric_denominator_zero _).mpr hx
  have h := congrFun hz x
  change pairDenominator x * F x - f x = 0 at h
  rw [hD,zero_mul,zero_sub,neg_eq_zero] at h
  exact hf h

-- Distributional identity for every modulated localized test.

noncomputable def amp (m : ℝ) (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) : ℂ :=
  avPairVacuum m (avLocalizedTest q f)

noncomputable def FT (f : SchwartzMap avPairSpace ℂ) : SchwartzMap avPairSpace ℂ :=
  FourierTransform.fourier f

noncomputable def IFT (f : SchwartzMap avPairSpace ℂ) : SchwartzMap avPairSpace ℂ :=
  FourierTransformInv.fourierInv f

theorem ax89_inverse_eval (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) :
    IFT f q = FT f (-q) := by
  change FourierTransformInv.fourierInv f q = FourierTransform.fourier f (-q)
  rw [SchwartzMap.fourierInv_apply_eq]
  rfl

theorem ax89_inverse_shift (f : SchwartzMap avPairSpace ℂ) (p q : avPairSpace) :
    IFT (avLocalizedTest (-p) f) q = FT f (p-q) := by
  rw [ax89_inverse_eval]
  change FourierTransform.fourier (avLocalizedTest (-p) f) (-q) = _
  rw [av_localized_fourier_shift]
  congr 1
  abel

theorem ax89_inner_fourier_product (f g : SchwartzMap avPairSpace ℂ) (p : avPairSpace) :
    (∫ q : avPairSpace, FT f (p-q) * FT g q) = FT (localProduct f g) p := by
  calc
    _ = ∫ q : avPairSpace, IFT (avLocalizedTest (-p) f) q * FT g q := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        change FT f (p-q) * FT g q = IFT (avLocalizedTest (-p) f) q * FT g q
        rw [ax89_inverse_shift])
    _ = ∫ q : avPairSpace, avLocalizedTest (-p) f q * g q := by
      change (∫ q : avPairSpace, FourierTransformInv.fourierInv (avLocalizedTest (-p) f) q *
        FourierTransform.fourier g q) = _
      rw [SchwartzMap.integral_fourierInv_mul_eq]
      simp
    _ = _ := by
      change _ = FourierTransform.fourier (localProduct f g) p
      rw [ax84_fourier_phase]
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        change avLocalizedTest (-p) f q * g q = avLocalPhase (-p) q * localProduct f g q
        rw [av_localized_test_eval,ax88_product_eval]; ring)

theorem ax89_decay_mul (n k : ℕ) (q : avPairSpace) :
    avDecay (n+k) q * (1+‖q‖)^n = avDecay k q := by
  unfold avDecay
  rw [pow_add]
  have hn : (1+‖q‖)^n ≠ 0 := by positivity
  have hk : (1+‖q‖)^k ≠ 0 := by positivity
  field_simp

theorem ax89_decay_integrable (μ : Measure avPairSpace) [μ.HasTemperateGrowth] :
    Integrable (avDecay (E:=avPairSpace) μ.integrablePower) μ := by
  have he : avDecay (E:=avPairSpace) μ.integrablePower =
      (fun q : avPairSpace => (1+‖q‖)^(-(μ.integrablePower:ℝ))) :=
    funext (av_decay_eq_rpow μ.integrablePower)
  rw [he]
  exact μ.integrable_pow_neg_integrablePower

theorem ax89_joint_majorant (f g : SchwartzMap avPairSpace ℂ) (n k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ p q : avPairSpace,
      ‖FT f (p-q) * FT g q‖ ≤ C * avDecay n p * avDecay k q := by
  obtain ⟨A,hA,ha⟩ := av_schwartz_decay_uniform (FT f) n
  obtain ⟨B,hB,hb⟩ := av_schwartz_decay_uniform (FT g) (n+k)
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro p q
  rw [norm_mul]
  have h1 := av_translation_decay_bound q p n
  calc
    _ ≤ (A*avDecay n (p-q))*(B*avDecay (n+k) q) :=
      mul_le_mul (ha _) (hb _) (norm_nonneg _) (mul_nonneg hA (av_decay_positive n _).le)
    _ ≤ (A*((1+‖q‖)^n*avDecay n p))*(B*avDecay (n+k) q) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA)
        (mul_nonneg hB (av_decay_positive (n+k) q).le)
    _ = _ := by
      calc
        _ = A*B*avDecay n p*(avDecay (n+k) q*(1+‖q‖)^n) := by ring
        _ = _ := by rw [ax89_decay_mul]

theorem ax89_joint_integrable (m : ℝ) (f g : SchwartzMap avPairSpace ℂ) :
    Integrable (fun z : avPairSpace × avPairSpace => FT f (z.1-z.2) * FT g z.2)
      ((avPairShell m).prod volume) := by
  let := av_pair_shell_temperate m
  let n := (avPairShell m).integrablePower
  let k := (volume : Measure avPairSpace).integrablePower
  obtain ⟨C,hC,h⟩ := ax89_joint_majorant f g n k
  have h1 : Integrable (avDecay (E:=avPairSpace) n) (avPairShell m) := ax89_decay_integrable _
  have h2 : Integrable (avDecay (E:=avPairSpace) k) (volume : Measure avPairSpace) := ax89_decay_integrable _
  apply ((h1.const_mul C).mul_prod h2).mono'
  · exact (((FT f).continuous.comp (continuous_fst.sub continuous_snd)).mul
      ((FT g).continuous.comp continuous_snd)).aestronglyMeasurable
  · exact Eventually.of_forall (fun z => h z.1 z.2)

theorem ax89_amp_duality (m : ℝ) (f g : SchwartzMap avPairSpace ℂ) :
    (∫ q : avPairSpace, amp m f q * FT g q) = avPairVacuum m (localProduct f g) := by
  let := av_pair_shell_temperate m
  let : IsLocallyFiniteMeasure (avPairShell m) := by
    constructor
    intro x
    let n := (avPairShell m).integrablePower
    let d : avPairSpace → ℝ := avDecay n
    have hd : Continuous d := av_decay_continuous n
    have hp : 0 < d x := av_decay_positive n x
    have hi : Integrable d (avPairShell m) := ax89_decay_integrable _
    refine ⟨{y | d x / 2 < d y}, ?_, ?_⟩
    · exact (isOpen_lt continuous_const hd).mem_nhds (by change d x / 2 < d x; linarith)
    · have hsub : {y : avPairSpace | d x / 2 < d y} ⊆ {y : avPairSpace | d x / 2 ≤ d y} := by
        intro y hy
        change d x / 2 < d y at hy
        change d x / 2 ≤ d y
        exact le_of_lt hy
      have hfin : (avPairShell m) {y : avPairSpace | d x / 2 ≤ d y} < ⊤ :=
        hi.measure_ge_lt_top (by linarith : 0 < d x / 2)
      exact lt_of_le_of_lt (measure_mono hsub) hfin
  let : SigmaFinite (avPairShell m) := inferInstance
  let : SFinite (avPairShell m) := inferInstance
  calc
    _ = ∫ q : avPairSpace, ∫ p, FT f (p-q) * FT g q ∂(avPairShell m) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        change amp m f q * FT g q = ∫ p, FT f (p-q) * FT g q ∂(avPairShell m)
        unfold amp
        (rw [av_pair_localized_eval,integral_mul_const]; rfl))
    _ = ∫ p : avPairSpace, (∫ q : avPairSpace, FT f (p-q) * FT g q) ∂(avPairShell m) :=
      by
        symm
        apply integral_integral_swap
        exact ax89_joint_integrable m f g
    _ = _ := by
      rw [av_pair_vacuum_eval]
      change (∫ p : avPairSpace, (∫ q : avPairSpace, FT f (p-q) * FT g q) ∂(avPairShell m)) =
        ∫ p : avPairSpace, FT (localProduct f g) p ∂(avPairShell m)
      exact integral_congr_ae (Eventually.of_forall (ax89_inner_fourier_product f g))

-- If the actual localized amplitude were L1, its Fourier transform would
-- furnish a continuous density. This is incompatible with AX88 at a null point.

theorem ax89_density_of_integrable (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (hi : Integrable (amp m f) (volume : Measure avPairSpace)) :
    ∃ F : avPairSpace → ℂ, Continuous F ∧
      ∀ g : SchwartzMap avPairSpace ℂ, avPairVacuum m (localProduct f g) = ∫ x, g x * F x := by
  let F : avPairSpace → ℂ := fun x => ∫ q : avPairSpace, amp m f q * avLocalPhase (-q) x
  refine ⟨F,?_,?_⟩
  · change Continuous (fun x : avPairSpace => ∫ q : avPairSpace, amp m f q * avLocalPhase (-q) x)
    apply continuous_of_dominated (bound := fun q : avPairSpace => ‖amp m f q‖)
    · intro x
      exact hi.aestronglyMeasurable.mul ((ax84_phase_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    · intro x
      exact Eventually.of_forall (fun q => by rw [norm_mul,ax84_phase_norm,mul_one])
    · exact hi.norm
    · exact Eventually.of_forall (fun q => continuous_const.mul (ax84_phase_continuous q))
  · intro g
    rw [← ax89_amp_duality]
    have h : Integrable (fun z : avPairSpace × avPairSpace =>
        amp m f z.1 * (avLocalPhase (-z.1) z.2 * g z.2))
        ((volume : Measure avPairSpace).prod volume) := by
      apply (hi.norm.mul_prod (g.integrable (μ:=volume)).norm).mono'
      · have hp : Continuous (fun z : avPairSpace × avPairSpace => avLocalPhase (-z.1) z.2) := by
          unfold avLocalPhase
          fun_prop
        exact (hi.aestronglyMeasurable.comp_fst.mul
          (hp.aestronglyMeasurable.mul (g.continuous.comp continuous_snd).aestronglyMeasurable))
      · exact Eventually.of_forall (fun z => by
          rw [norm_mul,norm_mul,ax84_phase_norm,one_mul])
    calc
      _ = ∫ q : avPairSpace, ∫ x : avPairSpace, amp m f q * (avLocalPhase (-q) x * g x) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun q => by
          change amp m f q * FourierTransform.fourier g q =
            ∫ x : avPairSpace, amp m f q * (avLocalPhase (-q) x * g x)
          rw [ax84_fourier_phase,integral_const_mul])
      _ = ∫ x : avPairSpace, ∫ q : avPairSpace, amp m f q * (avLocalPhase (-q) x * g x) :=
        integral_integral_swap h
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          change (∫ q : avPairSpace, amp m f q * (avLocalPhase (-q) x * g x)) = g x * F x
          have he : (fun q : avPairSpace => amp m f q * (avLocalPhase (-q) x * g x)) =
              (fun q => (amp m f q * avLocalPhase (-q) x)*g x) := by
            funext q
            ring
          rw [he,integral_mul_const]
          change F x * g x = g x * F x
          exact mul_comm _ _)

theorem ax89_not_integrable_at_null (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace)
    (hx : minkowskiSquare (separation x)=0) (hf : f x≠0) :
    ¬ Integrable (amp 0 f) (volume : Measure avPairSpace) := by
  intro hi
  obtain ⟨F,hF,hrep⟩ := ax89_density_of_integrable 0 f hi
  exact ax88_no_localized_continuous_density f x hx hf F hF (fun g _ => hrep g)

-- A convolution identity with a second localization, obtained by duality,
-- not by assuming convolution of general distributions.

theorem ax89_relocalization (m : ℝ) (f g : SchwartzMap avPairSpace ℂ) (k : avPairSpace) :
    amp m (localProduct f g) k = ∫ q : avPairSpace, amp m f q * FT g (q-k) := by
  unfold amp
  have he : avLocalizedTest k (localProduct f g) = localProduct f (avLocalizedTest k g) := by
    ext x
    simp only [ax88_product_eval,av_localized_test_eval]
    ring
  rw [he,← ax89_amp_duality]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => by
    change amp m f q * FourierTransform.fourier (avLocalizedTest k g) q = _
    rw [av_localized_fourier_shift]; rfl)

theorem ax89_amp_growth (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    ∃ n : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, ‖amp m f q‖ ≤ C*(1+‖q‖)^n := by
  let := av_pair_shell_temperate m
  let n := (avPairShell m).integrablePower
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform (FT f) n
  let I := ∫ p, avDecay n p ∂(avPairShell m)
  have hI : 0≤I := integral_nonneg (fun p => (av_decay_positive n p).le)
  refine ⟨n,A*I,mul_nonneg hA hI,?_⟩
  intro q
  unfold amp
  rw [av_pair_localized_eval]
  calc
    _ ≤ ∫ p, ‖FT f (p-q)‖ ∂(avPairShell m) := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (A*(1+‖q‖)^n)*avDecay n p ∂(avPairShell m) := by
      apply integral_mono_ae (av_shell_translation_integrable (avPairShell m) (FT f) q).norm
        ((ax89_decay_integrable (avPairShell m)).const_mul _)
      exact Eventually.of_forall (fun p => calc
        _ ≤ A*avDecay n (p-q) := hf _
        _ ≤ A*((1+‖q‖)^n*avDecay n p) := mul_le_mul_of_nonneg_left (av_translation_decay_bound q p n) hA
        _ = _ := by ring)
    _ = _ := by rw [integral_const_mul]; change (A*(1+‖q‖)^n)*I = _; ring

theorem ax90_shell_locally_finite (m : ℝ) : IsLocallyFiniteMeasure (avPairShell m) := by
  let := av_pair_shell_temperate m
  constructor
  intro x
  let n := (avPairShell m).integrablePower
  let d : avPairSpace → ℝ := avDecay n
  have hd : Continuous d := av_decay_continuous n
  have hp : 0 < d x := av_decay_positive n x
  have hi : Integrable d (avPairShell m) := ax89_decay_integrable _
  refine ⟨{y | d x / 2 < d y}, ?_, ?_⟩
  · exact (isOpen_lt continuous_const hd).mem_nhds (by change d x / 2 < d x; linarith)
  · have hsub : {y : avPairSpace | d x / 2 < d y} ⊆ {y : avPairSpace | d x / 2 ≤ d y} := by
      intro y hy
      change d x / 2 < d y at hy
      change d x / 2 ≤ d y
      exact le_of_lt hy
    have hfin : (avPairShell m) {y : avPairSpace | d x / 2 ≤ d y} < ⊤ :=
      hi.measure_ge_lt_top (by linarith : 0 < d x / 2)
    exact lt_of_le_of_lt (measure_mono hsub) hfin

theorem ax90_amp_measurable (m : ℝ) (f : SchwartzMap avPairSpace ℂ) : Measurable (amp m f) := by
  let := ax90_shell_locally_finite m
  let : SigmaFinite (avPairShell m) := inferInstance
  have he : amp m f = fun q => ∫ p, FT f (p-q) ∂(avPairShell m) := by
    funext q
    exact av_pair_localized_eval m q f
  rw [he]
  let : SFinite (avPairShell m) := inferInstance
  have hc : Continuous (fun z : avPairSpace × avPairSpace => FT f (z.2-z.1)) :=
    (FT f).continuous.comp (continuous_snd.sub continuous_fst)
  have hm : StronglyMeasurable (Function.uncurry (fun q p : avPairSpace => FT f (p-q))) :=
    hc.measurable.stronglyMeasurable
  exact (hm.integral_prod_right (ν := avPairShell m)).measurable

-- The Peetre inequality in exactly the orientation needed for re-localization.

theorem ax90_decay_product (N L : ℕ) (q v : avPairSpace) :
    avDecay (N+L) v * avDecay N (v-q) ≤ avDecay N q * avDecay L v := by
  have h := av_translation_decay_bound v q N
  have he : avDecay N (q-v) = avDecay N (v-q) := by
    unfold avDecay
    rw [norm_sub_rev]
  rw [he] at h
  calc
    _ ≤ avDecay (N+L) v * ((1+‖v‖)^N * avDecay N q) :=
      mul_le_mul_of_nonneg_left h (av_decay_positive _ _).le
    _ = _ := by
      calc
        _ = (avDecay (N+L) v * (1+‖v‖)^N)*avDecay N q := by ring
        _ = _ := by rw [ax89_decay_mul]; ring

-- Convolution of a polynomially bounded amplitude with a Schwartz profile is
-- absolutely integrable for every translation. No rapid-decay assumption.

theorem ax90_convolution_integrable (m : ℝ) (f g : SchwartzMap avPairSpace ℂ) (q : avPairSpace) :
    Integrable (fun v => amp m f v * FT g (v-q)) (volume : Measure avPairSpace) := by
  obtain ⟨M,B,hB,hgrowth⟩ := ax89_amp_growth m f
  let L := (volume : Measure avPairSpace).integrablePower
  obtain ⟨A,hA,hg⟩ := av_schwartz_decay_uniform (FT g) (M+L)
  have hi : Integrable (avDecay (E:=avPairSpace) L) volume := ax89_decay_integrable _
  apply (hi.const_mul (B*A*(1+‖q‖)^(M+L))).mono'
  · exact ((ax90_amp_measurable m f).mul ((FT g).continuous.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro v
    change ‖amp m f v * FT g (v-q)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (B*(1+‖v‖)^M)*(A*avDecay (M+L) (v-q)) :=
        mul_le_mul (hgrowth v) (hg _) (norm_nonneg _) (by positivity)
      _ ≤ (B*(1+‖v‖)^M)*(A*((1+‖q‖)^(M+L)*avDecay (M+L) v)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_translation_decay_bound q v (M+L)) hA) (by positivity)
      _ = _ := by
        calc
          _ = (B*A*(1+‖q‖)^(M+L))*(avDecay (M+L) v*(1+‖v‖)^M) := by ring
          _ = _ := by rw [ax89_decay_mul]

-- Uniform conic transfer, with all powers and the full volume integral.

theorem ax90_relocalization_rapid (m : ℝ) (f g : SchwartzMap avPairSpace ℂ)
    (S T : Set avPairSpace) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hsep : ∀ q∈T, ∀ v∉S, c*(‖q‖+‖v‖)≤‖v-q‖)
    (hr : ax46Rapid (avPairVacuum m) f S) :
    ax46Rapid (avPairVacuum m) (localProduct f g) T := by
  intro N
  let L := (volume : Measure avPairSpace).integrablePower
  obtain ⟨M,B,hB,hgrowth⟩ := ax89_amp_growth m f
  obtain ⟨C,hC,hrapid⟩ := hr (N+L)
  obtain ⟨A,hA,hg⟩ := av_schwartz_decay_uniform (FT g) N
  obtain ⟨D,hD,hd⟩ := av_schwartz_decay_uniform (FT g) (N+(M+L))
  let K := B*(D*(c^N)⁻¹*(c^(M+L))⁻¹)
  have hK : 0≤K := by unfold K; positivity
  let I := ∫ v : avPairSpace, avDecay L v
  have hI : 0≤I := integral_nonneg (fun v => (av_decay_positive L v).le)
  have hi : Integrable (avDecay (E:=avPairSpace) L) volume := ax89_decay_integrable _
  refine ⟨(C*A+K)*I, mul_nonneg (add_nonneg (mul_nonneg hC hA) hK) hI, ?_⟩
  intro q hq
  change ‖amp m (localProduct f g) q‖ ≤ _
  rw [ax89_relocalization]
  calc
    _ ≤ ∫ v : avPairSpace, ‖amp m f v * FT g (v-q)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : avPairSpace, ((C*A+K)*avDecay N q)*avDecay L v := by
      apply integral_mono_ae (ax90_convolution_integrable m f g q).norm (hi.const_mul _)
      apply Eventually.of_forall
      intro v
      change ‖amp m f v * FT g (v-q)‖ ≤ ((C*A+K)*avDecay N q)*avDecay L v
      rw [norm_mul]
      by_cases hv : v∈S
      · have hvb : ‖amp m f v‖ ≤ C*avDecay (N+L) v := hrapid v hv
        calc
          _ ≤ (C*avDecay (N+L) v)*(A*avDecay N (v-q)) :=
            mul_le_mul hvb (hg _) (norm_nonneg _) (mul_nonneg hC (av_decay_positive (N+L) v).le)
          _ = C*A*(avDecay (N+L) v*avDecay N (v-q)) := by ring
          _ ≤ C*A*(avDecay N q*avDecay L v) :=
            mul_le_mul_of_nonneg_left (ax90_decay_product N L q v) (mul_nonneg hC hA)
          _ ≤ _ := by
            nlinarith [mul_nonneg hK (mul_nonneg (av_decay_positive N q).le (av_decay_positive L v).le)]
      · have hb := av_separated_profile_bound q v c D N (M+L) hc hc1 hD (hsep q hq v hv) (FT g) hd
        calc
          _ ≤ (B*(1+‖v‖)^M)*((D*(c^N)⁻¹*(c^(M+L))⁻¹)*avDecay N q*avDecay (M+L) v) :=
            mul_le_mul (hgrowth v) hb (norm_nonneg _) (mul_nonneg hB (pow_nonneg (add_nonneg zero_le_one (norm_nonneg v)) M))
          _ = K*avDecay N q*(avDecay (M+L) v*(1+‖v‖)^M) := by unfold K; ring
          _ = K*avDecay N q*avDecay L v := by rw [ax89_decay_mul]
          _ ≤ _ := by
            nlinarith [mul_nonneg (mul_nonneg hC hA) (mul_nonneg (av_decay_positive N q).le (av_decay_positive L v).le)]
    _ = _ := by rw [integral_const_mul]; change ((C*A+K)*avDecay N q)*I = _; ring

-- Full angular decay contradicts the already proved light-cone singularity.

theorem ax90_global_rapid_integrable (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (h : ax46Rapid (avPairVacuum m) f Set.univ) : Integrable (amp m f) volume := by
  let L := (volume : Measure avPairSpace).integrablePower
  obtain ⟨C,hC,hb⟩ := h L
  have hi : Integrable (avDecay (E:=avPairSpace) L) volume := ax89_decay_integrable _
  apply (hi.const_mul C).mono' (ax90_amp_measurable m f).aestronglyMeasurable
  exact Eventually.of_forall (fun q => hb q (Set.mem_univ q))

theorem ax90_null_not_global_rapid (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace)
    (hx : minkowskiSquare (separation x)=0) (hf : f x≠0) :
    ¬ ax46Rapid (avPairVacuum 0) f Set.univ := by
  intro h
  exact ax89_not_integrable_at_null f x hx hf (ax90_global_rapid_integrable 0 f h)

-- Finite unions preserve uniform rapid decay for a single localization.

theorem ax90_rapid_union (m : ℝ) (f : SchwartzMap avPairSpace ℂ) (S T : Set avPairSpace)
    (hS : ax46Rapid (avPairVacuum m) f S) (hT : ax46Rapid (avPairVacuum m) f T) :
    ax46Rapid (avPairVacuum m) f (S ∪ T) := by
  intro N
  obtain ⟨A,hA,ha⟩ := hS N
  obtain ⟨B,hB,hb⟩ := hT N
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro q hq
  rcases hq with hq|hq
  · exact (ha q hq).trans (mul_le_mul_of_nonneg_right (by linarith) (av_decay_positive N q).le)
  · exact (hb q hq).trans (mul_le_mul_of_nonneg_right (by linarith) (av_decay_positive N q).le)

theorem ax90_rapid_singleton_zero (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    ax46Rapid (avPairVacuum m) f ({0} : Set avPairSpace) := by
  intro N
  refine ⟨‖amp m f 0‖,norm_nonneg _,?_⟩
  intro q hq
  have he : q=0 := Set.mem_singleton_iff.mp hq
  subst q
  simp [amp,avDecay]

theorem ax90_rapid_nonzero_to_global (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (h : ax46Rapid (avPairVacuum m) f ({0}ᶜ : Set avPairSpace)) :
    ax46Rapid (avPairVacuum m) f Set.univ := by
  apply ax46_rapid_mono _ _ (ax90_rapid_union m f _ _ h (ax90_rapid_singleton_zero m f))
  intro q _
  by_cases hq : q=0
  · exact Or.inr (Set.mem_singleton_iff.mpr hq)
  · exact Or.inl (by simpa using hq)

-- For a fixed test at a null point, not all nonzero frequencies can obey
-- a uniform all-order decay estimate.

theorem ax90_null_not_uniform_nonzero (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace)
    (hx : minkowskiSquare (separation x)=0) (hf : f x≠0) :
    ¬ ax46Rapid (avPairVacuum 0) f ({0}ᶜ : Set avPairSpace) := by
  intro h
  exact ax90_null_not_global_rapid f x hx hf (ax90_rapid_nonzero_to_global 0 f h)

def narrowCone (k : avPairSpace) (r : ℝ) : Set avPairSpace :=
  {q | ∃ t : ℝ, 0 < t ∧ t⁻¹ • q ∈ Metric.ball k r}

theorem ax91_narrow_open (k : avPairSpace) (r : ℝ) : IsOpen (narrowCone k r) := by
  have he : narrowCone k r = ⋃ t : {t : ℝ // 0 < t},
      (fun q : avPairSpace => (t : ℝ)⁻¹ • q) ⁻¹' Metric.ball k r := by
    ext q
    constructor
    · rintro ⟨t,ht,hq⟩
      exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hq⟩
    · intro hq
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hq
      exact ⟨t,t.property,ht⟩
  rw [he]
  apply isOpen_iUnion
  intro t
  have hc : Continuous (fun q : avPairSpace => (t : ℝ)⁻¹ • q) :=
    (continuous_id : Continuous (fun q : avPairSpace => q)).const_smul ((t : ℝ)⁻¹)
  exact Metric.isOpen_ball.preimage hc

theorem ax91_narrow_center (k : avPairSpace) (r : ℝ) (hr : 0<r) : k∈narrowCone k r := by
  refine ⟨1,by norm_num,?_⟩
  simpa using (Metric.mem_ball_self hr : k ∈ Metric.ball k r)

theorem ax91_narrow_scale (k q : avPairSpace) (r s : ℝ) (hs : 0<s)
    (hq : q∈narrowCone k r) : s • q∈narrowCone k r := by
  obtain ⟨t,ht,h⟩ := hq
  refine ⟨s*t,mul_pos hs ht,?_⟩
  rw [smul_smul,show (s*t)⁻¹*s=t⁻¹ by field_simp]
  exact h

theorem ax91_narrow_separation (S : Set avPairSpace) (k : avPairSpace) (r : ℝ)
    (hr : 0<r) (hb : Metric.ball k r ⊆ S)
    (hs : ∀ q∈S, ∀ t : ℝ, 0<t → t • q∈S) :
    ∃ c : ℝ, 0<c ∧ c≤1 ∧ ∀ q∈narrowCone k (r/2), ∀ v∉S,
      c*(‖q‖+‖v‖)≤‖v-q‖ := by
  let K : ℝ := ‖k‖+r/2
  let c : ℝ := r/(4*K+r)
  have hK : 0<K := by unfold K; positivity
  have hd : 0<4*K+r := by positivity
  have hc : 0<c := div_pos hr hd
  refine ⟨c,hc,?_,?_⟩
  · dsimp [c]; apply (div_le_iff₀ hd).2; linarith
  intro q hq v hv
  obtain ⟨t,ht,hq⟩ := hq
  have hnv : t⁻¹ • v ∉ Metric.ball k r := by
    intro h
    have h' := hs _ (hb h) t ht
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt ht),one_smul] at h'
    exact hv h'
  have hq' : ‖t⁻¹ • q-k‖<r/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hq
  have hv' : r≤‖t⁻¹ • v-k‖ := by
    apply le_of_not_gt
    intro h
    exact hnv (by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have htri := norm_add_le (t⁻¹ • (v-q)) (t⁻¹ • q-k)
  rw [smul_sub,show (t⁻¹ • v-t⁻¹ • q)+(t⁻¹ • q-k)=t⁻¹ • v-k by abel] at htri
  have htri' : ‖t⁻¹ • v-k‖ ≤ t⁻¹*‖v-q‖+‖t⁻¹ • q-k‖ := by
    calc
      _ ≤ ‖t⁻¹ • (v-q)‖+‖t⁻¹ • q-k‖ := by
        rw [smul_sub]; exact htri
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  have hdist : r/2 ≤ t⁻¹*‖v-q‖ := by linarith
  have hqnorm := norm_add_le (t⁻¹ • q-k) k
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)] at hqnorm
  have hqK : t⁻¹*‖q‖≤K := by dsimp [K]; linarith
  have htq : ‖q‖≤t*K := by
    have h := mul_le_mul_of_nonneg_left hqK ht.le
    rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt ht),one_mul] at h
    exact h
  have htd : t*(r/2)≤‖v-q‖ := by
    have h := mul_le_mul_of_nonneg_left hdist ht.le
    rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt ht),one_mul] at h
    exact h
  have hvnorm := norm_add_le (v-q) q
  rw [sub_add_cancel] at hvnorm
  have h1 := mul_le_mul_of_nonneg_left htq (show 0≤2*r by positivity)
  have h2 := mul_le_mul_of_nonneg_left htd (show 0≤4*K by positivity)
  have h3 := mul_le_mul_of_nonneg_left hvnorm hr.le
  dsimp [c]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  nlinarith

theorem ax91_regular_shrink (m : ℝ) (x k : avPairSpace)
    (h : ax47RegularDirection (avPairVacuum m) x k) :
    ∃ (f : SchwartzMap avPairSpace ℂ) (T : Set avPairSpace),
      f x≠0 ∧ IsOpen T ∧ k∈T ∧
      (∀ q∈T, ∀ t : ℝ, 0<t → t • q∈T) ∧
      ∀ g : SchwartzMap avPairSpace ℂ,
        ax46Rapid (avPairVacuum m) (localProduct f g) T := by
  obtain ⟨f,hf,hfx,S,ho,hk,hz,hs,hrapid⟩ := h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho k hk
  obtain ⟨c,hc,hc1,hsep⟩ := ax91_narrow_separation S k r hr hb hs
  refine ⟨f,narrowCone k (r/2),hfx,ax91_narrow_open _ _,
    ax91_narrow_center _ _ (by positivity),?_,?_⟩
  · intro q hq t ht
    exact ax91_narrow_scale k q _ t ht hq
  · intro g
    exact ax90_relocalization_rapid m f g S _ c hc hc1 hsep hrapid

theorem ax91_product_assoc (f g h : SchwartzMap avPairSpace ℂ) :
    localProduct (localProduct f g) h = localProduct f (localProduct g h) := by
  ext x
  simp only [ax88_product_eval,mul_assoc]

theorem ax91_product_nonzero (f g : SchwartzMap avPairSpace ℂ) (x : avPairSpace)
    (hf : f x≠0) (hg : g x≠0) : localProduct f g x≠0 := by
  rw [ax88_product_eval]
  exact mul_ne_zero hf hg

-- A finite family has a common Schwartz multiple, nonzero at the base point.

theorem ax91_common_multiple {ι : Type*} (s : Finset ι)
    (f : ι → SchwartzMap avPairSpace ℂ) (x : avPairSpace)
    (hf : ∀ i∈s, f i x≠0) :
    ∃ F : SchwartzMap avPairSpace ℂ, F x≠0 ∧
      ∀ i∈s, ∃ g : SchwartzMap avPairSpace ℂ, F=localProduct (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨F,_,hF,_⟩ := ax49_cutoff_exists x 1 (by norm_num)
    exact ⟨F,by rw [hF]; norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F,hF,hfac⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨localProduct (f i) F,ax91_product_nonzero _ _ _ (hf i (Finset.mem_insert_self _ _)) hF,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨F,rfl⟩
    · obtain ⟨g,hg⟩ := hfac j hj
      refine ⟨localProduct (f i) g,?_⟩
      rw [hg,← ax91_product_assoc,ax88_product_comm (f i) (f j),ax91_product_assoc]

theorem ax91_rapid_finite_union {ι : Type*} (m : ℝ) (F : SchwartzMap avPairSpace ℂ)
    (s : Finset ι) (T : ι → Set avPairSpace)
    (h : ∀ i∈s, ax46Rapid (avPairVacuum m) F (T i)) :
    ax46Rapid (avPairVacuum m) F (⋃ i∈s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro N
    refine ⟨0,le_rfl,?_⟩
    simp
  | @insert i s hi ih =>
    have hT : (⋃ j∈insert i s, T j) = T i ∪ (⋃ j∈s, T j) := by
      ext q
      simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_insert]
      aesop
    rw [hT]
    exact ax90_rapid_union m F _ _ (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- Compactness of the unit sphere turns local directional information into
-- a single test with uniform decay in every nonzero direction.

theorem ax91_all_regular_common_test (m : ℝ) (x : avPairSpace)
    (h : ∀ k : avPairSpace, k≠0 → ax47RegularDirection (avPairVacuum m) x k) :
    ∃ F : SchwartzMap avPairSpace ℂ, F x≠0 ∧
      ax46Rapid (avPairVacuum m) F ({0}ᶜ : Set avPairSpace) := by
  classical
  let U := Metric.sphere (0:avPairSpace) 1
  have hu : ∀ k : U, (k : avPairSpace)≠0 := by
    intro k hk
    have hm := k.property
    change (k : avPairSpace) ∈ Metric.sphere (0:avPairSpace) 1 at hm
    rw [hk] at hm
    simp at hm
  choose f T hf ho hk hs hr using
    (fun k : U => ax91_regular_shrink m x k (h k (hu k)))
  have hcover : U ⊆ ⋃ i : U, T i := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hk ⟨q,hq⟩⟩
  have hcompact : IsCompact U := isCompact_sphere _ _
  obtain ⟨s,hsub⟩ := hcompact.elim_finite_subcover T ho hcover
  obtain ⟨F,hFx,hfac⟩ := ax91_common_multiple s f x (fun i _ => hf i)
  refine ⟨F,hFx,?_⟩
  have hrapid : ∀ i∈s, ax46Rapid (avPairVacuum m) F (T i) := by
    intro i hi
    obtain ⟨g,hg⟩ := hfac i hi
    rw [hg]
    exact hr i g
  apply ax46_rapid_mono _ _ (ax91_rapid_finite_union m F s T hrapid)
  · intro q hq
    have hqn : q≠0 := by
      simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hq
    have hp : 0<‖q‖ := norm_pos_iff.mpr hqn
    let u : avPairSpace := ‖q‖⁻¹ • q
    have hu' : u∈U := by
      change dist u 0=1
      rw [dist_zero_right]
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]
    have hc := hsub hu'
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
    obtain ⟨his,hit⟩ := Set.mem_iUnion.mp hi
    have he : ‖q‖ • u=q := by
      dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hp),one_smul]
    have hscaled : ‖q‖ • u ∈ T i := hs i u hit ‖q‖ hp
    rw [he] at hscaled
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨his,hscaled⟩⟩

-- Unconditional existence of a wavefront covector at every null pair,
-- including the diagonal. The previous nonintegrability theorem supplies
-- the contradiction; no wavefront projection theorem is assumed.

theorem ax91_null_wavefront_exists (x : avPairSpace)
    (hx : minkowskiSquare (separation x)=0) :
    ∃ k : avPairSpace, (x,k)∈ax47Wavefront (avPairVacuum 0) := by
  by_contra hn
  have h : ∀ k : avPairSpace, k≠0 → ax47RegularDirection (avPairVacuum 0) x k := by
    intro k hk
    by_contra hr
    exact hn ⟨k,⟨hk,hr⟩⟩
  obtain ⟨F,hF,hr⟩ := ax91_all_regular_common_test 0 x h
  exact ax90_null_not_uniform_nonzero F x hx hF hr

theorem ax91_hadamard_of_alignment_only
    (ha : ∀ x k : avPairSpace, separation x≠0 → (x,k)∈ax47Wavefront (avPairVacuum 0) →
      Aligned (separation x) (avPairFirst k)) :
    ax47Wavefront (avPairVacuum 0)=HadamardRelation := by
  exact ax87b_hadamard_of_offdiagonal_alignment_and_singularity ha
    (fun x _ hx => ax91_null_wavefront_exists x hx)

theorem ax92_null_inner_iff_aligned (z q : avSpaceTime)
    (hz : minkowskiSquare z = 0) (hn : z ≠ 0) (hq : FutureNull q) :
    inner ℝ z q = 0 ↔ Aligned z q := by
  have ht := ax87_null_time_ne z hz hn
  have hz2 : ‖z.ofLp.2‖^2 = z.ofLp.1^2 := sub_eq_zero.mp hz
  have hq2 : ‖q.ofLp.2‖^2 = q.ofLp.1^2 := by rw [hq.1]
  have hi : inner ℝ z q = z.ofLp.1*q.ofLp.1 + inner ℝ z.ofLp.2 q.ofLp.2 := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ z.ofLp.1 q.ofLp.1 + inner ℝ z.ofLp.2 q.ofLp.2 = _
    rw [Real.inner_apply]
  rw [hi]
  constructor
  · intro h
    have hsp : inner ℝ z.ofLp.2 q.ofLp.2 = -(z.ofLp.1*q.ofLp.1) := by linarith
    have hsp' : inner ℝ q.ofLp.2 z.ofLp.2 = -(z.ofLp.1*q.ofLp.1) := by
      calc
        _ = inner ℝ z.ofLp.2 q.ofLp.2 := real_inner_comm _ _
        _ = _ := hsp
    have hv : ‖z.ofLp.1 • q.ofLp.2 + q.ofLp.1 • z.ofLp.2‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hq2, hz2,
        hsp', hsp]
      ring
    have hv0 : z.ofLp.1 • q.ofLp.2 + q.ofLp.1 • z.ofLp.2 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (z.ofLp.1 • q.ofLp.2 + q.ofLp.1 • z.ofLp.2)]
    exact eq_neg_of_add_eq_zero_left hv0
  · intro h
    unfold Aligned at h
    have hh := congrArg (fun v : avSpatial => inner ℝ z.ofLp.2 v) h
    change inner ℝ z.ofLp.2 (z.ofLp.1 • q.ofLp.2) =
      inner ℝ z.ofLp.2 (-(q.ofLp.1 • z.ofLp.2)) at hh
    rw [real_inner_smul_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hz2] at hh
    have hmul : z.ofLp.1 * (z.ofLp.1*q.ofLp.1 + inner ℝ z.ofLp.2 q.ofLp.2) = 0 := by
      calc
        _ = q.ofLp.1*z.ofLp.1^2 + z.ofLp.1*inner ℝ z.ofLp.2 q.ofLp.2 := by ring
        _ = 0 := by rw [hh]; ring
    exact (mul_eq_zero.mp hmul).resolve_left ht

theorem ax92_wavefront_frequency (x k : avPairSpace)
    (hk : (x,k) ∈ ax47Wavefront (avPairVacuum 0)) :
    avPairFirst k+avPairSecond k=0 ∧ FutureNull (avPairFirst k) := by
  have h1 : Function.HasTemperateGrowth (fun _ : avSpaceTime => (1:ℂ)) :=
    Function.HasTemperateGrowth.const 1
  have he : avPairConformal (fun _ : avSpaceTime => (1:ℂ)) (avPairVacuum 0)=avPairVacuum 0 := by
    ext f
    rw [av_pair_conformal_eval]
    congr 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate _ h1)]
    simp [avPairWeight]
  have hf := ax49_wavefront_future_null _ h1 (x,k) (by rwa [he])
  exact ⟨hf.1, hf.2, ax87_antidiagonal_first_ne k hk.1 hf.1⟩

theorem ax92_pair_alignment_iff_radial (x k : avPairSpace)
    (hx : separation x ≠ 0) (hk : (x,k) ∈ ax47Wavefront (avPairVacuum 0)) :
    Aligned (separation x) (avPairFirst k) ↔ inner ℝ x k = 0 := by
  obtain ⟨ha,hf⟩ := ax92_wavefront_frequency x k hk
  have he : inner ℝ x k = inner ℝ (separation x) (avPairFirst k) := by
    calc
      _ = inner ℝ x (avPairEmbed (avPairFirst k)) := by
        rw [← ax87_antidiagonal_embed k ha]
      _ = _ := ax84_pair_inner_difference x (avPairFirst k)
  rw [he]
  exact (ax92_null_inner_iff_aligned _ _ (ax86_wavefront_base_null x k hk) hx hf).symm

-- A radial phase derivative, bounded away from zero on one fixed open cone.

def radialCone (x : avPairSpace) (c : ℝ) : Set avPairSpace :=
  {q | c*‖q‖ < |inner ℝ x q|}

theorem ax92_radial_cone_open (x : avPairSpace) (c : ℝ) : IsOpen (radialCone x c) := by
  unfold radialCone
  exact isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id).abs

theorem ax92_radial_cone_zero (x : avPairSpace) (c : ℝ) : (0:avPairSpace) ∉ radialCone x c := by
  simp [radialCone]

theorem ax92_radial_cone_scale (x q : avPairSpace) (c a : ℝ) (ha : 0<a)
    (hq : q ∈ radialCone x c) : a • q ∈ radialCone x c := by
  change c*‖q‖ < |inner ℝ x q| at hq
  change c*‖a • q‖ < |inner ℝ x (a • q)|
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, real_inner_smul_right, abs_mul, abs_of_pos ha]
  calc
    _ = a*(c*‖q‖) := by ring
    _ < _ := mul_lt_mul_of_pos_left hq ha

theorem ax92_radial_cone_exists (x k : avPairSpace) (h : inner ℝ x k ≠ 0) :
    ∃ c : ℝ, 0<c ∧ k ∈ radialCone x c := by
  have hk : k ≠ 0 := by intro hz; apply h; simp [hz]
  have hp := norm_pos_iff.mpr hk
  let c := |inner ℝ x k|/(2*‖k‖)
  have hpos : 0 < |inner ℝ x k| := abs_pos.mpr h
  refine ⟨c,div_pos hpos (by positivity),?_⟩
  change c*‖k‖ < |inner ℝ x k|
  have he : c*‖k‖ = |inner ℝ x k|/2 := by dsimp [c]; field_simp
  rw [he]
  linarith

theorem ax92_radial_cone_uniform (x y q : avPairSpace) (c : ℝ)
    (_hc : 0<c) (hy : dist y x ≤ c/2) (hq : q ∈ radialCone x c) :
    (c/2)*‖q‖ ≤ |inner ℝ y q| := by
  change c*‖q‖ < |inner ℝ x q| at hq
  have hd : ‖x-y‖ ≤ c/2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hy
  have h1 : |inner ℝ (x-y) q| ≤ (c/2)*‖q‖ :=
    (abs_real_inner_le_norm (x-y) q).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h2 : |inner ℝ x q| ≤ |inner ℝ (x-y) q| + |inner ℝ y q| := by
    calc
      _ = |inner ℝ (x-y) q + inner ℝ y q| := by rw [inner_sub_left,sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  linarith

-- The regulator and all variables scale together. This is an exact identity,
-- not a pointwise claim about the unregulated distribution at the cone.

noncomputable def pairRadius (x : avPairSpace) : ℝ := ‖(separation x).ofLp.2‖

noncomputable def pairTime (x : avPairSpace) : ℝ := (separation x).ofLp.1

noncomputable def branchArg (s : ℝ) (x : avPairSpace) : ℝ := pairTime x-s*pairRadius x

noncomputable def regulatedAmp (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) : ℂ :=
  ax81ExpPairing 0 (e/2) (avLocalizedTest q f)

theorem ax92_regulated_amp_configuration (e : ℝ) (he : 0<e)
    (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) :
    regulatedAmp e f q = ∫ y : avPairSpace, pairPole e y*avLocalizedTest q f y :=
  ax86_exact_pairing e he (avLocalizedTest q f)

theorem ax92_weight_error (e : ℝ) (he : 0≤e) (p : avPairSpace) :
    ‖(1:ℂ)-(ax81ExpWeight (e/2) p:ℂ)‖ ≤ e*‖p‖ := by
  have hnon : 0≤e/2 := div_nonneg he (by norm_num)
  have hw := ax81_exp_weight_le_one (e/2) hnon p
  have h := Real.add_one_le_exp (-(e/2)*‖p‖)
  have heq : (1:ℂ)-(ax81ExpWeight (e/2) p:ℂ) = ((1-ax81ExpWeight (e/2) p : ℝ):ℂ) := by push_cast; ring
  rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw.2)]
  unfold ax81ExpWeight
  have hhalf : (e/2)*‖p‖≤e*‖p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

theorem ax92_moment_decay (p : avPairSpace) (L : ℕ) :
    ‖p‖*avDecay (L+1) p ≤ avDecay L p := by
  have h := ax89_decay_mul 1 L p
  rw [Nat.add_comm 1 L,pow_one] at h
  calc
    _ ≤ (1+‖p‖)*avDecay (L+1) p :=
      mul_le_mul_of_nonneg_right (by linarith) (av_decay_positive _ _).le
    _ = _ := by rw [mul_comm]; exact h

theorem ax92_error_majorant (f : SchwartzMap avPairSpace ℂ) (L : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ e : ℝ, 0≤e → ∀ p q : avPairSpace,
      ‖((1:ℂ)-(ax81ExpWeight (e/2) p:ℂ))*FT f (p-q)‖ ≤
        (A*e*(1+‖q‖)^(L+1))*avDecay L p := by
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform (FT f) (L+1)
  refine ⟨A,hA,?_⟩
  intro e he p q
  rw [norm_mul]
  have hdec := av_translation_decay_bound q p (L+1)
  have hp : 0≤e*‖p‖ := mul_nonneg he (norm_nonneg _)
  calc
    _ ≤ (e*‖p‖)*(A*avDecay (L+1) (p-q)) :=
      mul_le_mul (ax92_weight_error e he p) (hf _) (norm_nonneg _) hp
    _ ≤ (e*‖p‖)*(A*((1+‖q‖)^(L+1)*avDecay (L+1) p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec hA) hp
    _ = (A*e*(1+‖q‖)^(L+1))*(‖p‖*avDecay (L+1) p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ax92_moment_decay p L)
      (mul_nonneg (mul_nonneg hA he) (pow_nonneg (by positivity) _))

theorem ax92_regulator_error (f : SchwartzMap avPairSpace ℂ) :
    ∃ M : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ e : ℝ, 0≤e → ∀ q : avPairSpace,
      ‖amp 0 f q-regulatedAmp e f q‖ ≤ C*e*(1+‖q‖)^M := by
  let μ := avPairShell 0
  let : μ.HasTemperateGrowth := av_pair_shell_temperate 0
  let L := μ.integrablePower
  obtain ⟨A,hA,hbound⟩ := ax92_error_majorant f L
  have hi : Integrable (avDecay L) μ := ax89_decay_integrable μ
  let I : ℝ := ∫ p, avDecay L p ∂μ
  have hI : 0≤I := integral_nonneg (fun p => (av_decay_positive L p).le)
  refine ⟨L+1,A*I,mul_nonneg hA hI,?_⟩
  intro e he q
  have hfirst : Integrable (fun p => FT f (p-q)) μ := av_shell_translation_integrable μ (FT f) q
  have hsecond : Integrable (fun p => (ax81ExpWeight (e/2) p:ℂ)*FT f (p-q)) μ := by
    have h := ax81_exp_pairing_integrable 0 (e/2) (by linarith) (avLocalizedTest q f)
    apply h.congr
    exact Eventually.of_forall (fun p => by
      change (ax81ExpWeight (e/2) p:ℂ)*FourierTransform.fourier (avLocalizedTest q f) p = _
      rw [av_localized_fourier_shift]; rfl)
  have heq : regulatedAmp e f q = ∫ p, (ax81ExpWeight (e/2) p:ℂ)*FT f (p-q) ∂μ := by
    unfold regulatedAmp ax81ExpPairing
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by
      change (ax81ExpWeight (e/2) p:ℂ)*FourierTransform.fourier (avLocalizedTest q f) p = _
      rw [av_localized_fourier_shift]; rfl)
  have hsplit : amp 0 f q-regulatedAmp e f q =
      ∫ p, ((1:ℂ)-(ax81ExpWeight (e/2) p:ℂ))*FT f (p-q) ∂μ := by
    rw [amp,av_pair_localized_eval,heq]
    change (∫ p, FT f (p-q) ∂μ) - (∫ p, (ax81ExpWeight (e/2) p:ℂ)*FT f (p-q) ∂μ) = _
    rw [← MeasureTheory.integral_sub hfirst hsecond]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by change FT f (p-q) - (ax81ExpWeight (e/2) p:ℂ)*FT f (p-q) = _; ring)
  have herror : Integrable (fun p => ((1:ℂ)-(ax81ExpWeight (e/2) p:ℂ))*FT f (p-q)) μ := by
    apply (hfirst.sub hsecond).congr
    exact Eventually.of_forall (fun p => by simp only [Pi.sub_apply]; ring)
  rw [hsplit]
  calc
    _ ≤ ∫ p, ‖((1:ℂ)-(ax81ExpWeight (e/2) p:ℂ))*FT f (p-q)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (A*e*(1+‖q‖)^(L+1))*avDecay L p ∂μ := by
      apply integral_mono_ae herror.norm (hi.const_mul _)
      exact Eventually.of_forall (fun p => hbound e he p q)
    _ = _ := by rw [integral_const_mul]; ring

-- A positive frequency-dependent regulator replaces a nonuniform limit.
-- This theorem is exact for the actual mass-shell amplitude.

theorem ax92_regulator_rapid_transfer (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (h : ∀ L : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ q∈S, ∀ e : ℝ, 0<e →
      ‖regulatedAmp e f q‖≤A*(e^2)⁻¹*avDecay L q) :
    ax46Rapid (avPairVacuum 0) f S := by
  obtain ⟨M,C,hC,herr⟩ := ax92_regulator_error f
  intro N
  obtain ⟨A,hA,hdec⟩ := h ((N+M)+(N+M)+N)
  refine ⟨C+A,add_nonneg hC hA,?_⟩
  intro q hq
  let e := avDecay (N+M) q
  have he : 0<e := av_decay_positive _ _
  have h1 : e*(1+‖q‖)^M = avDecay N q := by
    dsimp [e]
    rw [Nat.add_comm N M]
    exact ax89_decay_mul M N q
  have h2 : (e^2)⁻¹*avDecay ((N+M)+(N+M)+N) q = avDecay N q := by
    dsimp [e,avDecay]
    rw [pow_add ((1:ℝ)+‖q‖) ((N+M)+(N+M)) N,
      pow_add ((1:ℝ)+‖q‖) (N+M) (N+M)]
    have hbase : 1+‖q‖≠0 := by positivity
    have hn : (1+‖q‖)^(N+M)≠0 := pow_ne_zero _ hbase
    have hN : (1+‖q‖)^N≠0 := pow_ne_zero _ hbase
    field_simp [hn,hN]
  change ‖amp 0 f q‖ ≤ _
  calc
    _ = ‖(amp 0 f q-regulatedAmp e f q)+regulatedAmp e f q‖ := by rw [sub_add_cancel]
    _ ≤ ‖amp 0 f q-regulatedAmp e f q‖+‖regulatedAmp e f q‖ := norm_add_le _ _
    _ ≤ C*e*(1+‖q‖)^M+A*(e^2)⁻¹*avDecay ((N+M)+(N+M)+N) q :=
      add_le_add (herr e he.le q) (hdec q hq e he)
    _ = _ := by rw [mul_assoc C,h1,mul_assoc A,h2]; ring

-- Compactification of the complex slopes. There is no singularity in the
-- compactified denominator for scale a in [3/4,5/4] and |u|≤1.

noncomputable def normalizedSlope (e b : ℝ) : ℂ := (e:ℂ)/(laplaceParameter e b)

noncomputable def scaleDenominator (a : ℝ) (u : ℂ) : ℂ := (a:ℂ)+(1-(a:ℂ))*u

noncomputable def scaleRatio (a : ℝ) (u : ℂ) : ℂ := u/scaleDenominator a u

theorem ax92_laplace_real_lower (e b : ℝ) (he : 0≤e) : e≤‖laplaceParameter e b‖ := by
  simpa only [ax81_laplace_real,abs_of_nonneg he] using Complex.abs_re_le_norm (laplaceParameter e b)

theorem ax92_normalized_slope_bound (e b : ℝ) (he : 0<e) : ‖normalizedSlope e b‖≤1 := by
  unfold normalizedSlope
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  exact (div_le_iff₀ (norm_pos_iff.mpr (ax81_laplace_ne e b he))).2
    (by simpa using ax92_laplace_real_lower e b he.le)

theorem ax92_scale_denominator_identity (e b a : ℝ) (he : 0<e) :
    scaleDenominator a (normalizedSlope e b) = laplaceParameter e (a*b)/laplaceParameter e b := by
  unfold scaleDenominator normalizedSlope
  have h := ax81_laplace_ne e b he
  field_simp [h]
  unfold laplaceParameter
  push_cast
  ring

theorem ax92_scale_ratio_identity (e b a : ℝ) (he : 0<e) :
    scaleRatio a (normalizedSlope e b) = normalizedSlope e (a*b) := by
  unfold scaleRatio
  rw [ax92_scale_denominator_identity e b a he]
  unfold normalizedSlope
  field_simp [ax81_laplace_ne e b he,ax81_laplace_ne e (a*b) he]

theorem ax92_scale_denominator_lower (a : ℝ) (u : ℂ) (ha : 3/4≤a) (hb : a≤5/4)
    (hu : ‖u‖≤1) : (1/2:ℝ)≤‖scaleDenominator a u‖ := by
  have hpos : 0≤a := by linarith
  have h1 : ‖((1:ℂ)-(a:ℂ))*u‖≤1/4 := by
    rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h2 : |1-a|≤1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ (1/4:ℝ)*1 := mul_le_mul h2 hu (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have htri := norm_add_le (scaleDenominator a u) (-((1-(a:ℂ))*u))
  have heq : scaleDenominator a u + -((1-(a:ℂ))*u) = (a:ℂ) := by unfold scaleDenominator; ring
  rw [heq,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos] at htri
  linarith

theorem ax92_scale_denominator_ne (a : ℝ) (u : ℂ) (ha : 3/4≤a) (hb : a≤5/4)
    (hu : ‖u‖≤1) : scaleDenominator a u≠0 := by
  intro h
  have hh := ax92_scale_denominator_lower a u ha hb hu
  rw [h,norm_zero] at hh
  norm_num at hh

theorem ax92_normalized_pair_scale (e a : ℝ) (he : 0<e) (ha : 0<a) (y : avPairSpace) :
    (e:ℂ)^2*pairPole e (a • y) =
      scaleRatio a (normalizedSlope e (branchArg 1 y))*
      scaleRatio a (normalizedSlope e (branchArg (-1) y)) := by
  rw [ax92_scale_ratio_identity e _ a he,ax92_scale_ratio_identity e _ a he]
  unfold pairPole
  rw [ax87b_separation_smul]
  change (e:ℂ)^2*radialPole e (a*(separation y).ofLp.1) ‖a • (separation y).ofLp.2‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,ax81_radial_pole_factor _ _ _ he]
  unfold branchArg pairTime pairRadius normalizedSlope
  have h1 : a*(separation y).ofLp.1-a*‖(separation y).ofLp.2‖ =
      a*((separation y).ofLp.1-1*‖(separation y).ofLp.2‖) := by ring
  have h2 : a*(separation y).ofLp.1+a*‖(separation y).ofLp.2‖ =
      a*((separation y).ofLp.1-(-1)*‖(separation y).ofLp.2‖) := by ring
  rw [h1,h2]
  field_simp [ax81_laplace_ne e _ he]

-- Exact Haar scaling, with the dimension supplied by the actual pair space.
-- This is the first step of a scale-averaging proof of nonstationarity.

theorem ax92_haar_dilation (F : avPairSpace → ℂ) (a : ℝ) (ha : 0<a) :
    (∫ y : avPairSpace, (a:ℂ)^(Module.finrank ℝ avPairSpace)*F (a • y)) = ∫ y, F y := by
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume F a (hR:=ha.le)]
  rw [Complex.real_smul]
  push_cast
  have ha' : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha'),one_mul]

noncomputable def scaleBump : ContDiffBump (1:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

noncomputable def scaleRho (a : ℝ) : ℝ := scaleBump.normed volume a

theorem ax92_scale_rho_integral (z : ℂ) : ∫ a : ℝ, (scaleRho a:ℂ)*z = z := by
  change (∫ a : ℝ, scaleBump.normed volume a • z) = z
  exact scaleBump.integral_normed_smul volume z

theorem ax92_scale_rho_support (a : ℝ) (ha : scaleRho a≠0) : 3/4<a ∧ a<5/4 := by
  have h : a∈Function.support (scaleBump.normed (volume : Measure ℝ)) := ha
  rw [scaleBump.support_normed_eq] at h
  change dist a 1 < (1/4:ℝ) at h
  rw [Real.dist_eq,abs_lt] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

-- Averaging over dilations does not change the integral. This removes the
-- need for a variable-coefficient Euler integration-by-parts theorem.

theorem ax92_haar_dilation_average (F : avPairSpace → ℂ) :
    (∫ a : ℝ, ∫ y : avPairSpace,
      (scaleRho a:ℂ)*((a:ℂ)^(Module.finrank ℝ avPairSpace)*F (a • y))) = ∫ y, F y := by
  have hEq : (fun a : ℝ => ∫ y : avPairSpace,
      (scaleRho a:ℂ)*((a:ℂ)^(Module.finrank ℝ avPairSpace)*F (a • y))) =
      fun a : ℝ => (scaleRho a:ℂ)*(∫ y : avPairSpace, F y) := by
    funext a
    rw [integral_const_mul]
    by_cases hz : scaleRho a=0
    · simp [hz]
    · have ha : 0<a := by linarith [(ax92_scale_rho_support a hz).1]
      rw [ax92_haar_dilation F a ha]
  rw [hEq,ax92_scale_rho_integral]

-- Exact unconditioned polynomial radial phase relation.

theorem ax92_scale_phase (a : ℝ) (y q : avPairSpace) :
    avLocalPhase q (a • y) = avLocalPhase (inner ℝ y q) a := by
  unfold avLocalPhase
  rw [real_inner_smul_left,Real.inner_apply]

-- The new route uses only a polynomial-cost estimate for the genuine
-- regulated configuration integral. The next lemma closes the reference WF
-- once that estimate has itself been formalized; there is no new axiom.

def DilationEstimate : Prop :=
  ∀ (x : avPairSpace) (c : ℝ) (f : SchwartzMap avPairSpace ℂ),
    0<c → HasCompactSupport (f : avPairSpace → ℂ) →
    (∀ y∈tsupport (f : avPairSpace → ℂ), dist y x≤c/2) →
    ∀ L : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ q∈radialCone x c, ∀ e : ℝ, 0<e →
      ‖regulatedAmp e f q‖≤A*(e^2)⁻¹*avDecay L q

theorem ax92_dilation_radial_cutoff (x : avPairSpace) (c : ℝ) (hc : 0<c) :
    ∃ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) ∧ f x=1 ∧
      ∀ y∈tsupport (f : avPairSpace → ℂ), dist y x≤c/2 := by
  obtain ⟨f,hf,hfx,hfs⟩ := ax49_cutoff_exists x (c/2) (by linarith)
  have hts : tsupport (f : avPairSpace → ℂ) ⊆ Metric.closedBall x (c/2) :=
    closure_minimal (hfs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  exact ⟨f,hf,hfx,fun y hy => Metric.mem_closedBall.mp (hts hy)⟩

theorem ax92_radial_regular_of_dilation (h : DilationEstimate) (x k : avPairSpace)
    (hi : inner ℝ x k≠0) : ax47RegularDirection (avPairVacuum 0) x k := by
  obtain ⟨c,hc,hk⟩ := ax92_radial_cone_exists x k hi
  obtain ⟨f,hf,hfx,hball⟩ := ax92_dilation_radial_cutoff x c hc
  refine ⟨f,hf,by rw [hfx]; exact one_ne_zero,radialCone x c,
    ax92_radial_cone_open x c,hk,ax92_radial_cone_zero x c,?_,?_⟩
  · intro q hq a ha
    exact ax92_radial_cone_scale x q c a ha hq
  · exact ax92_regulator_rapid_transfer f _ (h x c f hc hf hball)

theorem ax92_hadamard_of_dilation (h : DilationEstimate) :
    ax47Wavefront (avPairVacuum 0)=HadamardRelation := by
  apply ax91_hadamard_of_alignment_only
  intro x k hx hk
  apply (ax92_pair_alignment_iff_radial x k hx hk).2
  by_contra hi
  exact hk.2 (ax92_radial_regular_of_dilation h x k hi)

abbrev SmoothC (a : ℝ → ℂ) := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) a

abbrev SmoothR (a : ℝ → ℝ) := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) a

noncomputable def osc (φ : ℝ → ℝ) (lam : ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * ↑(lam * φ x))

theorem osc_norm (φ : ℝ → ℝ) (lam x : ℝ) : ‖osc φ lam x‖ = 1 := by
  rw [osc, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem osc_derivative (φ : ℝ → ℝ) (lam x : ℝ) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (osc φ lam) (Complex.I * (lam:ℂ) * ((deriv φ x : ℝ):ℂ) * osc φ lam x) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hφ.hasDerivAt.const_mul lam)
  have h' := h.const_mul Complex.I
  have hd := ((Complex.hasDerivAt_exp (Complex.I * ↑(lam*φ x))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h'
  apply hd.congr_deriv
  change (Complex.I * ((lam * deriv φ x : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((lam * φ x : ℝ) : ℂ)) = _
  simp only [osc, Complex.ofReal_mul]
  ring

theorem osc_smooth (φ : ℝ → ℝ) (lam : ℝ) (hφ : SmoothR φ) : SmoothC (osc φ lam) := by
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)))

noncomputable def step (b a : ℝ → ℂ) : ℝ → ℂ := deriv (fun x => b x*a x)

noncomputable def iterate (b : ℝ → ℂ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, a => a
  | n+1, a => step b (iterate b n a)

theorem step_smooth (b a : ℝ → ℂ) (hb : SmoothC b) (ha : SmoothC a) : SmoothC (step b a) := by
  exact (contDiff_infty_iff_deriv.mp (hb.mul ha)).2

theorem step_compact (b a : ℝ → ℂ) (ha : HasCompactSupport a) : HasCompactSupport (step b a) :=
  (ha.mul_left (f:=b)).deriv

theorem iterate_smooth (b a : ℝ → ℂ) (hb : SmoothC b) (ha : SmoothC a) (n : ℕ) : SmoothC (iterate b n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact step_smooth b _ hb ih

theorem iterate_compact (b a : ℝ → ℂ) (ha : HasCompactSupport a) (n : ℕ) : HasCompactSupport (iterate b n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact step_compact b _ ih

noncomputable def oscillatoryIntegral (φ : ℝ → ℝ) (lam : ℝ) (a : ℝ → ℂ) : ℂ := ∫ x, a x*osc φ lam x

theorem oscillatory_integrable (φ : ℝ → ℝ) (lam : ℝ) (a : ℝ → ℂ) (hφ : SmoothR φ) (ha : SmoothC a)
    (hc : HasCompactSupport a) : Integrable (fun x => a x*osc φ lam x) volume :=
  (ha.continuous.mul (osc_smooth φ lam hφ).continuous).integrable_of_hasCompactSupport hc.mul_right

theorem oscillatory_bound (φ : ℝ → ℝ) (lam : ℝ) (a : ℝ → ℂ) :
    ‖oscillatoryIntegral φ lam a‖ ≤ ∫ x, ‖a x‖ := by
  unfold oscillatoryIntegral
  calc
    _ ≤ ∫ x, ‖a x*osc φ lam x‖ := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [norm_mul,osc_norm,mul_one]

-- The reciprocal can be any smooth extension on the support, not a
-- globally defined reciprocal across zeros of the phase gradient.

theorem oscillatory_ibp (φ : ℝ → ℝ) (b a : ℝ → ℂ) (lam : ℝ)
    (hφ : SmoothR φ) (hb : SmoothC b) (ha : SmoothC a) (hc : HasCompactSupport a)
    (hinv : ∀ x, a x * (b x * ((deriv φ x : ℝ):ℂ)) = a x) :
    (Complex.I*(lam:ℂ))*oscillatoryIntegral φ lam a = -oscillatoryIntegral φ lam (step b a) := by
  let F : ℝ → ℂ := fun x => (b x*a x)*osc φ lam x
  have hF (x : ℝ) : HasDerivAt F (step b a x*osc φ lam x + (Complex.I*(lam:ℂ))*(a x*osc φ lam x)) x := by
    have hd := ((hb.mul ha).differentiable (by simp) x).hasDerivAt.mul
      (osc_derivative φ lam x (hφ.differentiable (by simp) x))
    apply hd.congr_deriv
    change step b a x*osc φ lam x + (b x*a x)*(Complex.I*(lam:ℂ)*((deriv φ x : ℝ):ℂ)*osc φ lam x) = _
    have he := hinv x
    calc
      _ = step b a x*osc φ lam x + (Complex.I*(lam:ℂ))*((a x*(b x*((deriv φ x : ℝ):ℂ)))*osc φ lam x) := by ring
      _ = _ := by rw [he]
  have hFc : HasCompactSupport F := (hc.mul_left (f:=b)).mul_right
  have hi := oscillatory_integrable φ lam (step b a) hφ (step_smooth b a hb ha) (step_compact b a hc)
  have hj := (oscillatory_integrable φ lam a hφ ha hc).const_mul (Complex.I*(lam:ℂ))
  have hFint : Integrable F volume := ((hb.mul ha).continuous.mul (osc_smooth φ lam hφ).continuous).integrable_of_hasCompactSupport hFc
  have hz := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hF (hi.add hj) hFint
  rw [MeasureTheory.integral_add hi hj,integral_const_mul] at hz
  unfold oscillatoryIntegral
  linear_combination hz

-- Repeated integration by parts gives the exact nth-order identity.

theorem oscillatory_iterate (φ : ℝ → ℝ) (b a : ℝ → ℂ) (lam : ℝ)
    (hφ : SmoothR φ) (hb : SmoothC b) (ha : SmoothC a) (hc : HasCompactSupport a)
    (hinv : ∀ n x, iterate b n a x * (b x * ((deriv φ x : ℝ):ℂ)) = iterate b n a x) (n : ℕ) :
    (-(Complex.I*(lam:ℂ)))^n * oscillatoryIntegral φ lam a = oscillatoryIntegral φ lam (iterate b n a) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    have h := oscillatory_ibp φ b (iterate b n a) lam hφ hb (iterate_smooth b a hb ha n) (iterate_compact b a hc n) (hinv n)
    calc
      _ = (-(Complex.I*(lam:ℂ))) * ((-(Complex.I*(lam:ℂ)))^n * oscillatoryIntegral φ lam a) := by rw [pow_succ]; ring
      _ = (-(Complex.I*(lam:ℂ))) * oscillatoryIntegral φ lam (iterate b n a) := by rw [ih]
      _ = oscillatoryIntegral φ lam (iterate b (n+1) a) := by rw [neg_mul,h,neg_neg]; rfl

theorem oscillatory_all_order_bound (φ : ℝ → ℝ) (b a : ℝ → ℂ) (lam : ℝ)
    (hφ : SmoothR φ) (hb : SmoothC b) (ha : SmoothC a) (hc : HasCompactSupport a)
    (hinv : ∀ n x, iterate b n a x * (b x * ((deriv φ x : ℝ):ℂ)) = iterate b n a x) (n : ℕ) :
    |lam|^n * ‖oscillatoryIntegral φ lam a‖ ≤ ∫ x, ‖iterate b n a x‖ := by
  have h := congrArg norm (oscillatory_iterate φ b a lam hφ hb ha hc hinv n)
  rw [norm_mul,norm_pow,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h]
  exact oscillatory_bound φ lam _

abbrev Params := ℂ × (ℂ × avPairSpace)

abbrev ScaleSpace := ℝ × Params

noncomputable def profile (f : SchwartzMap avPairSpace ℂ) (a : ℝ) (p : Params) : ℂ :=
  (scaleRho a : ℂ) * (a : ℂ)^(Module.finrank ℝ avPairSpace) * f (a • p.2.2) *
    scaleRatio a p.1 * scaleRatio a p.2.1

def unitParams : Set Params := {p | ‖p.1‖ ≤ 1 ∧ ‖p.2.1‖ ≤ 1}

theorem ax93_rho_smooth : SmoothR scaleRho := by
  exact scaleBump.contDiff_normed

theorem ax93_rho_outside (a : ℝ) (ha : a ∉ Icc (3/4:ℝ) (5/4)) : scaleRho a = 0 := by
  by_contra h
  obtain ⟨hl,hu⟩ := ax92_scale_rho_support a h
  exact ha ⟨hl.le,hu.le⟩

theorem ax93_profile_outside (f : SchwartzMap avPairSpace ℂ) (p : Params) (a : ℝ)
    (ha : a ∉ Icc (3/4:ℝ) (5/4)) : profile f a p = 0 := by
  simp [profile,ax93_rho_outside a ha]

theorem ax93_profile_compact (f : SchwartzMap avPairSpace ℂ) (p : Params) :
    HasCompactSupport (fun a => profile f a p) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (3/4:ℝ) (5/4)) isCompact_Icc
  intro a ha
  by_contra hn
  exact ha (ax93_profile_outside f p a hn)

theorem ax93_den_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
    (fun z : ScaleSpace => scaleDenominator z.1 z.2.1) := by
  unfold scaleDenominator
  have h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact h.add ((contDiff_const.sub h).mul (by fun_prop))

theorem ax93_den_second_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
    (fun z : ScaleSpace => scaleDenominator z.1 z.2.2.1) := by
  unfold scaleDenominator
  have h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact h.add ((contDiff_const.sub h).mul (by fun_prop))

theorem ax93_profile_joint_at (f : SchwartzMap avPairSpace ℂ) (z : ScaleSpace)
    (hz : z.2 ∈ unitParams) : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat)
      (Function.uncurry (profile f)) z := by
  by_cases ha : z.1 ∈ Icc (3/4:ℝ) (5/4)
  · have h1 : scaleDenominator z.1 z.2.1 ≠ 0 :=
      ax92_scale_denominator_ne _ _ ha.1 ha.2 hz.1
    have h2 : scaleDenominator z.1 z.2.2.1 ≠ 0 :=
      ax92_scale_denominator_ne _ _ ha.1 ha.2 hz.2
    have hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => (scaleRho z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ax93_rho_smooth.comp contDiff_fst)
    have hp : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
        (fun z : ScaleSpace => (z.1 : ℂ)^(Module.finrank ℝ avPairSpace)) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow _
    have hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => f (z.1 • z.2.2.2)) :=
      f.smooth'.comp (by fun_prop)
    have hu : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => z.2.1) := by fun_prop
    have hv : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ScaleSpace => z.2.2.1) := by fun_prop
    unfold Function.uncurry profile scaleRatio
    simp only [div_eq_mul_inv]
    exact (((hr.mul hp).mul hf).contDiffAt.mul (hu.contDiffAt.mul (ax93_den_smooth.contDiffAt.inv h1))).mul
      (hv.contDiffAt.mul (ax93_den_second_smooth.contDiffAt.inv h2))
  · have ho : IsOpen {z : ScaleSpace | z.1 ∉ Icc (3/4:ℝ) (5/4)} :=
      isClosed_Icc.isOpen_compl.preimage continuous_fst
    apply (contDiff_const (c := (0:ℂ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ha] with w hw
    exact ax93_profile_outside f w.2 w.1 hw

noncomputable def jets (f : SchwartzMap avPairSpace ℂ) (n : ℕ) : ℝ → Params → ℂ :=
  match n with
  | 0 => profile f
  | n+1 => fun a p => deriv (fun b => jets f n b p) a

theorem ax93_jets_joint (f : SchwartzMap avPairSpace ℂ) (n : ℕ) :
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (Function.uncurry (jets f n))
      ((univ : Set ℝ) ×ˢ unitParams) := by
  have H : ∀ j : ℕ, ∀ z : ScaleSpace, z.2 ∈ unitParams →
      ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (Function.uncurry (jets f j)) z := by
    intro j
    induction j with
    | zero => exact ax93_profile_joint_at f
    | succ j ih =>
      intro z hz
      have hd := ih z hz
      have hF : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat)
          (fderiv ℝ (Function.uncurry (jets f j))) z :=
        hd.fderiv_right (by simp)
      have hG := hF.clm_apply (contDiffAt_const (c := ((1:ℝ), (0:Params))))
      apply hG.congr_of_eventuallyEq
      have hnear : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (Function.uncurry (jets f j)) w := by
        have hd1 : ContDiffAt ℝ (1 : WithTop ENat) (Function.uncurry (jets f j)) z :=
          hd.of_le (by simp)
        exact (hd1.eventually (by norm_num)).mono
          (fun w hw => hw.differentiableAt (by simp))
      filter_upwards [hnear] with w hw
      have hline : HasDerivAt (fun a : ℝ => (a,w.2)) ((1:ℝ),(0:Params)) w.1 := by
        have hleft : HasDerivAt (fun a : ℝ => a) 1 w.1 := hasDerivAt_id w.1
        have hright : HasDerivAt (fun _ : ℝ => w.2) (0 : Params) w.1 :=
          hasDerivAt_const w.1 w.2
        exact hleft.prodMk hright
      exact (hw.hasFDerivAt.comp_hasDerivAt w.1 hline).deriv
  intro z hz
  exact (H n z hz.2).contDiffWithinAt

theorem ax93_profile_slice_smooth (f : SchwartzMap avPairSpace ℂ) (p : Params) (hp : p ∈ unitParams) :
    SmoothC (fun a => profile f a p) := by
  unfold SmoothC
  rw [contDiff_iff_contDiffAt]
  intro a
  have h := ax93_profile_joint_at f (a,p) hp
  exact h.comp a (by fun_prop : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun b : ℝ => (b,p)) a)

theorem ax93_jets_iterate (f : SchwartzMap avPairSpace ℂ) (p : Params) (n : ℕ) :
    (fun a => jets f n a p) = iterate (fun _ => 1) n (fun a => profile f a p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun a => deriv (fun b => jets f n b p) a) = step (fun _ => 1) (iterate (fun _ => 1) n (fun a => profile f a p))
    rw [ih]
    unfold step
    simp

theorem ax93_jets_outside (f : SchwartzMap avPairSpace ℂ) (p : Params) (n : ℕ) (a : ℝ)
    (ha : a ∉ Icc (3/4:ℝ) (5/4)) : jets f n a p = 0 := by
  induction n generalizing a with
  | zero => exact ax93_profile_outside f p a ha
  | succ n ih =>
    change deriv (fun b => jets f n b p) a = 0
    have h : (fun b => jets f n b p) =ᶠ[𝓝 a] (fun _ => (0:ℂ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ha] with b hb
      exact ih b hb
    rw [h.deriv_eq]
    simp

noncomputable def compactParams (R : ℝ) : Set Params :=
  Metric.closedBall (0:ℂ) 1 ×ˢ (Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:avPairSpace) R)

theorem ax93_params_compact (R : ℝ) : IsCompact (compactParams R) :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem ax93_params_unit (R : ℝ) : compactParams R ⊆ unitParams := by
  intro p hp
  exact ⟨by simpa [dist_zero_right] using hp.1,by simpa [dist_zero_right] using hp.2.1⟩

theorem ax93_uniform_jet_bound (f : SchwartzMap avPairSpace ℂ) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ compactParams R, ∀ a : ℝ, ‖jets f n a p‖ ≤ C := by
  let K := Icc (3/4:ℝ) (5/4) ×ˢ compactParams R
  have hK : IsCompact K := isCompact_Icc.prod (ax93_params_compact R)
  have hsub : K ⊆ (univ : Set ℝ) ×ˢ unitParams := fun z hz => ⟨mem_univ _, ax93_params_unit R hz.2⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((ax93_jets_joint f n).continuousOn.mono hsub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp a
  by_cases ha : a ∈ Icc (3/4:ℝ) (5/4)
  · exact (hC (a,p) ⟨ha,hp⟩).trans (le_max_left _ _)
  · rw [ax93_jets_outside f p n a ha,norm_zero]
    exact le_max_right _ _

-- Integrate the compact pointwise majorant, without assuming an oscillatory estimate.

theorem ax93_compact_integral_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (K : Set E) (hK : IsCompact K) (F : E → ℂ) (hF : Integrable F μ)
    (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ x, ‖F x‖ ≤ C) (hz : ∀ x ∉ K, F x = 0) :
    (∫ x, ‖F x‖ ∂μ) ≤ C * (μ K).toReal := by
  have hm : MeasurableSet K := hK.measurableSet
  have hfin : μ K < ⊤ := hK.measure_lt_top
  have hi : Integrable (K.indicator (fun _ : E => C)) μ := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const hfin.ne (by simp)
  calc
    _ ≤ ∫ x, K.indicator (fun _ : E => C) x ∂μ := by
      apply integral_mono hF.norm hi
      intro x
      by_cases hx : x ∈ K
      · simpa [Set.indicator_of_mem hx] using hb x
      · simp [Set.indicator_of_notMem hx,hz x hx]
    _ = _ := by rw [integral_indicator hm,integral_const]; simp [smul_eq_mul,mul_comm,Measure.real]

theorem ax93_uniform_jet_L1 (f : SchwartzMap avPairSpace ℂ) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ compactParams R, (∫ a : ℝ, ‖jets f n a p‖) ≤ C := by
  obtain ⟨C,hC,hb⟩ := ax93_uniform_jet_bound f R n
  let K := Icc (3/4:ℝ) (5/4)
  refine ⟨C*(volume K).toReal,mul_nonneg hC ENNReal.toReal_nonneg,?_⟩
  intro p hp
  have hs := ax93_profile_slice_smooth f p (ax93_params_unit R hp)
  have hsm := iterate_smooth (fun _ => 1) _ contDiff_const hs n
  have hc := iterate_compact (fun _ => 1) _ (ax93_profile_compact f p) n
  have hi : Integrable (fun a => jets f n a p) volume := by
    rw [ax93_jets_iterate]
    exact hsm.continuous.integrable_of_hasCompactSupport hc
  exact ax93_compact_integral_bound volume K isCompact_Icc _ hi C hC (hb p hp)
    (fun a ha => ax93_jets_outside f p n a ha)

theorem ax93_uniform_oscillation (f : SchwartzMap avPairSpace ℂ) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ compactParams R, ∀ lam : ℝ,
      |lam|^n * ‖oscillatoryIntegral id lam (fun a => profile f a p)‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := ax93_uniform_jet_L1 f R n
  refine ⟨C,hC,?_⟩
  intro p hp lam
  have h := oscillatory_all_order_bound id (fun _ => 1) (fun a => profile f a p) lam
    contDiff_id contDiff_const (ax93_profile_slice_smooth f p (ax93_params_unit R hp))
    (ax93_profile_compact f p) (by intro j a; simp) n
  rw [← ax93_jets_iterate f p n] at h
  exact h.trans (hb p hp)

noncomputable def actualParams (e : ℝ) (y : avPairSpace) : Params :=
  (normalizedSlope e (branchArg 1 y),normalizedSlope e (branchArg (-1) y),y)

theorem ax93_actual_params_mem (e : ℝ) (he : 0 < e) (y : avPairSpace) (R : ℝ) (hy : ‖y‖ ≤ R) :
    actualParams e y ∈ compactParams R := by
  exact ⟨by simpa [actualParams,dist_zero_right] using ax92_normalized_slope_bound e (branchArg 1 y) he,
    by simpa [actualParams,dist_zero_right] using ax92_normalized_slope_bound e (branchArg (-1) y) he,
    by simpa [actualParams,dist_zero_right] using hy⟩

theorem ax93_actual_profile_identity (e : ℝ) (he : 0 < e) (f : SchwartzMap avPairSpace ℂ)
    (a : ℝ) (y : avPairSpace) :
    profile f a (actualParams e y) = (e:ℂ)^2 * ((scaleRho a:ℂ) *
      ((a:ℂ)^(Module.finrank ℝ avPairSpace) * (pairPole e (a • y) * f (a • y)))) := by
  by_cases hz : scaleRho a = 0
  · simp [profile,hz]
  · have ha : 0 < a := by linarith [(ax92_scale_rho_support a hz).1]
    unfold profile actualParams
    dsimp only
    rw [mul_assoc ( (scaleRho a:ℂ) * (a:ℂ) ^ Module.finrank ℝ avPairSpace * f (a • y)),
      ← ax92_normalized_pair_scale e a he ha y]
    ring

theorem ax93_support_outer (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace) (c : ℝ) (_hc : 0 < c)
    (hball : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2)
    (a : ℝ) (y : avPairSpace) (ha : scaleRho a ≠ 0) (hf : f (a • y) ≠ 0) :
    ‖y‖ ≤ 2*(‖x‖+c/2) := by
  have hpos : 0 < a := by linarith [(ax92_scale_rho_support a ha).1]
  have hs : a • y ∈ Function.support (f : avPairSpace → ℂ) := hf
  have ht : a • y ∈ tsupport (f : avPairSpace → ℂ) := subset_closure hs
  have h1 : dist (a • y) x ≤ c/2 := hball (a • y) ht
  have htri : dist (a • y) (0 : avPairSpace) ≤ dist (a • y) x + dist x 0 :=
    dist_triangle (a • y) x 0
  simp only [dist_zero_right] at htri
  have h2 : ‖a • y‖ ≤ ‖x‖+c/2 := by linarith only [htri,h1]
  have hy : ‖a • y‖ = a * ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  rw [hy] at h2
  have hh : (1/2:ℝ)*‖y‖ ≤ a*‖y‖ :=
    mul_le_mul_of_nonneg_right (by linarith [(ax92_scale_rho_support a ha).1]) (norm_nonneg y)
  linarith only [h2,hh]

theorem ax93_support_frequency (f : SchwartzMap avPairSpace ℂ) (x y q : avPairSpace) (c a : ℝ)
    (hc : 0 < c) (hball : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2)
    (hq : q ∈ radialCone x c) (ha : scaleRho a ≠ 0) (hf : f (a • y) ≠ 0) :
    (2*c/5)*‖q‖ ≤ |inner ℝ y q| := by
  obtain ⟨hl,hu⟩ := ax92_scale_rho_support a ha
  have hpos : 0<a := by linarith
  have hh := ax92_radial_cone_uniform x (a • y) q c hc (hball _ (subset_closure (show a • y ∈ Function.support (f : avPairSpace → ℂ) from hf))) hq
  rw [real_inner_smul_left,abs_mul,abs_of_pos hpos] at hh
  have hm := mul_le_mul_of_nonneg_right hu.le (abs_nonneg (inner ℝ y q))
  linarith

-- Polynomial-to-Schwartz conversion for the normalized inner integral.

theorem ax93_two_order_decay (B C d t v : ℝ) (n : ℕ) (hB : 0≤B) (hC : 0≤C)
    (hd : 0<d) (ht : 0≤t) (hv : 0≤v) (h0 : v≤B) (hn : (d*t)^n*v≤C) :
    v ≤ (2^n * (B+C/(d^n))) * ((1+t)^n)⁻¹ := by
  have hp : 0 < (1+t)^n := pow_pos (by linarith) _
  apply (le_div_iff₀ hp).2
  change v * (1+t)^n ≤ _
  by_cases h : t≤1
  · have hpow : (1+t)^n ≤ (2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hbc : B ≤ B+C/d^n := le_add_of_nonneg_right (div_nonneg hC (pow_nonneg hd.le _))
    calc
      _ ≤ B * 2^n := mul_le_mul h0 hpow (pow_nonneg (by positivity) _) hB
      _ ≤ _ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hbc (by positivity)
  · have ht1 : 1≤t := by linarith
    have hpow : (1+t)^n ≤ (2*t)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hnv : t^n*v ≤ C/d^n := by
      apply (le_div_iff₀ (pow_pos hd _)).2
      rw [mul_pow] at hn
      calc
        _ = (d^n*t^n)*v := by ring
        _ ≤ C := hn
    calc
      _ ≤ v*(2*t)^n := mul_le_mul_of_nonneg_left hpow hv
      _ = 2^n*(t^n*v) := by rw [mul_pow]; ring
      _ ≤ 2^n*(C/d^n) := mul_le_mul_of_nonneg_left hnv (by positivity)
      _ ≤ _ := by gcongr; linarith

-- Exact integration transfer; joint integrability is made an explicit premise
-- here, not hidden in the final physical conclusion.

theorem ax93_average_identity (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace) :
    (∫ a : ℝ, ∫ y : avPairSpace, (scaleRho a:ℂ)*
      ((a:ℂ)^(Module.finrank ℝ avPairSpace)*(pairPole e (a • y)*avLocalizedTest q f (a • y)))) =
      regulatedAmp e f q := by
  rw [ax92_regulated_amp_configuration e he f q]
  exact ax92_haar_dilation_average (fun y => pairPole e y*avLocalizedTest q f y)

noncomputable def joint (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (q : avPairSpace)
    (z : ℝ × avPairSpace) : ℂ :=
  (e:ℂ)^2 * ((scaleRho z.1:ℂ) * ((z.1:ℂ)^(Module.finrank ℝ avPairSpace) *
    (pairPole e (z.1 • z.2) * avLocalizedTest q f (z.1 • z.2))))

theorem ax93c_joint_continuous (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ)
    (q : avPairSpace) : Continuous (joint e f q) := by
  have hk : Continuous (pairPole e) := by
    have h : pairPole e = regulatedKernel e := funext (fun y => (ax86_exact_pair_kernel e he y).symm)
    rw [h]
    exact ax84_kernel_continuous e he
  have hs : Continuous (fun z : ℝ × avPairSpace => z.1 • z.2) := continuous_fst.smul continuous_snd
  have hr : Continuous (fun z : ℝ × avPairSpace => (scaleRho z.1:ℂ)) :=
    Complex.continuous_ofReal.comp (ax93_rho_smooth.continuous.comp continuous_fst)
  have hp : Continuous (fun z : ℝ × avPairSpace => (z.1:ℂ)^(Module.finrank ℝ avPairSpace)) :=
    (Complex.continuous_ofReal.comp continuous_fst).pow _
  exact continuous_const.mul (hr.mul (hp.mul ((hk.comp hs).mul ((avLocalizedTest q f).continuous.comp hs))))

theorem ax93c_joint_profile (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ)
    (q y : avPairSpace) (a : ℝ) :
    joint e f q (a,y) = profile f a (actualParams e y) * osc id (2*Real.pi*inner ℝ y q) a := by
  unfold joint
  rw [ax93_actual_profile_identity e he f a y, av_localized_test_eval, ax92_scale_phase]
  have h : avLocalPhase (inner ℝ y q) a = osc id (2*Real.pi*inner ℝ y q) a := by
    unfold avLocalPhase osc
    rw [Real.inner_apply]
    congr 1
    simp only [id_eq,Complex.ofReal_mul]
    ring
  rw [h]
  ring

theorem ax93c_joint_zero (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (q y : avPairSpace) (a : ℝ)
    (h : scaleRho a = 0 ∨ f (a • y) = 0) : joint e f q (a,y) = 0 := by
  rcases h with h|h
  · simp [joint,h]
  · simp [joint,av_localized_test_eval,h]

theorem ax93c_joint_support (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (x q : avPairSpace)
    (c : ℝ) (hc : 0<c)
    (hb : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2) :
    Function.support (joint e f q) ⊆ Icc (3/4:ℝ) (5/4) ×ˢ
      Metric.closedBall (0:avPairSpace) (2*(‖x‖+c/2)) := by
  rintro ⟨a,y⟩ hz
  have ha : scaleRho a ≠ 0 := fun h => hz (ax93c_joint_zero e f q y a (Or.inl h))
  have hf : f (a • y) ≠ 0 := fun h => hz (ax93c_joint_zero e f q y a (Or.inr h))
  obtain ⟨hl,hu⟩ := ax92_scale_rho_support a ha
  refine ⟨⟨hl.le,hu.le⟩,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ax93_support_outer f x c hc hb a y ha hf

theorem ax93c_joint_integrable (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ)
    (x q : avPairSpace) (c : ℝ) (hc : 0<c)
    (hb : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2) :
    Integrable (joint e f q) ((volume : Measure ℝ).prod (volume : Measure avPairSpace)) := by
  have hK : IsCompact (Icc (3/4:ℝ) (5/4) ×ˢ Metric.closedBall (0:avPairSpace) (2*(‖x‖+c/2))) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : HasCompactSupport (joint e f q) :=
    HasCompactSupport.of_support_subset_isCompact hK (ax93c_joint_support e f x q c hc hb)
  exact (ax93c_joint_continuous e he f q).integrable_of_hasCompactSupport hs

noncomputable def averaged (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (q y : avPairSpace) : ℂ :=
  ∫ a : ℝ, joint e f q (a,y)

theorem ax93c_averaged_identity (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ)
    (q y : avPairSpace) : averaged e f q y =
      oscillatoryIntegral id (2*Real.pi*inner ℝ y q) (fun a => profile f a (actualParams e y)) := by
  unfold averaged oscillatoryIntegral
  exact integral_congr_ae (Eventually.of_forall (fun a => ax93c_joint_profile e he f q y a))

theorem ax93c_averaged_outside (e : ℝ) (f : SchwartzMap avPairSpace ℂ) (x q y : avPairSpace)
    (c : ℝ) (hc : 0<c)
    (hb : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2)
    (hy : y ∉ Metric.closedBall (0:avPairSpace) (2*(‖x‖+c/2))) : averaged e f q y = 0 := by
  unfold averaged
  have hz : ∀ a : ℝ, joint e f q (a,y) = 0 := by
    intro a
    by_contra h
    exact hy (ax93c_joint_support e f x q c hc hb h).2
  simp only [hz,MeasureTheory.integral_zero]

theorem ax93c_averaged_integral (e : ℝ) (he : 0<e) (f : SchwartzMap avPairSpace ℂ)
    (x q : avPairSpace) (c : ℝ) (hc : 0<c)
    (hb : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2) :
    (∫ y : avPairSpace, averaged e f q y) = (e:ℂ)^2 * regulatedAmp e f q := by
  unfold averaged
  calc
    _ = ∫ a : ℝ, ∫ y : avPairSpace, joint e f q (a,y) := by
      symm
      exact integral_integral_swap (ax93c_joint_integrable e he f x q c hc hb)
    _ = _ := by
      unfold joint
      have h := congrArg (fun z : ℂ => (e:ℂ)^2 * z) (ax93_average_identity e he f q)
      simpa only [integral_const_mul] using h

-- The inner Fourier estimate is uniform in the regulator. If a profile
-- vanishes identically, no division by the phase frequency is needed.

theorem ax93c_averaged_decay (f : SchwartzMap avPairSpace ℂ) (x : avPairSpace) (c : ℝ) (hc : 0<c)
    (hb : ∀ z ∈ tsupport (f : avPairSpace → ℂ), dist z x ≤ c/2) (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ q ∈ radialCone x c, ∀ e : ℝ, 0<e → ∀ y : avPairSpace,
      ‖averaged e f q y‖ ≤ B*avDecay n q := by
  let R : ℝ := 2*(‖x‖+c/2)
  let d : ℝ := 2*Real.pi*(2*c/5)
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨B,hB,hzero⟩ := ax93_uniform_oscillation f R 0
  obtain ⟨C,hC,hn⟩ := ax93_uniform_oscillation f R n
  let D : ℝ := 2^n*(B+C/d^n)
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q hq e he y
  by_cases hy : y ∈ Metric.closedBall (0:avPairSpace) R
  · have hyr : ‖y‖≤R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    have hp := ax93_actual_params_mem e he y R hyr
    let lam : ℝ := 2*Real.pi*inner ℝ y q
    have h0 : ‖averaged e f q y‖≤B := by
      rw [ax93c_averaged_identity e he f q y]
      simpa only [pow_zero,one_mul] using hzero _ hp lam
    by_cases hnon : ∃ a : ℝ, scaleRho a ≠ 0 ∧ f (a • y) ≠ 0
    · obtain ⟨a,ha,hf⟩ := hnon
      have hfreq := ax93_support_frequency f x y q c a hc hb hq ha hf
      have hl : d*‖q‖≤|lam| := by
        dsimp [d,lam]
        rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
        calc
          _ = (2*Real.pi)*((2*c/5)*‖q‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfreq (by positivity)
      have hpow : (d*‖q‖)^n≤|lam|^n := pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) hl _
      have hn' : (d*‖q‖)^n*‖averaged e f q y‖≤C := by
        calc
          _ ≤ |lam|^n*‖averaged e f q y‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ ≤ C := by rw [ax93c_averaged_identity e he f q y]; exact hn _ hp lam
      exact ax93_two_order_decay B C d ‖q‖ ‖averaged e f q y‖ n hB hC hd
        (norm_nonneg _) (norm_nonneg _) h0 hn'
    · have hz : ∀ a : ℝ, joint e f q (a,y)=0 := by
        intro a
        by_cases ha : scaleRho a = 0
        · exact ax93c_joint_zero e f q y a (Or.inl ha)
        · have hf : f (a • y)=0 := by
            by_contra h
            exact hnon ⟨a,ha,h⟩
          exact ax93c_joint_zero e f q y a (Or.inr hf)
      have hz' : averaged e f q y=0 := by unfold averaged; simp only [hz,MeasureTheory.integral_zero]
      rw [hz',norm_zero]
      exact mul_nonneg hD (av_decay_positive n q).le
  · rw [ax93c_averaged_outside e f x q y c hc hb hy,norm_zero]
    exact mul_nonneg hD (av_decay_positive n q).le

-- The actual DilationEstimate is discharged, not assumed.

theorem ax93c_dilation_estimate : DilationEstimate := by
  intro x c f hc hf hb n
  obtain ⟨B,hB,hdec⟩ := ax93c_averaged_decay f x c hc hb n
  let K := Metric.closedBall (0:avPairSpace) (2*(‖x‖+c/2))
  let V : ℝ := ((volume : Measure avPairSpace) K).toReal
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨B*V,mul_nonneg hB hV,?_⟩
  intro q hq e he
  have hi : Integrable (averaged e f q) volume :=
    (ax93c_joint_integrable e he f x q c hc hb).integral_prod_right
  have hnorm : ‖(e:ℂ)^2*regulatedAmp e f q‖≤B*avDecay n q*V := by
    rw [← ax93c_averaged_integral e he f x q c hc hb]
    calc
      _ ≤ ∫ y : avPairSpace, ‖averaged e f q y‖ := norm_integral_le_integral_norm _
      _ ≤ _ := ax93_compact_integral_bound volume K (isCompact_closedBall _ _) _ hi
        (B*avDecay n q) (mul_nonneg hB (av_decay_positive n q).le)
        (hdec q hq e he) (fun y hy => ax93c_averaged_outside e f x q y c hc hb hy)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hnorm
  have hpos : 0<e^2 := pow_pos he _
  calc
    _ ≤ (B*avDecay n q*V)/(e^2) := (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hnorm)
    _ = _ := by rw [div_eq_mul_inv]; ring

-- No additional microlocal estimate is a premise of this theorem.

theorem ax93c_reference_hadamard : ax47Wavefront (avPairVacuum 0)=HadamardRelation :=
  ax92_hadamard_of_dilation ax93c_dilation_estimate

theorem ax93c_conformal_hadamard (g gi : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hgi : Function.HasTemperateGrowth gi)
    (hinv : ∀ z, g z*gi z=1) :
    ax47Wavefront (avPairConformal g (avPairVacuum 0))=HadamardRelation :=
  ax87_conformal_hadamard_of_reference g gi hg hgi hinv ax93c_reference_hadamard

noncomputable def geometricSubtraction (g K : avPairSpace → ℂ) : TemperedDistribution avPairSpace ℂ :=
  TemperedDistribution.smulLeftCLM ℂ (fun x => g x-pairDenominator x*K x) (avPairVacuum 0)

theorem ax94_denominator_smooth_multiplier (K : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K)
    (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum 0 (SchwartzMap.smulLeftCLM ℂ (fun x => pairDenominator x*K x) f) = ∫ x, f x*K x := by
  let F := SchwartzMap.smulLeftCLM ℂ K f
  have hDK := ax87_denominator_growth.fun_mul hK
  have hEq : SchwartzMap.smulLeftCLM ℂ (fun x => pairDenominator x*K x) f=denominatorTest F := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hDK,ax87_denominator_test_eval]
    change _=pairDenominator x*(SchwartzMap.smulLeftCLM ℂ K f) x
    rw [SchwartzMap.smulLeftCLM_apply_apply hK]
    ring
  rw [hEq,ax87_denominator_distribution]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (SchwartzMap.smulLeftCLM ℂ K f) x=f x*K x
    rw [SchwartzMap.smulLeftCLM_apply_apply hK]
    ring)

theorem ax94_distributional_subtraction (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (K : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K) :
    SmoothDifference (avPairConformal g (avPairVacuum 0)) (geometricSubtraction (avPairWeight g) K) K := by
  intro f _hf
  let M := avPairWeight g
  let DK := fun x : avPairSpace => pairDenominator x*K x
  have hM : Function.HasTemperateGrowth M := av_pair_weight_temperate g hg
  have hDK : Function.HasTemperateGrowth DK := ax87_denominator_growth.fun_mul hK
  have hSub : Function.HasTemperateGrowth (fun x => M x-DK x) := hM.fun_sub hDK
  rw [av_pair_conformal_eval,geometricSubtraction,TemperedDistribution.smulLeftCLM_apply_apply]
  change avPairVacuum 0 (SchwartzMap.smulLeftCLM ℂ M f)-
    avPairVacuum 0 (SchwartzMap.smulLeftCLM ℂ (fun x => M x-DK x) f)=_
  have he : SchwartzMap.smulLeftCLM ℂ (fun x => M x-DK x) f =
      SchwartzMap.smulLeftCLM ℂ M f-SchwartzMap.smulLeftCLM ℂ DK f := by
    ext x
    change SchwartzMap.smulLeftCLM ℂ (fun y => M y-DK y) f x =
      SchwartzMap.smulLeftCLM ℂ M f x - SchwartzMap.smulLeftCLM ℂ DK f x
    rw [SchwartzMap.smulLeftCLM_apply_apply hSub,SchwartzMap.smulLeftCLM_apply_apply hM,
      SchwartzMap.smulLeftCLM_apply_apply hDK]
    ring
  rw [he,map_sub,sub_sub_cancel]
  exact ax94_denominator_smooth_multiplier K hK f

theorem ax94_subtraction_wavefront (g gi : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (hgi : Function.HasTemperateGrowth gi) (hi : ∀ x, g x*gi x=1)
    (K : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K) :
    ax47Wavefront (geometricSubtraction (avPairWeight g) K)=HadamardRelation := by
  rw [← ax79_wavefront_local_smooth_transfer _ _ K hK.1 (ax94_distributional_subtraction g hg K hK)]
  exact ax93c_conformal_hadamard g gi hg hgi hi

theorem ax94_subtraction_coincidence (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (K : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace) (x : avSpaceTime) :
    ax47Wavefront (avPairConformal g (avPairVacuum 0)) =
      ax47Wavefront (geometricSubtraction (avPairWeight g) K) ∧
    Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x*ax79SmoothJet (vs i) K q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax79LocalSplit N c vs K x)) := by
  exact ax79_relative_renormalization _ _ K hK.1 (ax94_distributional_subtraction g hg K hK) N c vs x
end EBPDistributionA7

section PeriodicHadamardA7
open Filter Topology MeasureTheory
open scoped BigOperators SchwartzMap

theorem qar_a7_periodic_temperate (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) : Function.HasTemperateGrowth a := by
  refine ⟨ha,fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := SAP.hill_smooth_periodic_all_derivative_bounds hL ha hp n
  refine ⟨0,C,fun t => ?_⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hb t

noncomputable def qarA7ScaleWeight (a : ℝ → ℝ) (x : avSpaceTime) : ℂ :=
  (((a (timeProjection x))⁻¹ : ℝ):ℂ)

noncomputable def qarA7ScaleInverse (a : ℝ → ℝ) (x : avSpaceTime) : ℂ :=
  (a (timeProjection x):ℂ)

theorem qar_a7_scale_inverse_growth (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) :
    Function.HasTemperateGrowth (qarA7ScaleInverse a) :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((qar_a7_periodic_temperate a L hL ha hp).comp timeProjection.hasTemperateGrowth)

theorem qar_a7_scale_weight_growth (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) (hpos : ∀ t, 0<a t) :
    Function.HasTemperateGrowth (qarA7ScaleWeight a) := by
  have hs : SAP.HillSmooth (fun t => (a t)⁻¹) := ha.inv (fun t => (hpos t).ne')
  have hper : Function.Periodic (fun t => (a t)⁻¹) L := fun t => by simp only [hp t]
  exact Complex.hasTemperateGrowth_ofReal.comp
    ((qar_a7_periodic_temperate _ L hL hs hper).comp timeProjection.hasTemperateGrowth)

theorem qar_a7_scale_weight_inverse (a : ℝ → ℝ) (hpos : ∀ t, 0<a t) (x : avSpaceTime) :
    qarA7ScaleWeight a x*qarA7ScaleInverse a x=1 := by
  unfold qarA7ScaleWeight qarA7ScaleInverse
  rw [← Complex.ofReal_mul,inv_mul_cancel₀ (hpos (timeProjection x)).ne',Complex.ofReal_one]

theorem qar_a7_periodic_conformal_hadamard (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) (hpos : ∀ t, 0<a t) :
    ax47Wavefront (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0))=HadamardRelation :=
  ax93c_conformal_hadamard _ _ (qar_a7_scale_weight_growth a L hL ha hp hpos)
    (qar_a7_scale_inverse_growth a L hL ha hp) (qar_a7_scale_weight_inverse a hpos)

theorem qar_a7_periodic_conformal_bisolution (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) (hpos : ∀ t, 0<a t) :
    ax79ConjugateField (qarA7ScaleWeight a) (qarA7ScaleInverse a) avPairFirst
      (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0))=0 ∧
    ax79ConjugateField (qarA7ScaleWeight a) (qarA7ScaleInverse a) avPairSecond
      (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0))=0 :=
  ax79_conformal_vacuum_bisolution _ _ (qar_a7_scale_weight_growth a L hL ha hp hpos)
    (qar_a7_scale_inverse_growth a L hL ha hp) (qar_a7_scale_weight_inverse a hpos)

theorem qar_a7_periodic_relative_hadamard (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) (hpos : ∀ t, 0<a t)
    (W : TemperedDistribution avPairSpace ℂ) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0)) K) :
    ax47Wavefront W=HadamardRelation := by
  rw [ax79_wavefront_local_smooth_transfer _ _ K hK h]
  exact qar_a7_periodic_conformal_hadamard a L hL ha hp hpos

theorem qar_a7_periodic_relative_renormalization (a : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : SAP.HillSmooth a) (hp : Function.Periodic a L) (hpos : ∀ t, 0<a t)
    (W : TemperedDistribution avPairSpace ℂ) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : SmoothDifference W (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0)) K)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace) (x : avSpaceTime) :
    ax47Wavefront W=HadamardRelation ∧
    Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x*ax79SmoothJet (vs i) K q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax79LocalSplit N c vs K x)) :=
  ⟨qar_a7_periodic_relative_hadamard a L hL ha hp hpos W K hK h,
   (ax79_relative_renormalization _ _ K hK h N c vs x).2⟩

-- The wavefront condition for the conformal reference does not force a
-- constant scale factor. This is not a claim about arbitrary massive states.
theorem qar_a7_nonconstant_periodic_hadamard_reference :
    ∃ (a : ℝ → ℝ) (L : ℝ), 0<L ∧ SAP.HillSmooth a ∧ Function.Periodic a L ∧
      (∀ t, 0<a t) ∧ (∃ t, a t≠a 0) ∧
      ax47Wavefront (avPairConformal (qarA7ScaleWeight a) (avPairVacuum 0))=HadamardRelation := by
  let a : ℝ → ℝ := fun t => 2+Real.cos t
  have hL : 0<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have ha : SAP.HillSmooth a := contDiff_const.add Real.contDiff_cos
  have hp : Function.Periodic a (2*Real.pi) := fun t => by simp [a,Real.cos_add_two_pi]
  have hpos : ∀ t, 0<a t := fun t => by dsimp [a]; linarith [Real.neg_one_le_cos t]
  refine ⟨a,2*Real.pi,hL,ha,hp,hpos,⟨Real.pi,?_⟩,qar_a7_periodic_conformal_hadamard a _ hL ha hp hpos⟩
  norm_num [a,Real.cos_pi]

end PeriodicHadamardA7


/-! A8. Cyclic stability without an invariant initial state. The covariance
is evolved by the actual real two-dimensional monodromy. The trace is the
sum of the two variances, not yet a renormalized stress tensor. -/
section CyclicStabilityA8
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA8Step (a b c d : ℝ) (C : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a^2*C.1+2*a*b*C.2.1+b^2*C.2.2,
   a*c*C.1+(a*d+b*c)*C.2.1+b*d*C.2.2,
   c^2*C.1+2*c*d*C.2.1+d^2*C.2.2)

noncomputable def qarA8Orbit (a b c d : ℝ) (C : ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => C
  | n+1 => qarA8Step a b c d (qarA8Orbit a b c d C n)

noncomputable def qarA8Det (C : ℝ × ℝ × ℝ) : ℝ := C.1*C.2.2-C.2.1^2
noncomputable def qarA8Trace (C : ℝ × ℝ × ℝ) : ℝ := C.1+C.2.2
noncomputable def qarA8Quad (C : ℝ × ℝ × ℝ) (x y : ℝ) : ℝ := SAP.quad C.1 C.2.1 C.2.2 x y

def qarA8Positive (C : ℝ × ℝ × ℝ) : Prop := SAP.PositiveForm C.1 C.2.1 C.2.2

def qarA8Bounded (a b c d : ℝ) : Prop :=
  ∃ C : ℝ × ℝ × ℝ, qarA8Positive C ∧ 1/4 ≤ qarA8Det C ∧
    ∃ B : ℝ, ∀ n : ℕ, qarA8Trace (qarA8Orbit a b c d C n) ≤ B

theorem qar_a8_step_quad (a b c d : ℝ) (C : ℝ × ℝ × ℝ) (x y : ℝ) :
    qarA8Quad (qarA8Step a b c d C) x y=qarA8Quad C (a*x+c*y) (b*x+d*y) := by
  unfold qarA8Quad qarA8Step SAP.quad
  dsimp only
  ring

theorem qar_a8_step_det (a b c d : ℝ) (C : ℝ × ℝ × ℝ) :
    qarA8Det (qarA8Step a b c d C)=(a*d-b*c)^2*qarA8Det C := by
  unfold qarA8Det qarA8Step
  dsimp only
  ring

theorem qar_a8_step_positive (a b c d : ℝ) (C : ℝ × ℝ × ℝ) (hd : a*d-b*c=1)
    (hC : qarA8Positive C) : qarA8Positive (qarA8Step a b c d C) := by
  have hn : a≠0 ∨ b≠0 := by
    by_contra! h
    rw [h.1,h.2] at hd
    norm_num at hd
  constructor
  · have hp := SAP.quad_positive hC hn
    change 0<a^2*C.1+2*a*b*C.2.1+b^2*C.2.2
    unfold SAP.quad at hp
    convert hp using 1; ring
  · change 0<qarA8Det (qarA8Step a b c d C)
    rw [qar_a8_step_det,hd,one_pow,one_mul]
    exact hC.2

theorem qar_a8_orbit_det (a b c d : ℝ) (C : ℝ × ℝ × ℝ) (hd : a*d-b*c=1) (n : ℕ) :
    qarA8Det (qarA8Orbit a b c d C n)=qarA8Det C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qarA8Orbit,qar_a8_step_det,hd,one_pow,one_mul,ih]

theorem qar_a8_orbit_positive (a b c d : ℝ) (C : ℝ × ℝ × ℝ) (hd : a*d-b*c=1)
    (hC : qarA8Positive C) (n : ℕ) : qarA8Positive (qarA8Orbit a b c d C n) := by
  induction n with
  | zero => exact hC
  | succ n ih => exact qar_a8_step_positive a b c d _ hd ih

theorem qar_a8_orbit_uncertainty (a b c d : ℝ) (C : ℝ × ℝ × ℝ) (hd : a*d-b*c=1)
    (hC : 1/4≤qarA8Det C) (n : ℕ) : 1/4≤qarA8Det (qarA8Orbit a b c d C n) := by
  rwa [qar_a8_orbit_det a b c d C hd n]

theorem qar_a8_quad_nonnegative (C : ℝ × ℝ × ℝ) (hC : qarA8Positive C) (x y : ℝ) :
    0≤qarA8Quad C x y := by
  by_cases hn : x≠0 ∨ y≠0
  · exact (SAP.quad_positive hC hn).le
  · push Not at hn
    simp [qarA8Quad,SAP.quad,hn.1,hn.2]

theorem qar_a8_trace_quad_identity (C : ℝ × ℝ × ℝ) (x y : ℝ) :
    qarA8Quad C x y+qarA8Quad C (-y) x=qarA8Trace C*(x^2+y^2) := by
  unfold qarA8Quad qarA8Trace SAP.quad
  ring

theorem qar_a8_quad_le_trace (C : ℝ × ℝ × ℝ) (hC : qarA8Positive C) (x y : ℝ) :
    qarA8Quad C x y≤qarA8Trace C*(x^2+y^2) := by
  linarith [qar_a8_trace_quad_identity C x y,qar_a8_quad_nonnegative C hC (-y) x]

theorem qar_a8_quad_scale (C : ℝ × ℝ × ℝ) (r x y : ℝ) :
    qarA8Quad C (r*x) (r*y)=r^2*qarA8Quad C x y := SAP.quad_scale r _ _ _ x y

theorem qar_a8_eigen_observable (a b c d r x y : ℝ) (C : ℝ × ℝ × ℝ)
    (hx : a*x+c*y=r*x) (hy : b*x+d*y=r*y) (n : ℕ) :
    qarA8Quad (qarA8Orbit a b c d C n) x y=(r^2)^n*qarA8Quad C x y := by
  induction n with
  | zero => simp [qarA8Orbit]
  | succ n ih =>
    rw [qarA8Orbit,qar_a8_step_quad,hx,hy,qar_a8_quad_scale,ih,pow_succ]
    ring

theorem qar_a8_eigen_trace_lower (a b c d r x y : ℝ) (C : ℝ × ℝ × ℝ)
    (hd : a*d-b*c=1) (hC : qarA8Positive C) (hn : x≠0 ∨ y≠0)
    (hx : a*x+c*y=r*x) (hy : b*x+d*y=r*y) (n : ℕ) :
    (qarA8Quad C x y/(x^2+y^2))*(r^2)^n≤qarA8Trace (qarA8Orbit a b c d C n) := by
  have hs : 0<x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero h)
  have h := qar_a8_quad_le_trace _ (qar_a8_orbit_positive a b c d C hd hC n) x y
  rw [qar_a8_eigen_observable a b c d r x y C hx hy n] at h
  have hh : (r^2)^n*qarA8Quad C x y/(x^2+y^2)≤qarA8Trace (qarA8Orbit a b c d C n) :=
    (div_le_iff₀ hs).2 h
  convert hh using 1; ring

theorem qar_a8_hyperbolic_trace_growth (a b c d : ℝ) (C : ℝ × ℝ × ℝ)
    (hd : a*d-b*c=1) (hg : 4<(a+d)^2) (hC : qarA8Positive C) :
    ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n : ℕ, A*R^n≤qarA8Trace (qarA8Orbit a b c d C n) := by
  obtain ⟨m,r,hm,hr,hmr,hm0,hm1,hr1⟩ := SAP.hill_hyperbolic_root_separation (a+d) hg
  have hdt : a*d-c*b=1 := by linarith [show c*b=b*c by ring]
  obtain ⟨x,y,hn,hx,hy⟩ := (SAP.hill_real_multiplier_iff hdt).mpr hr
  have hs : 0<x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero h)
  refine ⟨qarA8Quad C x y/(x^2+y^2),r^2,div_pos (SAP.quad_positive hC hn) hs,?_,?_⟩
  · rw [← sq_abs r]
    nlinarith [sq_nonneg (|r|-1)]
  · exact qar_a8_eigen_trace_lower a b c d r x y C hd hC hn hx hy

theorem qar_a8_exponential_lower_unbounded (A R : ℝ) (hA : 0<A) (hR : 1<R)
    (f : ℕ → ℝ) (h : ∀ n, A*R^n≤f n) : ∀ B : ℝ, ∃ n, B<f n := by
  intro B
  have ht : Tendsto (fun n : ℕ => R^n) atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt hR
  have he : ∀ᶠ n : ℕ in atTop, B/A+1≤R^n := ht (eventually_ge_atTop _)
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨n,lt_of_lt_of_le ?_ (h n)⟩
  have hh := mul_le_mul_of_nonneg_left hn hA.le
  have heq : A*(B/A+1)=B+A := by field_simp
  rw [heq] at hh
  linarith

theorem qar_a8_hyperbolic_unbounded (a b c d : ℝ) (C : ℝ × ℝ × ℝ)
    (hd : a*d-b*c=1) (hg : 4<(a+d)^2) (hC : qarA8Positive C) :
    ∀ B : ℝ, ∃ n, B<qarA8Trace (qarA8Orbit a b c d C n) := by
  obtain ⟨A,R,hA,hR,h⟩ := qar_a8_hyperbolic_trace_growth a b c d C hd hg hC
  exact qar_a8_exponential_lower_unbounded A R hA hR _ h

theorem qar_a8_bounded_trace_band (a b c d : ℝ) (hd : a*d-b*c=1)
    (h : qarA8Bounded a b c d) : (a+d)^2≤4 := by
  obtain ⟨C,hC,_,B,hB⟩ := h
  by_contra! hg
  obtain ⟨n,hn⟩ := qar_a8_hyperbolic_unbounded a b c d C hd hg hC B
  exact (not_lt_of_ge (hB n)) hn

theorem qar_a8_invariant_step (a b c d : ℝ) (C : ℝ × ℝ × ℝ)
    (h : SAP.InvariantForm a c b d C.1 C.2.1 C.2.2) : qarA8Step a b c d C=C := by
  obtain ⟨h1,h2,h3⟩ := SAP.invariant_coefficients h
  apply Prod.ext
  · change a^2*C.1+2*a*b*C.2.1+b^2*C.2.2=C.1
    linear_combination h1
  · apply Prod.ext
    · change a*c*C.1+(a*d+b*c)*C.2.1+b*d*C.2.2=C.2.1
      linear_combination h2
    · change c^2*C.1+2*c*d*C.2.1+d^2*C.2.2=C.2.2
      linear_combination h3

theorem qar_a8_invariant_orbit (a b c d : ℝ) (C : ℝ × ℝ × ℝ)
    (h : SAP.InvariantForm a c b d C.1 C.2.1 C.2.2) (n : ℕ) : qarA8Orbit a b c d C n=C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qarA8Orbit,ih,qar_a8_invariant_step a b c d C h]

theorem qar_a8_covariance_bounded (a b c d u v w : ℝ) (h : SAP.QuantumCovariance a b c d u v w) :
    qarA8Bounded a b c d := by
  refine ⟨(u,v,w),h.1,h.2.2,u+w,fun n => ?_⟩
  rw [qar_a8_invariant_orbit a b c d (u,v,w) h.2.1]
  exact le_rfl

/-- Bounded trace of at least one genuine uncertainty-satisfying covariance
at every positive energy. No invariance of the initial covariance is assumed. -/
def qarA8CyclicStable (q : ℝ → ℝ) : Prop :=
  ∃ (L : ℝ) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L),
    ∀ E : ℝ, 0<E → let F := SAP.hillEnergyFrame q L hL hq hp E
      qarA8Bounded (F.y L) (F.z L) (F.p L) (F.r L)

theorem qar_a8_positive_trace_halfline (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (h : ∀ E : ℝ, 0<E → (SAP.hillEnergyTrace q L hL hq hp E)^2≤4) :
    Set.Ici (0:ℝ)⊆SAP.hillRealSpectrum hq := by
  rw [SAP.hill_real_spectrum_eq_discriminant hq hp hL]
  let A : Set ℝ := {E | (SAP.hillEnergyTrace q L hL hq hp E)^2≤4}
  have hc : IsClosed A := isClosed_le ((SAP.hill_energy_trace_continuous hL hq hp).pow 2) continuous_const
  have hs : Set.Ioi (0:ℝ)⊆A := fun E hE => h E hE
  have hh := closure_minimal hs hc
  rw [closure_Ioi] at hh
  exact hh

theorem qar_a8_cyclic_stable_iff (q : ℝ → ℝ) : qarA8CyclicStable q ↔ qarA6AnyPeriod q := by
  constructor
  · rintro ⟨L,hL,hq,hp,h⟩
    refine ⟨L,hL,hq,hp,(SAP.hill_sap_canonical_iff hL hq hp).mpr ?_⟩
    apply qar_a8_positive_trace_halfline q L hL hq hp
    intro E hE
    let F := SAP.hillEnergyFrame q L hL hq hp E
    exact qar_a8_bounded_trace_band _ _ _ _ (SAP.hill_frame_det F L) (h E hE)
  · rintro ⟨L,hL,hq,hp,h⟩
    refine ⟨L,hL,hq,hp,fun E hE => ?_⟩
    obtain ⟨u,v,w,hw⟩ := (SAP.hill_sap_positive_covariance_iff hL hq hp).mpr
      ((SAP.hill_sap_canonical_iff hL hq hp).mp h) E hE
    exact qar_a8_covariance_bounded _ _ _ _ u v w hw

theorem qar_a8_cyclic_affine_rigidity (f g : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA8CyclicStable (fun t => f t+x*g t)) : ∀ t, g t=g 0 :=
  qar_a6_any_uncountable_rigidity f g S hS (fun x hx => (qar_a8_cyclic_stable_iff _).mp (h x hx))

theorem qar_a8_cyclic_polynomial_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (S : Set ℝ)
    (hS : ¬ S.Countable) (h : ∀ x∈S, qarA8CyclicStable (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_real_poly_actual_rigidity a d S hS (fun x hx => (qar_a8_cyclic_stable_iff _).mp (h x hx))

theorem qar_a8_cyclic_scalar_rigidity (a f : ℝ → ℝ) (ha : ∀ t, 0<a t) (S : Set ℝ)
    (hS : ¬ S.Countable) (h : ∀ x∈S, qarA8CyclicStable (scalarMode a f x)) : ∀ t, a t=a 0 :=
  qar_a6_any_scalar_rigidity f a ha S hS (fun x hx => (qar_a8_cyclic_stable_iff _).mp (h x hx))

end CyclicStabilityA8

/-! A8. Massless minimal scalar: a positive periodic scale factor is a
zero-energy ground profile. An exact Riccati factorization excludes all
negative Bloch energies. The SAP finite-edge reconstruction then proves
that absence of positive gaps forces a constant scale factor. -/
section MinimalScalarA8
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 4000000

noncomputable def qarA8Minimal (a dda : ℝ → ℝ) : ℝ → ℝ := fun t => -(dda t/a t)
noncomputable def qarA8Riccati (a da : ℝ → ℝ) : ℝ → ℝ := fun t => da t/a t
noncomputable def qarA8Flux (b : ℝ → ℝ) (u v : ℝ → ℂ) (t : ℝ) : ℝ :=
  (u t).re*(v t).re+(u t).im*(v t).im-b t*((u t).re^2+(u t).im^2)
noncomputable def qarA8FluxDensity (b : ℝ → ℝ) (u v : ℝ → ℂ) (E t : ℝ) : ℝ :=
  ((v t).re-b t*(u t).re)^2+((v t).im-b t*(u t).im)^2-E*((u t).re^2+(u t).im^2)

theorem qar_a8_riccati_derivative (a da dda : ℝ → ℝ) (ha : ∀ t, 0<a t)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t) (t : ℝ) :
    HasDerivAt (qarA8Riccati a da) (-(qarA8Minimal a dda t)-(qarA8Riccati a da t)^2) t := by
  apply ((hdd t).div (hd t) (ne_of_gt (ha t))).congr_deriv
  unfold qarA8Minimal qarA8Riccati
  field_simp [ne_of_gt (ha t)]

theorem qar_a8_riccati_periodic (a da : ℝ → ℝ) (L : ℝ) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) : Function.Periodic (qarA8Riccati a da) L := by
  have hdp := qar_ebp_p_periodic_derivative_profile a da L hp hd
  intro t
  simp only [qarA8Riccati,hp t,hdp t]

theorem qar_a8_complex_square_rotation (m z : ℂ) (hm : SAP.HillUnitMultiplier m) :
    (m*z).re^2+(m*z).im^2=z.re^2+z.im^2 := by
  simp only [Complex.mul_re,Complex.mul_im]
  change m.re^2+m.im^2=1 at hm
  calc
    _ = (m.re^2+m.im^2)*(z.re^2+z.im^2) := by ring
    _ = _ := by rw [hm,one_mul]

theorem qar_a8_complex_inner_rotation (m z w : ℂ) (hm : SAP.HillUnitMultiplier m) :
    (m*z).re*(m*w).re+(m*z).im*(m*w).im=z.re*w.re+z.im*w.im := by
  simp only [Complex.mul_re,Complex.mul_im]
  change m.re^2+m.im^2=1 at hm
  calc
    _ = (m.re^2+m.im^2)*(z.re*w.re+z.im*w.im) := by ring
    _ = _ := by rw [hm,one_mul]

theorem qar_a8_flux_periodic (b : ℝ → ℝ) (u v : ℝ → ℂ) (L : ℝ) (m : ℂ)
    (hb : Function.Periodic b L) (hm : SAP.HillUnitMultiplier m)
    (hp : ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t) : Function.Periodic (qarA8Flux b u v) L := by
  intro t
  unfold qarA8Flux
  rw [(hp t).1,(hp t).2,hb t,qar_a8_complex_inner_rotation m _ _ hm,qar_a8_complex_square_rotation m _ hm]

theorem qar_a8_flux_derivative (q b : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2) t) (hu : SAP.HillComplexSolution q E u v) (t : ℝ) :
    HasDerivAt (qarA8Flux b u v) (qarA8FluxDensity b u v E t) t := by
  have hr := hu.1.1 t
  have hi := hu.2.1 t
  have hvr := hu.1.2 t
  have hvi := hu.2.2 t
  have h := ((hr.mul hvr).add (hi.mul hvi)).sub ((hb t).mul ((hr.pow 2).add (hi.pow 2)))
  apply h.congr_deriv
  unfold qarA8FluxDensity
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem qar_a8_flux_density_continuous (q b : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2) t) (hu : SAP.HillComplexSolution q E u v) :
    Continuous (qarA8FluxDensity b u v E) := by
  have hc : Continuous b := continuous_iff_continuousAt.mpr (fun t => (hb t).continuousAt)
  have hr : Continuous (fun t => (u t).re) := continuous_iff_continuousAt.mpr (fun t => (hu.1.1 t).continuousAt)
  have hi : Continuous (fun t => (u t).im) := continuous_iff_continuousAt.mpr (fun t => (hu.2.1 t).continuousAt)
  have hvr : Continuous (fun t => (v t).re) := continuous_iff_continuousAt.mpr (fun t => (hu.1.2 t).continuousAt)
  have hvi : Continuous (fun t => (v t).im) := continuous_iff_continuousAt.mpr (fun t => (hu.2.2 t).continuousAt)
  exact (((hvr.sub (hc.mul hr)).pow 2).add ((hvi.sub (hc.mul hi)).pow 2)).sub
    (continuous_const.mul ((hr.pow 2).add (hi.pow 2)))

theorem qar_a8_flux_density_nonnegative (b : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ) (hE : E≤0) (t : ℝ) :
    0≤qarA8FluxDensity b u v E t := by
  unfold qarA8FluxDensity
  have h := mul_nonpos_of_nonpos_of_nonneg hE (add_nonneg (sq_nonneg (u t).re) (sq_nonneg (u t).im))
  linarith [sq_nonneg ((v t).re-b t*(u t).re),sq_nonneg ((v t).im-b t*(u t).im)]

theorem qar_a8_flux_zero_forces_zero (b : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ) (hE : E<0) (t : ℝ)
    (h : qarA8FluxDensity b u v E t=0) : u t=0 ∧ v t=0 := by
  have h1 := sq_nonneg ((v t).re-b t*(u t).re)
  have h2 := sq_nonneg ((v t).im-b t*(u t).im)
  have h3 := sq_nonneg (u t).re
  have h4 := sq_nonneg (u t).im
  have h5 := mul_nonneg (neg_nonneg.mpr hE.le) (add_nonneg h3 h4)
  unfold qarA8FluxDensity at h
  have hz : (-E)*((u t).re^2+(u t).im^2)=0 := by linarith
  have hs := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hE.ne)
  have hr : (u t).re=0 := by nlinarith
  have hi : (u t).im=0 := by nlinarith
  have hv : (v t).re^2+(v t).im^2=0 := by simpa [hr,hi] using h
  constructor
  · apply Complex.ext <;> simp [hr,hi]
  · apply Complex.ext
    · have hvr : (v t).re=0 := by nlinarith [sq_nonneg (v t).im]
      simpa using hvr
    · have hvi : (v t).im=0 := by nlinarith [sq_nonneg (v t).re]
      simpa using hvi

theorem qar_a8_riccati_no_negative_bloch (q b : ℝ → ℝ) (L E : ℝ) (hL : 0<L) (hE : E<0)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2) t) (hp : Function.Periodic b L) :
    ¬ SAP.HillBlochBand q L E := by
  rintro ⟨m,hm,u,v,hu,hn,hper⟩
  have hz := qar_ebp_n_periodic_primitive_nonnegative (qarA8Flux b u v) (qarA8FluxDensity b u v E) L hL
    (qar_a8_flux_periodic b u v L m hp hm hper) (qar_a8_flux_density_continuous q b u v E hb hu)
    (qar_a8_flux_derivative q b u v E hb hu) (qar_a8_flux_density_nonnegative b u v E hE.le)
  have he := qar_a8_flux_zero_forces_zero b u v E hE 0 (hz 0)
  exact hn.elim (fun h => h he.1) (fun h => h he.2)

theorem qar_a8_riccati_spectrum_nonnegative (q b : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hpq : Function.Periodic q L)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2) t) (hpb : Function.Periodic b L) :
    SAP.hillRealSpectrum hq⊆Set.Ici (0:ℝ) := by
  intro E hE
  by_contra hn
  have h := (SAP.hill_real_spectrum_iff_band (SAP.hillEnergyFrame q L hL hq hpq E) hq hpq hL).mp hE
  have hneg : E < 0 := lt_of_not_ge (fun he => hn (Set.mem_Ici.mpr he))
  exact qar_a8_riccati_no_negative_bloch q b L E hL hneg hb hpb h

theorem qar_a8_no_negative_minimal_spectrum (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L) :
    SAP.hillRealSpectrum hq⊆Set.Ici (0:ℝ) :=
  qar_a8_riccati_spectrum_nonnegative _ _ L hL hq hpq (qar_a8_riccati_derivative a da dda ha hd hdd)
    (qar_a8_riccati_periodic a da L hp hd)

theorem qar_a8_minimal_periodic (a da dda : ℝ → ℝ) (L : ℝ) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t) :
    Function.Periodic (qarA8Minimal a dda) L := by
  have hdp := qar_ebp_p_periodic_derivative_profile a da L hp hd
  have hddp := qar_ebp_p_periodic_derivative_profile da dda L hdp hdd
  intro t
  simp only [qarA8Minimal,hp t,hddp t]

theorem qar_a8_minimal_continuous (a dda : ℝ → ℝ) (ha : Continuous a) (hdda : Continuous dda)
    (hpos : ∀ t, 0<a t) : Continuous (qarA8Minimal a dda) :=
  (hdda.div ha (fun t => (hpos t).ne')).neg

theorem qar_a8_simple_edge_in_spectrum (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ)
    (h : SAP.HillSimpleEdge hL hq hp E) : E∈SAP.hillRealSpectrum hq := by
  rw [SAP.hill_real_spectrum_eq_discriminant hq hp hL]
  exact h.1.le

theorem qar_a8_zero_genus_constant (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (hb : Set.Ici (0:ℝ)⊆SAP.hillRealSpectrum hq)
    (hn : SAP.hillRealSpectrum hq⊆Set.Ici (0:ℝ)) : ∀ t, q t=q 0 := by
  obtain ⟨d,hd⟩ := SAP.hill_s300_admissible_actual_data hL hq hp ((SAP.hill_sap_canonical_iff hL hq hp).mpr hb)
  have hsub : d.A⊆({0}:Finset ℝ) := by
    intro E hE
    have he := (SAP.hill_s300_data_edges hL d E).mpr hE
    have he' := (SAP.hill_s300_edge_congr hL hd (SAP.hill_s300_data_continuous d)
      (SAP.hill_s300_data_periodic d) hq hp E).mp he
    have hpos : 0≤E := hn (qar_a8_simple_edge_in_spectrum q L hL hq hp E he')
    simpa using le_antisymm (d.nonpositive E hE) hpos
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton,d.card_eq] at hcard
  have hm : d.m=0 := by omega
  let s := SAP.hillS300DataSolution d
  have hP (t : ℝ) : s.P t=1 := by
    have hdeg := (s.degreeP t).trans hm
    have he := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hlead := s.monic t
    change (s.P t).leadingCoeff=1 at hlead
    rw [Polynomial.leadingCoeff,hdeg] at hlead
    rw [he,hlead,map_one]
  have ht (t : ℝ) : s.q t=(SAP.hillS300SortedCurve d.A d.card_eq).R.coeff 0 := by
    rw [s.trace t,hP t]
    have hz : 2*d.m=0 := by omega
    rw [hz]
    simp
  intro t
  have he : s.q=q := hd
  rw [← he,ht t,ht 0]

theorem qar_a8_minimal_gapless_rigidity (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (hb : Set.Ici (0:ℝ)⊆SAP.hillRealSpectrum hq) : ∀ t, a t=a 0 := by
  have hconst := qar_a8_zero_genus_constant _ L hL hq hpq hb
    (qar_a8_no_negative_minimal_spectrum a da dda L hL ha hp hd hdd hq hpq)
  let c : ℝ := dda 0/a 0
  have he (t : ℝ) : dda t=c*a t := by
    have hh := hconst t
    unfold qarA8Minimal at hh
    apply (div_eq_iff (ha t).ne').mp
    exact neg_injective hh
  have hdd' (t : ℝ) : HasDerivAt da (c*a t) t := by rw [← he t]; exact hdd t
  exact (qar_a6_periodic_positive_eigenprofile a da L c hL hp ha hd hdd').2

theorem qar_a8_minimal_sap_rigidity (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (h : SAP.HillSAPCanonicalPure hL hq hpq) : ∀ t, a t=a 0 :=
  qar_a8_minimal_gapless_rigidity a da dda L hL ha hp hd hdd hq hpq ((SAP.hill_sap_canonical_iff hL hq hpq).mp h)

theorem qar_a8_minimal_positive_gap (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (hn : ∃ t, a t≠a 0) : ∃ E : ℝ, 0<E ∧ 4<(SAP.hillEnergyTrace _ L hL hq hpq E)^2 := by
  by_contra! h
  obtain ⟨t,ht⟩ := hn
  apply ht
  exact qar_a8_minimal_gapless_rigidity a da dda L hL ha hp hd hdd hq hpq
    (qar_a8_positive_trace_halfline _ L hL hq hpq h) t

theorem qar_a8_open_positive_gap (q : ℝ → ℝ) (L : ℝ) (hL : 0<L) (hq : Continuous q)
    (hp : Function.Periodic q L) (E : ℝ) (hE : 0<E) (hg : 4<(SAP.hillEnergyTrace q L hL hq hp E)^2) :
    ∃ l r : ℝ, 0<l ∧ l<E ∧ E<r ∧ ∀ x∈Set.Ioo l r, 4<(SAP.hillEnergyTrace q L hL hq hp x)^2 := by
  let S : Set ℝ := Set.Ioi 0 ∩ {x | 4<(SAP.hillEnergyTrace q L hL hq hp x)^2}
  have hs : IsOpen S := isOpen_Ioi.inter (isOpen_lt continuous_const ((SAP.hill_energy_trace_continuous hL hq hp).pow 2))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hs E ⟨hE,hg⟩
  let δ := min (ε/2) (E/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδε : δ<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδE : δ<E := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨E-δ,E+δ,by linarith,by linarith,by linarith,?_⟩
  intro x hx
  have hm : x∈Metric.ball E ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact (hball hm).2

theorem qar_a8_minimal_instability_band (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (hn : ∃ t, a t≠a 0) : ∃ l r : ℝ, 0<l ∧ l<r ∧
    ∀ x∈Set.Ioo l r, 4<(SAP.hillEnergyTrace _ L hL hq hpq x)^2 := by
  obtain ⟨E,hE,hg⟩ := qar_a8_minimal_positive_gap a da dda L hL ha hp hd hdd hq hpq hn
  obtain ⟨l,r,hl,h1,h2,h⟩ := qar_a8_open_positive_gap _ L hL hq hpq E hE hg
  exact ⟨l,r,hl,h1.trans h2,h⟩

theorem qar_a8_minimal_every_covariance_growth (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (hn : ∃ t, a t≠a 0) : ∃ l r : ℝ, 0<l ∧ l<r ∧
    ∀ E∈Set.Ioo l r, ∀ C : ℝ × ℝ × ℝ, qarA8Positive C →
      let F := SAP.hillEnergyFrame _ L hL hq hpq E
      ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n : ℕ, A*R^n≤qarA8Trace (qarA8Orbit (F.y L) (F.z L) (F.p L) (F.r L) C n) := by
  obtain ⟨l,r,hl,hr,hg⟩ := qar_a8_minimal_instability_band a da dda L hL ha hp hd hdd hq hpq hn
  refine ⟨l,r,hl,hr,fun E hE C hC => ?_⟩
  let F := SAP.hillEnergyFrame _ L hL hq hpq E
  exact qar_a8_hyperbolic_trace_growth _ _ _ _ C (SAP.hill_frame_det F L) (hg E hE) hC

end MinimalScalarA8

/-! A8. From pointwise exponential growth to integrated growth. There is
no uniform choice of a Floquet eigenvector or initial covariance needed.
Countable exhaustion finds a positive-measure subset with a common bound.
The final renormalized-energy transfer explicitly takes a lower bound on
all remaining contributions; deriving that bound from QEI is separate. -/
section IntegratedGrowthA8
open Set Filter MeasureTheory
open scoped Topology ENNReal MeasureTheory
set_option maxHeartbeats 4000000

noncomputable def qarA8Rate (k : ℕ) : ℝ := 1+1/((k:ℝ)+1)
noncomputable def qarA8Amplitude (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem qar_a8_amplitude_positive (k : ℕ) : 0<qarA8Amplitude k := by
  unfold qarA8Amplitude
  positivity

theorem qar_a8_rate_gt_one (k : ℕ) : 1<qarA8Rate k := by
  have h := qar_a8_amplitude_positive k
  change 1<1+qarA8Amplitude k
  linarith

theorem qar_a8_small_amplitude (A R : ℝ) (hA : 0<A) (hR : 1<R) :
    ∃ k : ℕ, qarA8Amplitude k≤A ∧ qarA8Rate k≤R := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1/A) (1/(R-1)))
  have hk1 : 1/A<(k:ℝ)+1 := by linarith [le_max_left (1/A) (1/(R-1))]
  have hk2 : 1/(R-1)<(k:ℝ)+1 := by linarith [le_max_right (1/A) (1/(R-1))]
  have hkpos : 0<(k:ℝ)+1 := by positivity
  have h1 := (div_lt_iff₀ hA).mp hk1
  have h2 := (div_lt_iff₀ (sub_pos.mpr hR)).mp hk2
  refine ⟨k,?_,?_⟩
  · unfold qarA8Amplitude
    exact (div_le_iff₀ hkpos).mpr (by linarith)
  · unfold qarA8Rate
    have h : 1/((k:ℝ)+1)≤R-1 := (div_le_iff₀ hkpos).mpr (by linarith)
    linarith

theorem qar_a8_growth_discretization (A R : ℝ) (hA : 0<A) (hR : 1<R)
    (f : ℕ → ℝ) (h : ∀ n, A*R^n≤f n) :
    ∃ k : ℕ, ∀ n, qarA8Amplitude k*(qarA8Rate k)^n≤f n := by
  obtain ⟨k,hk,hkr⟩ := qar_a8_small_amplitude A R hA hR
  refine ⟨k,fun n => le_trans ?_ (h n)⟩
  exact mul_le_mul hk (pow_le_pow_left₀ (by linarith [qar_a8_rate_gt_one k]) hkr n)
    (pow_nonneg (by linarith [qar_a8_rate_gt_one k]) _) hA.le

def qarA8GrowthSet {X : Type*} (T : ℕ → X → ℝ) (k : ℕ) : Set X :=
  {x | ∀ n, qarA8Amplitude k*(qarA8Rate k)^n≤T n x}

theorem qar_a8_growth_set_measurable {X : Type*} [MeasurableSpace X]
    (T : ℕ → X → ℝ) (hT : ∀ n, Measurable (T n)) (k : ℕ) : MeasurableSet (qarA8GrowthSet T k) := by
  have he : qarA8GrowthSet T k=⋂ n : ℕ, {x | qarA8Amplitude k*(qarA8Rate k)^n≤T n x} := by
    ext x
    simp [qarA8GrowthSet]
  rw [he]
  exact MeasurableSet.iInter (fun n => measurableSet_le measurable_const (hT n))

theorem qar_a8_growth_set_cover {X : Type*} (T : ℕ → X → ℝ) (S : Set X)
    (h : ∀ x∈S, ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n, A*R^n≤T n x) :
    S⊆⋃ k : ℕ, qarA8GrowthSet T k := by
  intro x hx
  obtain ⟨A,R,hA,hR,hb⟩ := h x hx
  obtain ⟨k,hk⟩ := qar_a8_growth_discretization A R hA hR (fun n => T n x) hb
  exact Set.mem_iUnion.mpr ⟨k,hk⟩

theorem qar_a8_positive_growth_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : ℕ → X → ℝ) (hT : ∀ n, Measurable (T n))
    (S : Set X) (hS : MeasurableSet S) (hμ : μ S≠0)
    (h : ∀ x∈S, ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n, A*R^n≤T n x) :
    ∃ (k : ℕ) (U : Set X), MeasurableSet U ∧ U⊆S ∧ μ U≠0 ∧
      ∀ x∈U, ∀ n, qarA8Amplitude k*(qarA8Rate k)^n≤T n x := by
  classical
  let U := fun k : ℕ => S∩qarA8GrowthSet T k
  have hc : S⊆⋃ k, U k := by
    intro x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (qar_a8_growth_set_cover T S h hx)
    exact Set.mem_iUnion.mpr ⟨k,hx,hk⟩
  have hne : ∃ k, μ (U k)≠0 := by
    by_contra! hn
    exact hμ (le_antisymm ((measure_mono hc).trans_eq (measure_iUnion_null hn)) bot_le)
  obtain ⟨k,hk⟩ := hne
  exact ⟨k,U k,hS.inter (qar_a8_growth_set_measurable T hT k),fun _ hx => hx.1,hk,fun _ hx => hx.2⟩

theorem qar_a8_integrated_growth_on_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : ℕ → X → ℝ) (S U : Set X) (hS : MeasurableSet S)
    (hU : MeasurableSet U) (hsub : U⊆S) (hμ : μ U≠0) (hfin : μ U≠⊤)
    (hi : ∀ n, IntegrableOn (T n) S μ) (hn : ∀ n x, x∈S → 0≤T n x)
    (A R : ℝ) (hA : 0<A) (_hR : 1<R) (h : ∀ x∈U, ∀ n, A*R^n≤T n x) :
    ∃ B : ℝ, 0<B ∧ ∀ n, B*R^n≤∫ x in S, T n x ∂μ := by
  have hpos : 0<(μ U).toReal := ENNReal.toReal_pos hμ hfin
  refine ⟨A*(μ U).toReal,mul_pos hA hpos,fun n => ?_⟩
  have hc : IntegrableOn (fun _ : X => A*R^n) U μ :=
    integrableOn_const hfin (by exact eNorm_ne_top)
  have hci : IntegrableOn (U.indicator (fun _ : X => A*R^n)) S μ := by
    unfold IntegrableOn
    rw [integrable_indicator_iff hU]
    change Integrable (fun _ : X => A*R^n) ((μ.restrict S).restrict U)
    rw [Measure.restrict_restrict hU, Set.inter_eq_left.mpr hsub]
    exact hc
  have hb := setIntegral_mono_on hci (hi n) hS (fun x hx => by
    by_cases hxu : x∈U
    · simpa [Set.indicator_of_mem hxu] using h x hxu n
    · simpa [Set.indicator_of_notMem hxu] using hn n x hx)
  have he : (∫ x in S, U.indicator (fun _ : X => A*R^n) x ∂μ)=(A*R^n)*(μ U).toReal := by
    rw [setIntegral_indicator hU,Set.inter_eq_right.mpr hsub]
    simp [smul_eq_mul,Measure.real,mul_comm]
  rw [he] at hb
  convert hb using 1; ring

theorem qar_a8_integrated_exponential_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : ℕ → X → ℝ) (hT : ∀ n, Measurable (T n))
    (S : Set X) (hS : MeasurableSet S) (hμ : μ S≠0) (hfin : μ S≠⊤)
    (hi : ∀ n, IntegrableOn (T n) S μ) (hn : ∀ n x, x∈S → 0≤T n x)
    (h : ∀ x∈S, ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n, A*R^n≤T n x) :
    ∃ B R : ℝ, 0<B ∧ 1<R ∧ ∀ n, B*R^n≤∫ x in S, T n x ∂μ := by
  obtain ⟨k,U,hU,hsub,hne,hb⟩ := qar_a8_positive_growth_subset μ T hT S hS hμ h
  have hUfin : μ U≠⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (lt_top_iff_ne_top.mpr hfin))
  obtain ⟨B,hB,hg⟩ := qar_a8_integrated_growth_on_subset μ T S U hS hU hsub hne hUfin hi hn
    (qarA8Amplitude k) (qarA8Rate k) (qar_a8_amplitude_positive k) (qar_a8_rate_gt_one k) hb
  exact ⟨B,qarA8Rate k,hB,qar_a8_rate_gt_one k,hg⟩

theorem qar_a8_lower_bounded_remainder (F G : ℕ → ℝ) (A R K : ℝ)
    (hA : 0<A) (hR : 1<R) (hF : ∀ n, A*R^n≤F n) (hG : ∀ n, -K≤G n) :
    ∀ B : ℝ, ∃ n, B<F n+G n := by
  intro B
  obtain ⟨n,hn⟩ := qar_a8_exponential_lower_unbounded A R hA hR F hF (B+K)
  exact ⟨n,by linarith [hG n]⟩

theorem qar_a8_no_bounded_total_with_remainder (F G : ℕ → ℝ) (A R K : ℝ)
    (hA : 0<A) (hR : 1<R) (hF : ∀ n, A*R^n≤F n) (hG : ∀ n, -K≤G n) :
    ¬ ∃ B : ℝ, ∀ n, F n+G n≤B := by
  rintro ⟨B,hB⟩
  obtain ⟨n,hn⟩ := qar_a8_lower_bounded_remainder F G A R K hA hR hF hG B
  exact (not_lt_of_ge (hB n)) hn

theorem qar_a8_no_periodic_sample_balance (F G P : ℕ → ℝ) (A R K : ℝ)
    (hA : 0<A) (hR : 1<R) (hF : ∀ n, A*R^n≤F n) (hG : ∀ n, -K≤G n)
    (hP : ∀ n, P n=P 0) : ¬ ∀ n, F n+G n=P n := by
  intro h
  apply qar_a8_no_bounded_total_with_remainder F G A R K hA hR hF hG
  exact ⟨P 0,fun n => le_of_eq ((h n).trans (hP n))⟩

end IntegratedGrowthA8

/-! A8. The local arithmetic obstruction no longer needs theta functions.
A local stationary germ at a shared pole is the explicit hypothesis. This
is not an assertion that every real SAP potential has such a continuation. -/
section PoleArithmeticA8
open Set Filter
open scoped Topology
set_option maxHeartbeats 4000000

def qarA8LocalStationary (V : ℝ → ℂ) (U : Set ℝ) : Prop :=
  ∃ n : ℕ, 0<n ∧ ∃ c : ℕ → ℂ, ∀ t∈U, ajValue V (ajStationary n c) t=0

noncomputable def qarA8PoleProfile (H : ℝ → ℂ) (m : ℕ) : ℝ → ℂ := fun t => H t/(t:ℂ)^m

theorem qar_a8_local_pole_quantization (H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H)
    (h0 : H 0≠0) (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0)
    (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U) (hs : qarA8LocalStationary (qarA8PoleProfile H m) U) :
    m=2 ∧ ∃ k : ℕ, 0<k ∧ H 0=(k:ℂ)*((k:ℂ)+1) := by
  obtain ⟨n,hn,c,hc⟩ := hs
  obtain ⟨he,k,hk,_,hval⟩ := qar_a7_finite_pole_quantization _ H m hm hH h0 U hU hU0 hnear (fun _ _ => rfl) n hn c hc
  exact ⟨he,k,hk,hval⟩

theorem qar_a8_local_double_quantized (H : ℝ → ℂ) (hH : atSmooth H) (U : Set ℝ)
    (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (hs : qarA8LocalStationary (qarA8PoleProfile H 2) U) : ∃ k : ℕ, H 0=(k:ℂ)*((k:ℂ)+1) := by
  by_cases h0 : H 0=0
  · exact ⟨0,by simpa using h0⟩
  · obtain ⟨_,k,_,hk⟩ := qar_a8_local_pole_quantization H 2 (by omega) hH h0 U hU hU0 hnear hs
    exact ⟨k,hk⟩

theorem qar_a8_triangular_integral (k : ℕ) : Integral ((k:ℝ)*((k:ℝ)+1)) := by
  refine ⟨(k:ℤ)*((k:ℤ)+1),?_⟩
  push_cast
  ring

theorem qar_a8_local_coefficient_integral (H : ℝ → ℂ) (hH : atSmooth H) (U : Set ℝ)
    (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (hs : qarA8LocalStationary (qarA8PoleProfile H 2) U) : Integral (H 0).re := by
  obtain ⟨k,hk⟩ := qar_a8_local_double_quantized H hH U hU hU0 hnear hs
  have he : (H 0).re=(k:ℝ)*((k:ℝ)+1) := by
    simpa [Complex.mul_re,Complex.add_re,Complex.add_im] using congrArg Complex.re hk
  rw [he]
  exact qar_a8_triangular_integral k

theorem qar_a8_local_affine_integral (F G : ℝ → ℂ) (hF : atSmooth F) (hG : atSmooth G)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (x : ℝ) (hs : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x:ℂ)*G t) 2) U) :
    Integral ((F 0).re+x*(G 0).re) := by
  have h := qar_a8_local_coefficient_integral (fun t => F t+(x:ℂ)*G t)
    (hF.add (contDiff_const.mul hG)) U hU hU0 hnear hs
  simpa [Complex.add_re,Complex.mul_re] using h

theorem qar_a8_local_affine_grid (F G : ℝ → ℂ) (hF : atSmooth F) (hG : atSmooth G)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (hG0 : (G 0).re≠0) (x0 x : ℝ)
    (hs0 : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x0:ℂ)*G t) 2) U)
    (hs : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x:ℂ)*G t) 2) U) :
    ∃ j : ℤ, x=x0+(j:ℝ)/(G 0).re :=
  affine_integral_grid hG0 (qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x hs)
    (qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x0 hs0)

theorem qar_a8_local_affine_separation (F G : ℝ → ℂ) (hF : atSmooth F) (hG : atSmooth G)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (hG0 : (G 0).re≠0) (x y : ℝ) (hxy : x≠y)
    (hsx : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x:ℂ)*G t) 2) U)
    (hsy : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(y:ℂ)*G t) 2) U) :
    1/|(G 0).re|≤|x-y| :=
  affine_integral_separation hG0 hxy (qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x hsx)
    (qar_a8_local_affine_integral F G hF hG U hU hU0 hnear y hsy)

theorem qar_a8_local_affine_three (F G : ℝ → ℂ) (hF : atSmooth F) (hG : atSmooth G)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (x0 x1 x2 : ℝ) (hne : x1≠x0) (hr : NoIntRatio ((x2-x0)/(x1-x0)))
    (h0 : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x0:ℂ)*G t) 2) U)
    (h1 : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x1:ℂ)*G t) 2) U)
    (h2 : qarA8LocalStationary (qarA8PoleProfile (fun t => F t+(x2:ℂ)*G t) 2) U) : (G 0).re=0 := by
  have hi0 := qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x0 h0
  have hi1 := qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x1 h1
  have hi2 := qar_a8_local_affine_integral F G hF hG U hU hU0 hnear x2 h2
  have hD : Integral ((x1-x0)*(G 0).re) := affine_integral_difference hi1 hi0
  have hD2 : Integral ((x2-x0)*(G 0).re) := affine_integral_difference hi2 hi0
  have he : ((x2-x0)/(x1-x0))*((x1-x0)*(G 0).re)=(x2-x0)*(G 0).re := by
    field_simp [sub_ne_zero.mpr hne]
  have hD3 : Integral (((x2-x0)/(x1-x0))*((x1-x0)*(G 0).re)) := by rw [he]; exact hD2
  have hz := integral_irrational_product_zero hr hD hD3
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- At a shared nonzero pole of two positively scaled stationary profiles,
the ratio of the scaling constants is a ratio of triangular integers. -/
theorem qar_a8_two_scale_pole_ratio (H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hs : qarA8LocalStationary (qarA8PoleProfile (fun t => (p:ℂ)*H t) m) U)
    (ht : qarA8LocalStationary (qarA8PoleProfile (fun t => (q:ℂ)*H t) m) U) :
    m=2 ∧ ∃ j k : ℕ, 0<j ∧ 0<k ∧ q/p=((k:ℝ)*((k:ℝ)+1))/((j:ℝ)*((j:ℝ)+1)) := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  obtain ⟨he,j,hj,hjv⟩ := qar_a8_local_pole_quantization (fun t => (p:ℂ)*H t) m hm
    (contDiff_const.mul hH) (mul_ne_zero hp0 h0) U hU hU0 hnear hs
  obtain ⟨_,k,hk,hkv⟩ := qar_a8_local_pole_quantization (fun t => (q:ℂ)*H t) m hm
    (contDiff_const.mul hH) (mul_ne_zero hq0 h0) U hU hU0 hnear ht
  have hj' : p*(H 0).re=(j:ℝ)*((j:ℝ)+1) := by
    simpa [Complex.mul_re,Complex.add_re,Complex.add_im] using congrArg Complex.re hjv
  have hk' : q*(H 0).re=(k:ℝ)*((k:ℝ)+1) := by
    simpa [Complex.mul_re,Complex.add_re,Complex.add_im] using congrArg Complex.re hkv
  have hjr : (0:ℝ)<(j:ℝ) := by exact_mod_cast hj
  have hj0 : (j:ℝ)*((j:ℝ)+1)≠0 := by positivity
  refine ⟨he,j,k,hj,hk,?_⟩
  apply (div_eq_div_iff hp.ne' hj0).mpr
  rw [← hj',← hk']
  ring

theorem qar_a8_triangular_ratio_not_irrational (j k : ℕ) (hj : 0<j) :
    ¬ NoIntRatio (((k:ℝ)*((k:ℝ)+1))/((j:ℝ)*((j:ℝ)+1))) := by
  intro h
  have hj' : (0:ℤ)<(j:ℤ) := by exact_mod_cast hj
  let B : ℤ := (j:ℤ)*((j:ℤ)+1)
  let A : ℤ := (k:ℤ)*((k:ℤ)+1)
  have hb : B≠0 := by dsimp [B]; positivity
  apply h A B hb
  dsimp [A,B]
  push_cast
  have hjr : (0:ℝ)<(j:ℝ) := by exact_mod_cast hj
  have hne : (j:ℝ)*((j:ℝ)+1)≠0 := by positivity
  exact div_mul_cancel₀ _ hne

theorem qar_a8_two_scale_irrational_no_shared_pole (H : ℝ → ℂ) (m : ℕ) (hm : 0 < m) (hH : atSmooth H) (h0 : H 0≠0)
    (U : Set ℝ) (hU : IsOpen U) (hU0 : ∀ t∈U,t≠0) (hnear : ∀ᶠ t in 𝓝[≠] (0:ℝ), t∈U)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hr : NoIntRatio (q/p))
    (hs : qarA8LocalStationary (qarA8PoleProfile (fun t => (p:ℂ)*H t) m) U)
    (ht : qarA8LocalStationary (qarA8PoleProfile (fun t => (q:ℂ)*H t) m) U) : False := by
  obtain ⟨_,j,k,hj,_,he⟩ := qar_a8_two_scale_pole_ratio H m hm hH h0 U hU hU0 hnear p q hp hq hs ht
  rw [he] at hr
  exact qar_a8_triangular_ratio_not_irrational j k hj hr

end PoleArithmeticA8

/-! A8. The trace growth is converted to the actual quadratic expression
of the massless minimally coupled mode energy in conformal variables.
No renormalized stress tensor is identified with this positive band term. -/
section ModeEnergyA8
open Set Filter MeasureTheory
open scoped Topology MeasureTheory ENNReal
set_option maxHeartbeats 4000000

noncomputable def qarA8EnergyNumerator (b E : ℝ) (C : ℝ × ℝ × ℝ) : ℝ :=
  qarA8Quad C (-b) 1+E*C.1

noncomputable def qarA8ModeEnergy (a b E : ℝ) (C : ℝ × ℝ × ℝ) : ℝ :=
  qarA8EnergyNumerator b E C/(2*a^4)

noncomputable def qarA8EnergyFactor (b E : ℝ) : ℝ := 2+(1+2*b^2)/E

theorem qar_a8_energy_numerator_formula (b E : ℝ) (C : ℝ × ℝ × ℝ) :
    qarA8EnergyNumerator b E C=C.2.2-2*b*C.2.1+(b^2+E)*C.1 := by
  unfold qarA8EnergyNumerator qarA8Quad SAP.quad
  ring

theorem qar_a8_energy_numerator_nonnegative (b E : ℝ) (C : ℝ × ℝ × ℝ)
    (hC : qarA8Positive C) (hE : 0≤E) : 0≤qarA8EnergyNumerator b E C := by
  unfold qarA8EnergyNumerator
  exact add_nonneg (qar_a8_quad_nonnegative C hC _ _) (mul_nonneg hE hC.1.le)

theorem qar_a8_energy_numerator_positive (b E : ℝ) (C : ℝ × ℝ × ℝ)
    (hC : qarA8Positive C) (hE : 0<E) : 0<qarA8EnergyNumerator b E C := by
  unfold qarA8EnergyNumerator
  exact add_pos_of_nonneg_of_pos (qar_a8_quad_nonnegative C hC _ _) (mul_pos hE hC.1)

theorem qar_a8_energy_factor_positive (b E : ℝ) (hE : 0<E) : 0<qarA8EnergyFactor b E := by
  unfold qarA8EnergyFactor
  positivity

theorem qar_a8_energy_trace_control (b E : ℝ) (C : ℝ × ℝ × ℝ)
    (hC : qarA8Positive C) (hE : 0<E) :
    qarA8Trace C≤qarA8EnergyFactor b E*qarA8EnergyNumerator b E C := by
  let J := qarA8Quad C (-b) 1
  let N := qarA8EnergyNumerator b E C
  have hJ : 0≤J := qar_a8_quad_nonnegative C hC _ _
  have hN : N=J+E*C.1 := rfl
  have hU : 0≤C.1 := hC.1.le
  have hJU : J≤N := by linarith [mul_nonneg hE.le hU]
  have hUC : C.1≤N/E := (le_div_iff₀ hE).mpr (by linarith)
  have hW : C.2.2≤2*J+2*b^2*C.1 := by
    have hh := qar_a8_quad_nonnegative C hC (-2*b) 1
    unfold J
    unfold qarA8Quad SAP.quad at hh ⊢
    linarith
  have hb : 0≤1+2*b^2 := by positivity
  have hM := mul_le_mul_of_nonneg_left hUC hb
  change C.1+C.2.2≤(2+(1+2*b^2)/E)*N
  have hrel : (1+2*b^2)*(N/E)=(1+2*b^2)/E*N := by ring
  rw [hrel] at hM
  linarith

theorem qar_a8_mode_energy_nonnegative (a b E : ℝ) (C : ℝ × ℝ × ℝ)
    (hC : qarA8Positive C) (hE : 0≤E) : 0≤qarA8ModeEnergy a b E C :=
  div_nonneg (qar_a8_energy_numerator_nonnegative b E C hC hE) (by positivity)

theorem qar_a8_mode_energy_trace_control (a b E : ℝ) (C : ℝ × ℝ × ℝ)
    (ha : 0<a) (hC : qarA8Positive C) (hE : 0<E) :
    qarA8Trace C≤(2*a^4*qarA8EnergyFactor b E)*qarA8ModeEnergy a b E C := by
  have he : (2*a^4*qarA8EnergyFactor b E)*qarA8ModeEnergy a b E C=
      qarA8EnergyFactor b E*qarA8EnergyNumerator b E C := by
    unfold qarA8ModeEnergy
    field_simp [ha.ne']
  rw [he]
  exact qar_a8_energy_trace_control b E C hC hE

theorem qar_a8_hyperbolic_mode_energy_growth (A B C D a b E : ℝ) (S : ℝ × ℝ × ℝ)
    (hd : A*D-B*C=1) (hg : 4<(A+D)^2) (ha : 0<a) (hE : 0<E) (hS : qarA8Positive S) :
    ∃ K R : ℝ, 0<K ∧ 1<R ∧ ∀ n, K*R^n≤qarA8ModeEnergy a b E (qarA8Orbit A B C D S n) := by
  obtain ⟨K,R,hK,hR,h⟩ := qar_a8_hyperbolic_trace_growth A B C D S hd hg hS
  let Z := 2*a^4*qarA8EnergyFactor b E
  have hZ : 0<Z := mul_pos (by positivity) (qar_a8_energy_factor_positive b E hE)
  refine ⟨K/Z,R,div_pos hK hZ,hR,fun n => ?_⟩
  have hh := (h n).trans (qar_a8_mode_energy_trace_control a b E _ ha
    (qar_a8_orbit_positive A B C D S hd hS n) hE)
  have he : (K*R^n)/Z≤qarA8ModeEnergy a b E (qarA8Orbit A B C D S n) :=
    (div_le_iff₀ hZ).mpr (by simpa only [Z, mul_comm] using hh)
  convert he using 1; ring

theorem qar_a8_weighted_mode_growth (A B C D a b E w : ℝ) (S : ℝ × ℝ × ℝ)
    (hd : A*D-B*C=1) (hg : 4<(A+D)^2) (ha : 0<a) (hE : 0<E) (hw : 0<w)
    (hS : qarA8Positive S) : ∃ K R : ℝ, 0<K ∧ 1<R ∧
      ∀ n, K*R^n≤w*qarA8ModeEnergy a b E (qarA8Orbit A B C D S n) := by
  obtain ⟨K,R,hK,hR,h⟩ := qar_a8_hyperbolic_mode_energy_growth A B C D a b E S hd hg ha hE hS
  refine ⟨w*K,R,mul_pos hw hK,hR,fun n => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) hw.le

noncomputable def qarA8BandEnergy (q : ℝ → ℝ) (L : ℝ) (hL : 0<L) (hq : Continuous q)
    (hp : Function.Periodic q L) (a b : ℝ) (w : ℝ → ℝ) (C : ℝ → ℝ × ℝ × ℝ)
    (n : ℕ) (E : ℝ) : ℝ :=
  let F := SAP.hillEnergyFrame q L hL hq hp E
  w E*qarA8ModeEnergy a b E (qarA8Orbit (F.y L) (F.z L) (F.p L) (F.r L) (C E) n)

theorem qar_a8_band_energy_growth (q : ℝ → ℝ) (L : ℝ) (hL : 0<L) (hq : Continuous q)
    (hp : Function.Periodic q L) (a b : ℝ) (ha : 0<a) (w : ℝ → ℝ) (C : ℝ → ℝ × ℝ × ℝ)
    (l r : ℝ) (hl : 0<l) (_hlr : l<r)
    (hg : ∀ E∈Set.Ioo l r, 4<(SAP.hillEnergyTrace q L hL hq hp E)^2)
    (hw : ∀ E∈Set.Ioo l r, 0<w E) (hC : ∀ E∈Set.Ioo l r, qarA8Positive (C E))
    (μ : Measure ℝ) (hμ : μ (Set.Ioo l r)≠0) (hfin : μ (Set.Ioo l r)≠⊤)
    (hm : ∀ n, Measurable (qarA8BandEnergy q L hL hq hp a b w C n))
    (hi : ∀ n, IntegrableOn (qarA8BandEnergy q L hL hq hp a b w C n) (Set.Ioo l r) μ) :
    ∃ K R : ℝ, 0<K ∧ 1<R ∧ ∀ n, K*R^n≤∫ E in Set.Ioo l r, qarA8BandEnergy q L hL hq hp a b w C n E ∂μ := by
  apply qar_a8_integrated_exponential_growth μ _ hm _ measurableSet_Ioo hμ hfin hi
  · intro n E hE
    let F := SAP.hillEnergyFrame q L hL hq hp E
    exact mul_nonneg (hw E hE).le (qar_a8_mode_energy_nonnegative a b E _
      (qar_a8_orbit_positive _ _ _ _ (C E) (SAP.hill_frame_det F L) (hC E hE) n) (hl.trans hE.1).le)
  · intro E hE
    let F := SAP.hillEnergyFrame q L hL hq hp E
    exact qar_a8_weighted_mode_growth _ _ _ _ a b E (w E) (C E)
      (SAP.hill_frame_det F L) (hg E hE) ha (hl.trans hE.1) (hw E hE) (hC E hE)

theorem qar_a8_minimal_band_energy_growth (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (hn : ∃ t, a t≠a 0) (w : ℝ → ℝ) (C : ℝ → ℝ × ℝ × ℝ)
    (hw : ∀ E, 0<E → 0<w E) (hC : ∀ E, 0<E → qarA8Positive (C E))
    (hm : ∀ n, Measurable (qarA8BandEnergy _ L hL hq hpq (a 0) (da 0/a 0) w C n))
    (hi : ∀ n l r, 0<l → l<r → IntegrableOn
      (qarA8BandEnergy _ L hL hq hpq (a 0) (da 0/a 0) w C n) (Set.Ioo l r) volume) :
    ∃ l r K R : ℝ, 0<l ∧ l<r ∧ 0<K ∧ 1<R ∧ ∀ n,
      K*R^n≤∫ E in Set.Ioo l r, qarA8BandEnergy _ L hL hq hpq (a 0) (da 0/a 0) w C n E := by
  obtain ⟨l,r,hl,hlr,hg⟩ := qar_a8_minimal_instability_band a da dda L hL ha hp hd hdd hq hpq hn
  have hμ : (volume : Measure ℝ) (Set.Ioo l r)≠0 :=
    SAP.spectral_volume_open_nonzero _ isOpen_Ioo ⟨(l+r)/2,by constructor <;> linarith⟩
  have hfin : (volume : Measure ℝ) (Set.Ioo l r)≠⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono (Set.Ioo_subset_Icc_self : Set.Ioo l r⊆Set.Icc l r)) (isCompact_Icc.measure_lt_top (μ:=volume)))
  obtain ⟨K,R,hK,hR,h⟩ := qar_a8_band_energy_growth _ L hL hq hpq (a 0) (da 0/a 0) (ha 0) w C l r hl hlr hg
    (fun E hE => hw E (hl.trans hE.1)) (fun E hE => hC E (hl.trans hE.1)) volume hμ hfin hm
    (fun n => hi n l r hl hlr)
  exact ⟨l,r,K,R,hl,hlr,hK,hR,h⟩

end ModeEnergyA8

/-! A8. Almost everywhere cyclic boundedness also suffices. A nonempty
open hyperbolic energy interval cannot be ignored by a.e. boundedness. -/
section AECyclicA8
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
set_option maxHeartbeats 4000000

def qarA8AECyclicStable (q : ℝ → ℝ) : Prop :=
  ∃ (L : ℝ) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L),
    ∀ᵐ E ∂(volume : Measure ℝ), 0<E → let F := SAP.hillEnergyFrame q L hL hq hp E
      qarA8Bounded (F.y L) (F.z L) (F.p L) (F.r L)

theorem qar_a8_ae_trace_nonhyperbolic (D : ℝ → ℝ) (hD : Continuous D)
    (h : ∀ᵐ E ∂(volume : Measure ℝ), 0<E → (D E)^2≤4) : ∀ E, 0<E → (D E)^2≤4 := by
  intro E hE
  by_contra! hg
  let U : Set ℝ := Set.Ioi 0∩{x | 4<(D x)^2}
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_lt continuous_const (hD.pow 2))
  have hne : U.Nonempty := ⟨E,hE,hg⟩
  have hsub : U⊆{x | ¬(0<x → (D x)^2≤4)} := by
    intro x hx hh
    exact (not_lt_of_ge (hh hx.1)) hx.2
  have hz := MeasureTheory.ae_iff.mp h
  have hzero : (volume : Measure ℝ) U=0 := le_antisymm ((measure_mono hsub).trans_eq hz) bot_le
  exact (SAP.spectral_volume_open_nonzero U hU hne) hzero

theorem qar_a8_ae_cyclic_stable_iff (q : ℝ → ℝ) : qarA8AECyclicStable q↔qarA6AnyPeriod q := by
  constructor
  · rintro ⟨L,hL,hq,hp,h⟩
    refine ⟨L,hL,hq,hp,(SAP.hill_sap_canonical_iff hL hq hp).mpr ?_⟩
    apply qar_a8_positive_trace_halfline q L hL hq hp
    apply qar_a8_ae_trace_nonhyperbolic _ (SAP.hill_energy_trace_continuous hL hq hp)
    filter_upwards [h] with E hE
    intro hpos
    let F := SAP.hillEnergyFrame q L hL hq hp E
    exact qar_a8_bounded_trace_band _ _ _ _ (SAP.hill_frame_det F L) (hE hpos)
  · intro h
    obtain ⟨L,hL,hq,hp,hb⟩ := (qar_a8_cyclic_stable_iff q).mpr h
    exact ⟨L,hL,hq,hp,Filter.Eventually.of_forall hb⟩

theorem qar_a8_ae_cyclic_covariance_equiv (q : ℝ → ℝ) : qarA8AECyclicStable q↔qarA6AECovariance q :=
  (qar_a8_ae_cyclic_stable_iff q).trans (qar_a6_ae_covariance_iff q).symm

theorem qar_a8_ae_cyclic_affine_rigidity (f g : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA8AECyclicStable (fun t => f t+x*g t)) : ∀ t, g t=g 0 :=
  qar_a6_any_uncountable_rigidity f g S hS (fun x hx => (qar_a8_ae_cyclic_stable_iff _).mp (h x hx))

theorem qar_a8_ae_cyclic_polynomial_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (S : Set ℝ)
    (hS : ¬ S.Countable) (h : ∀ x∈S, qarA8AECyclicStable (qarA6RealProfile a d x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_real_poly_actual_rigidity a d S hS (fun x hx => (qar_a8_ae_cyclic_stable_iff _).mp (h x hx))

theorem qar_a8_ae_cyclic_minimal_rigidity (a da dda : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA8Minimal a dda)) (hpq : Function.Periodic (qarA8Minimal a dda) L)
    (h : ∀ᵐ E ∂(volume : Measure ℝ), 0<E → let F := SAP.hillEnergyFrame _ L hL hq hpq E
      qarA8Bounded (F.y L) (F.z L) (F.p L) (F.r L)) : ∀ t, a t=a 0 := by
  apply qar_a8_minimal_gapless_rigidity a da dda L hL ha hp hd hdd hq hpq
  apply qar_a8_positive_trace_halfline _ L hL hq hpq
  apply qar_a8_ae_trace_nonhyperbolic _ (SAP.hill_energy_trace_continuous hL hq hpq)
  filter_upwards [h] with E hE
  intro hpos
  let F := SAP.hillEnergyFrame _ L hL hq hpq E
  exact qar_a8_bounded_trace_band _ _ _ _ (SAP.hill_frame_det F L) (hE hpos)

end AECyclicA8


/-! A9. Rational coupling: clearing a parameter-only denominator inside
all differential monomials preserves the leading rank when numerator degree
strictly exceeds denominator degree. No complex-time continuation is used. -/
section RationalCouplingA9
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA9HomValue (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ)
    (p : ajPoly) (n : ℕ) (t : ℝ) : Polynomial ℂ :=
  (p.map (fun a => Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length))).sum

theorem qar_a9_hom_degree (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (d : ℕ)
    (hd : ∀ j t, (J j t).natDegree≤d) (hQ : Q.natDegree≤d)
    (p : ajPoly) (n : ℕ) (t : ℝ) (h : ∀ a∈p, a.2.length≤n) :
    (qarA9HomValue J Q p n t).natDegree≤d*n := by
  induction p with
  | nil => simp [qarA9HomValue]
  | cons a p ih =>
    change (Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length)+qarA9HomValue J Q p n t).natDegree≤d*n
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · have h1 := (Polynomial.natDegree_C_mul_le a.1 (qarA6JetMon J t a.2)).trans
          (qar_a6_jet_mon_degree J d hd t a.2)
      have h2 : (Q^(n-a.2.length)).natDegree≤d*(n-a.2.length) := by
        rw [Polynomial.natDegree_pow]
        simpa [Nat.mul_comm] using (Nat.mul_le_mul_left (n-a.2.length) hQ)
      have h3 := Polynomial.natDegree_mul_le_of_le h1 h2
      have hl := h a List.mem_cons_self
      rw [← Nat.mul_add, Nat.add_sub_of_le hl] at h3
      exact h3
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem qar_a9_hom_top (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ)
    (hQ : Q.natDegree<d) (hd : ∀ j t, (J j t).natDegree≤d)
    (ht : ∀ j t, (J j t).coeff d=agActual g j t)
    (p : ajPoly) (n : ℕ) (t : ℝ) (M : ℂ) (h : ∀ a∈p, a.2.length≤n)
    (hm : ∀ a∈p, a.2.length=n → agActualMon g a.2 t=M) :
    (qarA9HomValue J Q p n t).coeff (d*n)=qarA4TopSum p n*M := by
  induction p with
  | nil => simp [qarA9HomValue,qarA4TopSum]
  | cons a p ih =>
    have hp := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb he => hm b (List.mem_cons_of_mem _ hb) he)
    change (Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length)+qarA9HomValue J Q p n t).coeff (d*n)=
      ((if a.2.length=n then a.1 else 0)+qarA4TopSum p n)*M
    rw [Polynomial.coeff_add,hp]
    by_cases he : a.2.length=n
    · rw [he,Nat.sub_self,pow_zero,mul_one,Polynomial.coeff_C_mul]
      have hh := qar_a6_jet_mon_top J g d hd ht t a.2
      rw [he] at hh
      rw [hh,hm a List.mem_cons_self he]
      simp ; ring
    · have hl : a.2.length<n := lt_of_le_of_ne (h a List.mem_cons_self) he
      have h1 := (Polynomial.natDegree_C_mul_le a.1 (qarA6JetMon J t a.2)).trans
          (qar_a6_jet_mon_degree J d hd t a.2)
      have h2 : (Q^(n-a.2.length)).natDegree<d*(n-a.2.length) := by
        rw [Polynomial.natDegree_pow]
        have hk : 0 < n-a.2.length := Nat.sub_pos_of_lt hl
        simpa [Nat.mul_comm] using (Nat.mul_lt_mul_of_pos_left hQ hk)
      have hb' : (Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length)).natDegree<d*n := by
        have hh : (Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length)).natDegree ≤
            (Polynomial.C a.1 * qarA6JetMon J t a.2).natDegree + (Q^(n-a.2.length)).natDegree :=
          Polynomial.natDegree_mul_le
        have hsum : d*a.2.length+d*(n-a.2.length)=d*n := by rw [← Nat.mul_add,Nat.add_sub_of_le hl.le]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb']
      simp [he]

theorem qar_a9_scaled_mon_eval (J : ℕ → ℝ → Polynomial ℂ) (V : ℝ → ℂ) (x s : ℂ)
    (he : ∀ j t, (J j t).eval x=s*agActual V j t) (t : ℝ) (js : List ℕ) :
    (qarA6JetMon J t js).eval x=s^js.length*agActualMon V js t := by
  induction js with
  | nil => simp [qarA6JetMon,agActualMon]
  | cons j js ih =>
    simp only [qarA6JetMon,Polynomial.eval_mul,he,ih,agActualMon,List.length_cons,pow_succ]
    ring

theorem qar_a9_hom_eval (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (V : ℝ → ℂ) (x : ℂ)
    (he : ∀ j t, (J j t).eval x=Q.eval x*agActual V j t)
    (p : ajPoly) (n : ℕ) (t : ℝ) (h : ∀ a∈p, a.2.length≤n) :
    (qarA9HomValue J Q p n t).eval x=(Q.eval x)^n*ajValue V p t := by
  induction p with
  | nil => simp [qarA9HomValue,ajValue]
  | cons a p ih =>
    change (Polynomial.C a.1 * qarA6JetMon J t a.2 * Q^(n-a.2.length)+qarA9HomValue J Q p n t).eval x=_
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,
      qar_a9_scaled_mon_eval J V x _ he,Polynomial.eval_pow,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),aj_value_cons]
    have hh : (Q.eval x)^a.2.length*(Q.eval x)^(n-a.2.length)=(Q.eval x)^n := by
      rw [← pow_add,Nat.add_sub_of_le (h a List.mem_cons_self)]
    linear_combination (a.1*agActualMon V a.2 t)*hh

noncomputable def qarA9HomFlow (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (j n : ℕ) (t : ℝ) :=
  qarA9HomValue J Q (aoIter j (ajGD n)) n t

theorem qar_a9_hom_flow_degree (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (d : ℕ)
    (hd : ∀ j t, (J j t).natDegree≤d) (hQ : Q.natDegree≤d) (j n : ℕ) (t : ℝ) :
    (qarA9HomFlow J Q j n t).natDegree≤d*n :=
  qar_a9_hom_degree J Q d hd hQ _ n t (qar_a4_iter_length_bound j n)

theorem qar_a9_hom_flow_top (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ)
    (hQ : Q.natDegree<d) (hd : ∀ j t, (J j t).natDegree≤d)
    (ht : ∀ j t, (J j t).coeff d=agActual g j t) (n : ℕ) (t : ℝ) :
    (qarA9HomFlow J Q 1 n t).coeff (d*n)=(n:ℂ)*qarA4PureCoefficient n*(g t)^(n-1)*agActual g 1 t := by
  change (qarA9HomValue J Q (ajDiff (ajGD n)) n t).coeff (d*n)=_
  have hh := qar_a9_hom_top J Q g d hQ hd ht (ajDiff (ajGD n)) n t ((g t)^(n-1)*agActual g 1 t)
    (qar_a4_iter_length_bound 1 n) (by
      intro a ha he
      have hs := (qar_a4_iter_grade 1 n a ha).2
      have hz : a.2.sum=1 := by omega
      rw [qar_a4_one_sum_mon g t a.2 hz,he])
  rw [hh,qar_a4_top_sum_diff]
  unfold qarA4PureCoefficient
  ring

theorem qar_a9_hom_flow_eval (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (V : ℝ → ℂ) (x : ℂ)
    (he : ∀ j t, (J j t).eval x=Q.eval x*agActual V j t) (j n : ℕ) (t : ℝ) :
    (qarA9HomFlow J Q j n t).eval x=(Q.eval x)^n*aoF V j n t :=
  qar_a9_hom_eval J Q V x he _ n t (qar_a4_iter_length_bound j n)

noncomputable def qarA9HomColumn (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (d n i : ℕ) (t : ℝ) :=
  Polynomial.X^(d*n-d*(i+1))*qarA9HomFlow J Q 1 (i+1) t

theorem qar_a9_hom_column_degree (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (d : ℕ)
    (hd : ∀ j t, (J j t).natDegree≤d) (hQ : Q.natDegree≤d) (n i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA9HomColumn J Q d n i t).natDegree≤d*n := by
  unfold qarA9HomColumn
  have hh : d*(i+1)≤d*n := Nat.mul_le_mul_left d (by omega)
  have h := Polynomial.natDegree_mul_le_of_le
    (show (Polynomial.X^(d*n-d*(i+1)) : Polynomial ℂ).natDegree≤d*n-d*(i+1) by simp)
    (qar_a9_hom_flow_degree J Q d hd hQ 1 (i+1) t)
  exact h.trans (by omega)

theorem qar_a9_hom_column_top (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (g : ℝ → ℂ) (d : ℕ)
    (hQ : Q.natDegree<d) (hd : ∀ j t, (J j t).natDegree≤d)
    (ht : ∀ j t, (J j t).coeff d=agActual g j t) (n i : ℕ) (hi : i<n) (t : ℝ) :
    (qarA9HomColumn J Q d n i t).coeff (d*n)=qarA5Leading g i t := by
  have hh : d*(i+1)≤d*n := Nat.mul_le_mul_left d (by omega)
  have h := Polynomial.coeff_mul_add_eq_of_natDegree_le
    (show (Polynomial.X^(d*n-d*(i+1)) : Polynomial ℂ).natDegree≤d*n-d*(i+1) by simp)
    (qar_a9_hom_flow_degree J Q d hd hQ.le 1 (i+1) t)
  rw [show d*n-d*(i+1)+d*(i+1)=d*n by omega] at h
  unfold qarA9HomColumn
  rw [h,qar_a9_hom_flow_top J Q g d hQ hd ht]
  simp [qarA5Leading]

theorem qar_a9_hom_column_eval (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ) (V : ℝ → ℂ)
    (x : ℂ) (he : ∀ j t, (J j t).eval x=Q.eval x*agActual V j t) (d n i : ℕ) (t : ℝ) :
    (qarA9HomColumn J Q d n i t).eval x=(x^(d*n-d*(i+1))*(Q.eval x)^(i+1))*aoF V 1 (i+1) t := by
  simp [qarA9HomColumn,qar_a9_hom_flow_eval J Q V x he,mul_assoc]

theorem qar_a9_rational_rank_certificate (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ)
    (g : ℝ → ℂ) (d : ℕ) (hQ : Q.natDegree<d) (hd : ∀ j t, (J j t).natDegree≤d)
    (ht : ∀ j t, (J j t).coeff d=agActual g j t) (hg : atSmooth g) (hi : (Set.range g).Infinite) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ R.natDegree≤qarA6RankBound n (d*n) ∧ ∀ x, R.eval x≠0 →
      qarA5Independent (fun i t => (qarA9HomColumn J Q d n i t).eval x) n := by
  apply qar_a6_rank_certificate_degree _ n (d*n) (fun i h t => qar_a9_hom_column_degree J Q d hd hQ.le n i h t)
  intro c hc i hi'
  apply qar_a5_leading_independent g hg hi n c _ i hi'
  intro t
  rw [← hc t]
  apply Finset.sum_congr rfl
  intro j hj
  change c j*qarA5Leading g j t=c j*(qarA9HomColumn J Q d n j t).coeff (d*n)
  rw [qar_a9_hom_column_top J Q g d hQ hd ht n j (Finset.mem_range.mp hj) t]

theorem qar_a9_rational_flow_independent (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ)
    (V : ℝ → ℂ) (d n : ℕ) (x : ℂ) (hx : x≠0) (hq : Q.eval x≠0)
    (he : ∀ j t, (J j t).eval x=Q.eval x*agActual V j t)
    (h : qarA5Independent (fun i t => (qarA9HomColumn J Q d n i t).eval x) n) :
    qarA5Independent (fun i t => aoF V 1 (i+1) t) n := by
  intro c hc i hi
  let b : ℕ → ℂ := fun j => c j/(x^(d*n-d*(j+1))*(Q.eval x)^(j+1))
  have hh (t : ℝ) : ∑ j ∈ Finset.range n, b j*(qarA9HomColumn J Q d n j t).eval x=0 := by
    rw [← hc t]
    apply Finset.sum_congr rfl
    intro j _
    rw [qar_a9_hom_column_eval J Q V x he]
    unfold b
    rw [← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hq))]
  exact (div_eq_zero_iff.mp (h b hh i hi)).resolve_right (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hq))

def qarA9Stationary (V : ℝ → ℂ) (n : ℕ) : Prop :=
  0<n ∧ ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary n c) t=0

theorem qar_a9_rational_stationary_certificate (J : ℕ → ℝ → Polynomial ℂ) (Q : Polynomial ℂ)
    (V : ℂ → ℝ → ℂ) (g : ℝ → ℂ) (d : ℕ) (hQ : Q.natDegree<d) (hd : ∀ j t, (J j t).natDegree≤d)
    (ht : ∀ j t, (J j t).coeff d=agActual g j t) (hg : atSmooth g) (hi : (Set.range g).Infinite)
    (he : ∀ x j t, Q.eval x≠0 → (J j t).eval x=Q.eval x*agActual (V x) j t) (n : ℕ) :
    ∃ R : Polynomial ℂ, R≠0 ∧ ∀ x, Q.eval x≠0 → qarA9Stationary (V x) n → R.eval x=0 := by
  obtain ⟨P,hP,_,hcert⟩ := qar_a9_rational_rank_certificate J Q g d hQ hd ht hg hi n
  refine ⟨Polynomial.X*P,mul_ne_zero Polynomial.X_ne_zero hP,?_⟩
  intro x hx hstat
  by_contra hne
  have hp : x*P.eval x≠0 := by simpa using hne
  have hx0 : x≠0 := fun hz => hp (by rw [hz,zero_mul])
  have hp0 : P.eval x≠0 := fun hz => hp (by rw [hz,mul_zero])
  obtain ⟨hn,c,hc⟩ := hstat
  exact qar_a5_stationary_relation _ n hn c hc
    (qar_a9_rational_flow_independent J Q (V x) d n x hx0 hx (fun j t => he x j t hx) (hcert x hp0))

noncomputable def qarA9RationalProfile (a : ℕ → ℝ → ℂ) (d : ℕ) (Q : Polynomial ℂ) (x : ℂ) : ℝ → ℂ :=
  fun t => (Q.eval x)⁻¹*qarA6PolyProfile a d x t

theorem qar_a9_rational_jet (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i)) (d : ℕ) (Q : Polynomial ℂ)
    (x : ℂ) (hx : Q.eval x≠0) (j : ℕ) (t : ℝ) :
    (qarA6PolyJet a d j t).eval x=Q.eval x*agActual (qarA9RationalProfile a d Q x) j t := by
  rw [qar_a6_poly_jet_eval a h d j t x]
  have hh := congrFun (qar_a4_affine_jets (fun _ : ℝ => (0:ℂ)) (qarA6PolyProfile a d x)
    contDiff_const (qar_a6_poly_smooth a h d x) (Q.eval x)⁻¹ j) t
  have hz : ∀ k : ℕ, agActual (fun _ : ℝ => (0:ℂ)) k=fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change deriv (agActual (fun _ : ℝ => (0:ℂ)) k)=fun _ => 0
      rw [ih]
      funext r
      simp
  have he : (fun r => (0:ℂ)+(Q.eval x)⁻¹*qarA6PolyProfile a d x r)=qarA9RationalProfile a d Q x := by
    funext r; simp [qarA9RationalProfile]
  rw [he,hz j,zero_add] at hh
  rw [hh,← mul_assoc,mul_inv_cancel₀ hx,one_mul]

theorem qar_a9_rational_stationary_finite (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i)) (d : ℕ)
    (Q : Polynomial ℂ) (hQ : Q.natDegree<d) (hi : (Set.range (a d)).Infinite) (n : ℕ) :
    {x : ℂ | Q.eval x≠0 ∧ qarA9Stationary (qarA9RationalProfile a d Q x) n}.Finite := by
  obtain ⟨R,hR,hcert⟩ := qar_a9_rational_stationary_certificate (qarA6PolyJet a d) Q
    (qarA9RationalProfile a d Q) (a d) d hQ (qar_a6_poly_jet_degree a d) (qar_a6_poly_jet_top a d)
    (h d) hi (fun x j t hx => qar_a9_rational_jet a h d Q x hx j t) n
  exact (qar_a5_polynomial_root_finite R hR).subset (fun x hx => hcert x hx.1 hx.2)

theorem qar_a9_rational_stationary_countable (a : ℕ → ℝ → ℂ) (h : ∀ i, atSmooth (a i)) (d : ℕ)
    (Q : Polynomial ℂ) (hQ : Q.natDegree<d) (hi : (Set.range (a d)).Infinite) :
    {x : ℂ | Q.eval x≠0 ∧ ∃ n, qarA9Stationary (qarA9RationalProfile a d Q x) n}.Countable := by
  have he : {x : ℂ | Q.eval x≠0 ∧ ∃ n, qarA9Stationary (qarA9RationalProfile a d Q x) n}=
      ⋃ n : ℕ, {x : ℂ | Q.eval x≠0 ∧ qarA9Stationary (qarA9RationalProfile a d Q x) n} := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_iUnion]; aesop
  rw [he]
  exact Set.countable_iUnion (fun n => (qar_a9_rational_stationary_finite a h d Q hQ hi n).countable)

end RationalCouplingA9

/-! The real SAP application uses actual admissible samples to reconstruct
smooth numerator coefficients; denominator roots are excluded. -/
section RationalSAPA9
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA9RealRational (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℝ) : ℝ → ℝ :=
  fun t => (Q.eval x)⁻¹ * qarA6RealProfile a d x t

theorem qar_a9_real_rational_clear (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℝ) (hx : Q.eval x≠0) :
    (fun t => Q.eval x * qarA9RealRational a d Q x t)=qarA6RealProfile a d x := by
  funext t
  simp only [qarA9RealRational,← mul_assoc,mul_inv_cancel₀ hx,one_mul]

theorem qar_a9_real_rational_samples (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (S : Set ℝ)
    (hS : S.Infinite) (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)) :
    ∀ k≤d, SAP.HillSmooth (a k) := by
  obtain ⟨v,hv,hmem⟩ := qar_a6_sample_nodes S hS d
  intro k hk
  apply qar_a6_real_poly_sample_smooth a d v hv _ k hk
  intro i
  have hi := h (v i) (hmem i)
  have hs := qar_a6_any_smooth _ hi.2
  have hh := (contDiff_const : SAP.HillSmooth (fun _ : ℝ => Q.eval (v i))).mul hs
  change SAP.HillSmooth (fun t => Q.eval (v i)*qarA9RealRational a d Q (v i) t) at hh
  rw [qar_a9_real_rational_clear a d Q (v i) hi.1] at hh
  exact hh

theorem qar_a9_real_rational_negcast (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℝ) :
    qarA9RationalProfile (fun i t => -(a i t:ℂ)) d (Q.map Complex.ofRealHom) (x:ℂ)=
      fun t => -(qarA9RealRational a d Q x t:ℂ) := by
  funext t
  unfold qarA9RationalProfile qarA9RealRational
  rw [SAP.hill_s294_polynomial_complex_eval,qar_a6_real_profile_negcast]
  push_cast
  ring

theorem qar_a9_real_rational_countable_smooth (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : (Q.map Complex.ofRealHom).natDegree<d) (h : ∀ i≤d, SAP.HillSmooth (a i))
    (hn : ∃ s t, a d s≠a d t) :
    {x : ℝ | Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)}.Countable := by
  let b : ℕ → ℝ → ℂ := fun i => if i≤d then (fun t => -(a i t:ℂ)) else fun _ => 0
  have hb : ∀ i, atSmooth (b i) := by
    intro i
    by_cases hi : i≤d
    · simpa [b,hi] using (Complex.ofRealCLM.contDiff.comp (h i hi)).neg
    · simp only [b,ite_eq_right hi]
      exact contDiff_const
  have hbd : b d=(fun t => -(a d t:ℂ)) := by simp [b]
  have hi : (Set.range (b d)).Infinite := by
    rw [hbd]
    exact qar_a5_negcast_range_infinite _ (qar_a5_real_range_infinite _ (h d (by omega)).continuous hn)
  have hc := qar_a9_rational_stationary_countable b hb d (Q.map Complex.ofRealHom) hQ hi
  apply (hc.image Complex.re).mono
  intro x hx
  obtain ⟨n,hn',c,hs⟩ := qar_a6_any_stationary _ hx.2
  refine ⟨(x:ℂ),⟨?_,n,hn',c,?_⟩,by simp⟩
  · rw [SAP.hill_s294_polynomial_complex_eval]
    exact_mod_cast hx.1
  · have he : qarA6PolyProfile b d (x:ℂ)=qarA6PolyProfile (fun i t => -(a i t:ℂ)) d (x:ℂ) :=
      qar_a6_poly_profile_truncate b d _ _ (fun i hi => by simp [b,hi])
    have hf : qarA9RationalProfile b d (Q.map Complex.ofRealHom) (x:ℂ)=
        qarA9RationalProfile (fun i t => -(a i t:ℂ)) d (Q.map Complex.ofRealHom) (x:ℂ) := by
      unfold qarA9RationalProfile
      rw [he]
    rw [hf,qar_a9_real_rational_negcast]
    exact hs

theorem qar_a9_real_rational_top_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : (Q.map Complex.ofRealHom).natDegree<d) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)) : ∀ t, a d t=a d 0 := by
  have hi : S.Infinite := fun hf => hS hf.countable
  have hs := qar_a9_real_rational_samples a d Q S hi h
  intro t
  by_contra hn
  exact hS ((qar_a9_real_rational_countable_smooth a d Q hQ hs ⟨t,0,hn⟩).mono (fun x hx => h x hx))

theorem qar_a9_real_rational_countable (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : (Q.map Complex.ofRealHom).natDegree<d) (hn : ∃ t, a d t≠a d 0) :
    {x : ℝ | Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)}.Countable := by
  by_contra h
  obtain ⟨t,ht⟩ := hn
  exact ht (qar_a9_real_rational_top_rigidity a d Q hQ _ h (fun _ hx => hx) t)

theorem qar_a9_real_rational_interval (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : (Q.map Complex.ofRealHom).natDegree<d) (l r : ℝ) (hlr : l<r)
    (h : ∀ x∈Set.Ioo l r, Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)) : ∀ t, a d t=a d 0 :=
  qar_a9_real_rational_top_rigidity a d Q hQ _ (qar_a5_interval_uncountable l r hlr) h

theorem qar_a9_real_rational_cyclic (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : (Q.map Complex.ofRealHom).natDegree<d) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA8AECyclicStable (qarA9RealRational a d Q x)) : ∀ t, a d t=a d 0 :=
  qar_a9_real_rational_top_rigidity a d Q hQ S hS
    (fun x hx => ⟨(h x hx).1,(qar_a8_ae_cyclic_stable_iff _).mp (h x hx).2⟩)

end RationalSAPA9

/-! A9. Sharp pointwise energy floor from the covariance uncertainty
inequality. This is not a Hadamard subtraction prescription: the reference
surplus must separately be shown integrable for a continuum relative bound. -/
section QuantumEnergyA9
open Set Filter MeasureTheory
open scoped Topology MeasureTheory ENNReal
set_option maxHeartbeats 4000000

noncomputable def qarA9Ground (a E : ℝ) : ℝ := Real.sqrt E/(2*a^4)

noncomputable def qarA9ShearedVariance (b : ℝ) (C : ℝ × ℝ × ℝ) := qarA8Quad C (-b) 1

theorem qar_a9_shear_det (b : ℝ) (C : ℝ × ℝ × ℝ) :
    C.1*qarA9ShearedVariance b C-(C.2.1-b*C.1)^2=qarA8Det C := by
  unfold qarA9ShearedVariance qarA8Quad SAP.quad qarA8Det
  ring

theorem qar_a9_energy_square_identity (b E : ℝ) (C : ℝ × ℝ × ℝ) :
    (qarA8EnergyNumerator b E C)^2-4*E*qarA8Det C=
      (qarA9ShearedVariance b C-E*C.1)^2+4*E*(C.2.1-b*C.1)^2 := by
  unfold qarA8EnergyNumerator qarA9ShearedVariance qarA8Quad SAP.quad qarA8Det
  ring

theorem qar_a9_energy_square_lower (b E : ℝ) (C : ℝ × ℝ × ℝ) (hE : 0≤E) :
    4*E*qarA8Det C≤(qarA8EnergyNumerator b E C)^2 := by
  have h := qar_a9_energy_square_identity b E C
  have hh : 0≤4*E*(C.2.1-b*C.1)^2 := by positivity
  linarith [sq_nonneg (qarA9ShearedVariance b C-E*C.1)]

theorem qar_a9_uncertainty_energy_floor (b E : ℝ) (C : ℝ × ℝ × ℝ)
    (hE : 0≤E) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    Real.sqrt E≤qarA8EnergyNumerator b E C := by
  have h1 := qar_a9_energy_square_lower b E C hE
  have h2 := mul_le_mul_of_nonneg_left hu (show 0≤4*E by positivity)
  have h3 : E≤(qarA8EnergyNumerator b E C)^2 := by linarith
  have hn := qar_a8_energy_numerator_nonnegative b E C hC hE
  have hs := Real.sqrt_nonneg E
  have hs2 := Real.sq_sqrt hE
  by_contra! hh
  have hp := mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hn hh) hn)
  nlinarith

theorem qar_a9_mode_ground_lower (a b E : ℝ) (C : ℝ × ℝ × ℝ)
    (ha : 0<a) (hE : 0≤E) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    qarA9Ground a E≤qarA8ModeEnergy a b E C := by
  unfold qarA9Ground qarA8ModeEnergy
  exact div_le_div_of_nonneg_right (qar_a9_uncertainty_energy_floor b E C hE hC hu) (by positivity)

theorem qar_a9_weighted_ground_lower (a b E w : ℝ) (C : ℝ × ℝ × ℝ)
    (ha : 0<a) (hE : 0≤E) (hw : 0≤w) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    w*qarA9Ground a E≤w*qarA8ModeEnergy a b E C :=
  mul_le_mul_of_nonneg_left (qar_a9_mode_ground_lower a b E C ha hE hC hu) hw

noncomputable def qarA9GroundCovariance (b E : ℝ) : ℝ × ℝ × ℝ :=
  let u := 1/(2*Real.sqrt E)
  (u,b*u,b^2*u+Real.sqrt E/2)

theorem qar_a9_ground_det (b E : ℝ) (hE : 0<E) : qarA8Det (qarA9GroundCovariance b E)=1/4 := by
  have hs := (Real.sqrt_pos.2 hE).ne'
  unfold qarA8Det qarA9GroundCovariance
  dsimp only
  field_simp [hs] ; ring

theorem qar_a9_ground_positive (b E : ℝ) (hE : 0<E) : qarA8Positive (qarA9GroundCovariance b E) := by
  constructor
  · change 0<1/(2*Real.sqrt E)
    positivity
  · change 0<qarA8Det (qarA9GroundCovariance b E)
    rw [qar_a9_ground_det b E hE]
    norm_num

theorem qar_a9_ground_numerator (b E : ℝ) (hE : 0<E) :
    qarA8EnergyNumerator b E (qarA9GroundCovariance b E)=Real.sqrt E := by
  have hs := (Real.sqrt_pos.2 hE).ne'
  have he := Real.sq_sqrt hE.le
  rw [qar_a8_energy_numerator_formula]
  unfold qarA9GroundCovariance
  dsimp only
  field_simp [hs] ; nlinarith

theorem qar_a9_ground_attained (a b E : ℝ) (hE : 0<E) :
    qarA8ModeEnergy a b E (qarA9GroundCovariance b E)=qarA9Ground a E := by
  unfold qarA8ModeEnergy qarA9Ground
  rw [qar_a9_ground_numerator b E hE]

theorem qar_a9_ground_independent_shear (a b c E : ℝ) (hE : 0<E) :
    qarA8ModeEnergy a b E (qarA9GroundCovariance b E)=
      qarA8ModeEnergy a c E (qarA9GroundCovariance c E) := by
  rw [qar_a9_ground_attained a b E hE,qar_a9_ground_attained a c E hE]

theorem qar_a9_orbit_ground_lower (A B C D a b E : ℝ) (S : ℝ × ℝ × ℝ)
    (hd : A*D-B*C=1) (ha : 0<a) (hE : 0≤E) (hS : qarA8Positive S) (hu : 1/4≤qarA8Det S) (n : ℕ) :
    qarA9Ground a E≤qarA8ModeEnergy a b E (qarA8Orbit A B C D S n) :=
  qar_a9_mode_ground_lower a b E _ ha hE (qar_a8_orbit_positive A B C D S hd hS n)
    (qar_a8_orbit_uncertainty A B C D S hd hu n)

theorem qar_a9_relative_mode_floor (a b E w ref : ℝ) (C : ℝ × ℝ × ℝ)
    (ha : 0<a) (hE : 0≤E) (hw : 0≤w) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    -(w*(ref-qarA9Ground a E))≤w*(qarA8ModeEnergy a b E C-ref) := by
  have h := qar_a9_weighted_ground_lower a b E w C ha hE hw hC hu
  linarith

theorem qar_a9_relative_orbit_floor (A B C D a b E w ref : ℝ) (S : ℝ × ℝ × ℝ)
    (hd : A*D-B*C=1) (ha : 0<a) (hE : 0≤E) (hw : 0≤w)
    (hS : qarA8Positive S) (hu : 1/4≤qarA8Det S) (n : ℕ) :
    -(w*(ref-qarA9Ground a E))≤w*(qarA8ModeEnergy a b E (qarA8Orbit A B C D S n)-ref) :=
  qar_a9_relative_mode_floor a b E w ref _ ha hE hw (qar_a8_orbit_positive A B C D S hd hS n)
    (qar_a8_orbit_uncertainty A B C D S hd hu n)

/-- A genuine integral comparison for relative energy, provided the reference
surplus above the instantaneous ground floor is integrable. -/
theorem qar_a9_relative_integral_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (hS : MeasurableSet S) (F G : X → ℝ)
    (hF : IntegrableOn F S μ) (hG : IntegrableOn G S μ) (h : ∀ x∈S, -G x≤F x) :
    -(∫ x in S,G x ∂μ)≤∫ x in S,F x ∂μ := by
  have hh := setIntegral_mono_on hG.neg hF hS h
  simpa only [MeasureTheory.integral_neg, Pi.neg_apply] using hh

theorem qar_a9_reference_surplus_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (hS : MeasurableSet S) (T : ℕ → X → ℝ) (G : X → ℝ)
    (hT : ∀ n, IntegrableOn (T n) S μ) (hG : IntegrableOn G S μ)
    (h : ∀ n x, x∈S → -G x≤T n x) :
    ∀ n, -(∫ x in S,G x ∂μ)≤∫ x in S,T n x ∂μ :=
  fun n => qar_a9_relative_integral_floor μ S hS (T n) G (hT n) hG (h n)

theorem qar_a9_cutoff_limit_floor (f : ℕ → ℝ) (L B : ℝ) (hf : Tendsto f atTop (𝓝 L))
    (h : ∀ n, B≤f n) : B≤L := by
  exact ge_of_tendsto hf (Filter.Eventually.of_forall h)

theorem qar_a9_relative_cutoff_uniform {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : ℕ → Set X) (T : ℕ → X → ℝ) (G : X → ℝ) (L : ℕ → ℝ) (B : ℝ)
    (hS : ∀ k, MeasurableSet (S k)) (hT : ∀ n k, IntegrableOn (T n) (S k) μ)
    (hG : ∀ k, IntegrableOn G (S k) μ) (hB : ∀ k, (∫ x in S k,G x ∂μ)≤B)
    (h : ∀ n k x, x∈S k → -G x≤T n x)
    (hlim : ∀ n, Tendsto (fun k => ∫ x in S k,T n x ∂μ) atTop (𝓝 (L n))) : ∀ n, -B≤L n := by
  intro n
  apply qar_a9_cutoff_limit_floor _ _ _ (hlim n)
  intro k
  exact (neg_le_neg (hB k)).trans (qar_a9_relative_integral_floor μ (S k) (hS k) _ _ (hT n k) (hG k) (h n k))

theorem qar_a9_relative_backreaction_obstruction (F G P : ℕ → ℝ) (A R B : ℝ)
    (hA : 0<A) (hR : 1<R) (hF : ∀ n,A*R^n≤F n) (hG : ∀ n,-B≤G n)
    (hP : ∀ n,P n=P 0) : ¬ ∀ n,F n+G n=P n :=
  qar_a8_no_periodic_sample_balance F G P A R B hA hR hF hG hP

/-- Uniformly subdominant negative remainder suffices; a constant lower
bound is not needed. -/
theorem qar_a9_subdominant_remainder (F G : ℕ → ℝ) (A R θ : ℝ)
    (hA : 0<A) (_hR : 1<R) (hθ : θ<1) (hF : ∀ n,A*R^n≤F n)
    (hG : ∀ n,-θ*(A*R^n)≤G n) :
    ∃ K : ℝ, 0<K ∧ ∀ n,K*R^n≤F n+G n := by
  refine ⟨(1-θ)*A,mul_pos (sub_pos.mpr hθ) hA,fun n => ?_⟩
  have hh := add_le_add (hF n) (hG n)
  convert hh using 1 ; ring

theorem qar_a9_subdominant_no_bounded_total (F G : ℕ → ℝ) (A R θ : ℝ)
    (hA : 0<A) (hR : 1<R) (hθ : θ<1) (hF : ∀ n,A*R^n≤F n)
    (hG : ∀ n,-θ*(A*R^n)≤G n) : ¬ ∃ B, ∀ n,F n+G n≤B := by
  obtain ⟨K,hK,h⟩ := qar_a9_subdominant_remainder F G A R θ hA hR hθ hF hG
  rintro ⟨B,hB⟩
  obtain ⟨n,hn⟩ := qar_a8_exponential_lower_unbounded K R hK hR _ h B
  exact (not_lt_of_ge (hB n)) hn

end QuantumEnergyA9

/-! Arbitrary energy thresholds and arbitrary time-independent shifts of
rational families. The denominator degree is strictly below the leading
numerator degree. -/
section RationalTailA9
open Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 4000000

theorem qar_a9_shift_numerator (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree≤d) (c t : ℝ) :
    qarA6RealPolynomial (fun i r => a i r+c*Q.coeff i) d t=
      qarA6RealPolynomial a d t+Polynomial.C c*Q := by
  ext i
  by_cases hi : i≤d
  · rw [qar_a6_real_poly_coeff _ d i hi t,Polynomial.coeff_add,qar_a6_real_poly_coeff _ d i hi t,
      Polynomial.coeff_C_mul]
  · have hh : d < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qar_a6_real_poly_degree _ d t) hh),
      Polynomial.coeff_add,Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qar_a6_real_poly_degree a d t) hh),
      Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hh)]
    simp

theorem qar_a9_rational_shift (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree≤d) (x c : ℝ) (hx : Q.eval x≠0) :
    qarA9RealRational (fun i t => a i t+c*Q.coeff i) d Q x=
      fun t => qarA9RealRational a d Q x t+c := by
  funext t
  have he := congrArg (fun P : Polynomial ℝ => P.eval x) (qar_a9_shift_numerator a d Q hQ c t)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,qar_a6_real_poly_eval] at he
  unfold qarA9RealRational
  rw [he]
  field_simp [hx]

theorem qar_a9_rational_tail_countable (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree<d) (hQc : (Q.map Complex.ofRealHom).natDegree<d)
    (hn : ∃ t, a d t≠a d 0) :
    {x : ℝ | Q.eval x≠0 ∧ qarA6Tail (qarA9RealRational a d Q x)}.Countable := by
  have hc (k : ℕ) : {x : ℝ | Q.eval x≠0 ∧ qarA6AnyPeriod
      (qarA9RealRational (fun i t => a i t+(k:ℝ)*Q.coeff i) d Q x)}.Countable := by
    apply qar_a9_real_rational_countable _ d Q hQc
    obtain ⟨t,ht⟩ := hn
    exact ⟨t,fun he => ht (add_right_cancel he)⟩
  apply (Set.countable_iUnion hc).mono
  intro x hx
  obtain ⟨k,hk⟩ := qar_a6_tail_integer _ hx.2
  apply Set.mem_iUnion.mpr
  refine ⟨k,hx.1,?_⟩
  rw [qar_a9_rational_shift a d Q hQ.le x (k:ℝ) hx.1]
  exact hk

theorem qar_a9_rational_tail_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree<d) (hQc : (Q.map Complex.ofRealHom).natDegree<d) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6Tail (qarA9RealRational a d Q x)) : ∀ t, a d t=a d 0 := by
  intro t
  by_contra hn
  exact hS ((qar_a9_rational_tail_countable a d Q hQ hQc ⟨t,hn⟩).mono (fun x hx => h x hx))

theorem qar_a9_rational_offset_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree<d) (hQc : (Q.map Complex.ofRealHom).natDegree<d) (b : ℝ → ℝ) (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6AnyPeriod (fun t => qarA9RealRational a d Q x t+b x)) : ∀ t, a d t=a d 0 :=
  qar_a9_rational_tail_rigidity a d Q hQ hQc S hS
    (fun x hx => ⟨(h x hx).1,⟨b x,(h x hx).2⟩⟩)

end RationalTailA9

/-! A9. A quadratic sampling inequality, valid for arbitrary positive
quadratic observables and uncertainty-satisfying covariances. This is a
finite-dimensional result, not the continuum curved-spacetime QEI. -/
section SamplingA9
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def qarA9Pair (K C : ℝ × ℝ × ℝ) : ℝ :=
  K.1*C.1+2*K.2.1*C.2.1+K.2.2*C.2.2

theorem qar_a9_pair_symm (K C : ℝ × ℝ × ℝ) : qarA9Pair K C=qarA9Pair C K := by
  unfold qarA9Pair; ring

theorem qar_a9_pair_shear (K C : ℝ × ℝ × ℝ) (hK : K.2.2≠0) :
    qarA9Pair K C=K.2.2*qarA8EnergyNumerator (-K.2.1/K.2.2) (qarA8Det K/K.2.2^2) C := by
  rw [qar_a8_energy_numerator_formula]
  unfold qarA9Pair qarA8Det
  field_simp [hK] ; ring

theorem qar_a9_pair_positive (K C : ℝ × ℝ × ℝ) (hK : qarA8Positive K) (hC : qarA8Positive C) :
    0<qarA9Pair K C := by
  have hW : 0<K.2.2 := SAP.positive_second hK
  rw [qar_a9_pair_shear K C hW.ne']
  exact mul_pos hW (qar_a8_energy_numerator_positive _ _ _ hC (div_pos hK.2 (by positivity)))

theorem qar_a9_pair_square_lower (K C : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    4*qarA8Det K*qarA8Det C≤(qarA9Pair K C)^2 := by
  have hW : 0<K.2.2 := SAP.positive_second hK
  have hE : 0≤qarA8Det K/K.2.2^2 := div_nonneg hK.2.le (by positivity)
  have hh := mul_le_mul_of_nonneg_left (qar_a9_energy_square_lower (-K.2.1/K.2.2) _ C hE) (sq_nonneg K.2.2)
  have he : K.2.2^2*(4*(qarA8Det K/K.2.2^2)*qarA8Det C)=4*qarA8Det K*qarA8Det C := by
    field_simp [hW.ne']
  rw [he] at hh
  rw [qar_a9_pair_shear K C hW.ne',mul_pow]
  exact hh

theorem qar_a9_pair_uncertainty_floor (K C : ℝ × ℝ × ℝ) (hK : qarA8Positive K) (hC : qarA8Positive C)
    (hu : 1/4≤qarA8Det C) : Real.sqrt (qarA8Det K)≤qarA9Pair K C := by
  have hd : 0<qarA8Det K := hK.2
  have h1 := qar_a9_pair_square_lower K C hK
  have h2 := mul_le_mul_of_nonneg_left hu (show 0≤4*qarA8Det K by positivity)
  have h3 : qarA8Det K≤(qarA9Pair K C)^2 := by linarith
  have hp := qar_a9_pair_positive K C hK hC
  have hs := Real.sq_sqrt hd.le
  have hsn := Real.sqrt_nonneg (qarA8Det K)
  by_contra! hh
  have hp' := mul_pos (sub_pos.mpr hh) (add_pos_of_nonneg_of_pos hsn hp)
  nlinarith

theorem qar_a9_pair_step_adjoint (a b c d : ℝ) (K C : ℝ × ℝ × ℝ) :
    qarA9Pair K (qarA8Step a b c d C)=qarA9Pair (qarA8Step a c b d K) C := by
  unfold qarA9Pair qarA8Step
  dsimp only
  ring

theorem qar_a9_pair_transported_floor (a b c d : ℝ) (K C : ℝ × ℝ × ℝ) (hd : a*d-b*c=1)
    (hK : qarA8Positive K) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    Real.sqrt (qarA8Det K)≤qarA9Pair K (qarA8Step a b c d C) :=
  qar_a9_pair_uncertainty_floor K _ hK (qar_a8_step_positive a b c d C hd hC) (by
    rw [qar_a8_step_det,hd,one_pow,one_mul]; exact hu)

theorem qar_a9_sampled_pair_floor {ι : Type*} (I : Finset ι) (w : ι → ℝ) (K C : ι → ℝ × ℝ × ℝ)
    (hw : ∀ i∈I, 0≤w i) (hK : ∀ i∈I, qarA8Positive (K i)) (hC : ∀ i∈I, qarA8Positive (C i))
    (hu : ∀ i∈I, 1/4≤qarA8Det (C i)) :
    ∑ i ∈ I, w i*Real.sqrt (qarA8Det (K i)) ≤ ∑ i ∈ I, w i*qarA9Pair (K i) (C i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (qar_a9_pair_uncertainty_floor _ _ (hK i hi) (hC i hi) (hu i hi)) (hw i hi)

theorem qar_a9_sampled_relative_floor {ι : Type*} (I : Finset ι) (w r : ι → ℝ) (K C : ι → ℝ × ℝ × ℝ)
    (hw : ∀ i∈I, 0≤w i) (hK : ∀ i∈I, qarA8Positive (K i)) (hC : ∀ i∈I, qarA8Positive (C i))
    (hu : ∀ i∈I, 1/4≤qarA8Det (C i)) :
    -(∑ i ∈ I, w i*(r i-Real.sqrt (qarA8Det (K i))))≤∑ i ∈ I, w i*(qarA9Pair (K i) (C i)-r i) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (qar_a9_pair_uncertainty_floor _ _ (hK i hi) (hC i hi) (hu i hi)) (hw i hi)
  linarith

end SamplingA9


/-! A10 transfer: EBP AX98 and AX99 algebra, canonical kernel dynamics,
causal response and geometric transport. The continuum state and stress
tensor identifications remain separate obligations. -/
section EBPQuantumA10
open Set Filter MeasureTheory Topology
open scoped Topology SchwartzMap BigOperators FourierTransform
noncomputable section
set_option maxHeartbeats 4000000
section Algebra
variable {A : Type*} [Ring A]

def qarA10_comm (a b : A) : A := a*b-b*a
def qarA10_anti (a b : A) : A := a*b+b*a

theorem comm_swap (a b : A) : qarA10_comm a b = -qarA10_comm b a := by
  unfold qarA10_comm; noncomm_ring

theorem comm_self (a : A) : qarA10_comm a a = 0 := by
  unfold qarA10_comm; noncomm_ring

theorem comm_add_left (a b c : A) : qarA10_comm (a+b) c = qarA10_comm a c + qarA10_comm b c := by
  unfold qarA10_comm; noncomm_ring

theorem comm_add_right (a b c : A) : qarA10_comm a (b+c) = qarA10_comm a b + qarA10_comm a c := by
  unfold qarA10_comm; noncomm_ring

theorem comm_mul_left (a b c : A) : qarA10_comm (a*b) c = a*qarA10_comm b c + qarA10_comm a c*b := by
  unfold qarA10_comm; noncomm_ring

theorem comm_mul_right (a b c : A) : qarA10_comm a (b*c) = qarA10_comm a b*c + b*qarA10_comm a c := by
  unfold qarA10_comm; noncomm_ring

theorem comm_jacobi (a b c : A) :
    qarA10_comm a (qarA10_comm b c) + qarA10_comm b (qarA10_comm c a) + qarA10_comm c (qarA10_comm a b) = 0 := by
  unfold qarA10_comm; noncomm_ring

theorem comm_quad (a b c d : A) :
    qarA10_comm (a*b) (c*d) = a*qarA10_comm b c*d + a*c*qarA10_comm b d +
      qarA10_comm a c*d*b + c*qarA10_comm a d*b := by
  unfold qarA10_comm; noncomm_ring

theorem car_quad (a b c d : A) :
    qarA10_comm (a*b) (c*d) = a*qarA10_anti b c*d - a*c*qarA10_anti b d +
      qarA10_anti a c*d*b - c*qarA10_anti a d*b := by
  unfold qarA10_comm qarA10_anti; noncomm_ring

theorem car_linear (a b c : A) :
    qarA10_comm (a*b) c = a*qarA10_anti b c - qarA10_anti a c*b := by
  unfold qarA10_comm qarA10_anti; noncomm_ring

theorem comm_central_sub (a b u v : A)
    (hu : qarA10_comm u b = 0) (hv : qarA10_comm a v = 0) (huv : qarA10_comm u v = 0) :
    qarA10_comm (a-u) (b-v) = qarA10_comm a b := by
  unfold qarA10_comm at *
  calc
    (a-u)*(b-v)-(b-v)*(a-u) =
      (a*b-b*a)-(u*b-b*u)-(a*v-v*a)+(u*v-v*u) := by noncomm_ring
    _ = a*b-b*a := by rw [hu,hv,huv]; simp

theorem comm_quad_locality (a b c d : A)
    (hbc : qarA10_comm b c = 0) (hbd : qarA10_comm b d = 0)
    (hac : qarA10_comm a c = 0) (had : qarA10_comm a d = 0) : qarA10_comm (a*b) (c*d) = 0 := by
  rw [comm_quad,hbc,hbd,hac,had]; simp

theorem car_quad_locality (a b c d : A)
    (hbc : qarA10_anti b c = 0) (hbd : qarA10_anti b d = 0)
    (hac : qarA10_anti a c = 0) (had : qarA10_anti a d = 0) : qarA10_comm (a*b) (c*d) = 0 := by
  rw [car_quad,hbc,hbd,hac,had]; simp

theorem boson_square (a b : A) (h : qarA10_comm a b*a = a*qarA10_comm a b)
    (h' : qarA10_comm a b*b = b*qarA10_comm a b) :
    qarA10_comm (a*a) (b*b) = 2*qarA10_comm a b*(a*b+b*a) := by
  rw [comm_quad]
  have h1 : a*qarA10_comm a b*b = qarA10_comm a b*a*b := by rw [h]
  have h2 : a*b*qarA10_comm a b = qarA10_comm a b*a*b := by
    calc
      a*b*qarA10_comm a b = a*(b*qarA10_comm a b) := by noncomm_ring
      _ = a*(qarA10_comm a b*b) := by rw [h']
      _ = qarA10_comm a b*a*b := by rw [h]; noncomm_ring
  have h3 : b*qarA10_comm a b*a = qarA10_comm a b*b*a := by rw [h']
  rw [h1,h2,h3]
  noncomm_ring

end Algebra

section Expectation
variable {A : Type*} [Ring A] [Module ℂ A]

-- The algebra action and the linear functional are supplied by a representation.
-- No positivity or quasifree-state existence is asserted here.
theorem expectation_comm_swap (ω : A →ₗ[ℂ] ℂ) (a b : A) :
    ω (qarA10_comm a b) = -ω (qarA10_comm b a) := by
  rw [comm_swap a b, map_neg]

theorem expectation_comm_add (ω : A →ₗ[ℂ] ℂ) (a b c : A) :
    ω (qarA10_comm (a+b) c) = ω (qarA10_comm a c) + ω (qarA10_comm b c) := by
  rw [comm_add_left,map_add]

theorem expectation_car_local (ω : A →ₗ[ℂ] ℂ) (a b c d : A)
    (hbc : qarA10_anti b c = 0) (hbd : qarA10_anti b d = 0)
    (hac : qarA10_anti a c = 0) (had : qarA10_anti a d = 0) : ω (qarA10_comm (a*b) (c*d)) = 0 := by
  rw [car_quad_locality a b c d hbc hbd hac had,map_zero]

theorem expectation_ccr_local (ω : A →ₗ[ℂ] ℂ) (a b c d : A)
    (hbc : qarA10_comm b c = 0) (hbd : qarA10_comm b d = 0)
    (hac : qarA10_comm a c = 0) (had : qarA10_comm a d = 0) : ω (qarA10_comm (a*b) (c*d)) = 0 := by
  rw [comm_quad_locality a b c d hbc hbd hac had,map_zero]

end Expectation

section WickContractions
-- Algebraic contractions of a complex two-point function, before taking
-- coincident limits. The required analytic product is a separate problem.
def qarA10_bosonCross (ac ad bc bd : ℂ) : ℂ := ac*bd+ad*bc
def qarA10_fermionCross (ac ad bc bd : ℂ) : ℂ := -ac*bd+ad*bc

theorem boson_wick_connected (ab cd ac ad bc bd : ℂ) :
    ab*cd+ac*bd+ad*bc-ab*cd = qarA10_bosonCross ac ad bc bd := by
  unfold qarA10_bosonCross; ring

theorem fermion_wick_connected (ab cd ac ad bc bd : ℂ) :
    ab*cd-ac*bd+ad*bc-ab*cd = qarA10_fermionCross ac ad bc bd := by
  unfold qarA10_fermionCross; ring

theorem boson_cross_swap_left (ac ad bc bd : ℂ) :
    qarA10_bosonCross ac ad bc bd = qarA10_bosonCross bc bd ac ad := by
  unfold qarA10_bosonCross; ring

theorem fermion_cross_swap_left (ac ad bc bd : ℂ) :
    qarA10_fermionCross ac ad bc bd = -qarA10_fermionCross bc bd ac ad := by
  unfold qarA10_fermionCross; ring

theorem boson_cross_factor (ac ad bc bd k l : ℂ) :
    qarA10_bosonCross (k*ac) (k*ad) (l*bc) (l*bd) = k*l*qarA10_bosonCross ac ad bc bd := by
  unfold qarA10_bosonCross; ring

theorem fermion_cross_factor (ac ad bc bd k l : ℂ) :
    qarA10_fermionCross (k*ac) (k*ad) (l*bc) (l*bd) = k*l*qarA10_fermionCross ac ad bc bd := by
  unfold qarA10_fermionCross; ring

theorem square_wick_difference (w z : ℂ) : 2*w^2-2*z^2 = 2*(w-z)*(w+z) := by ring

theorem square_wick_response_nonzero (w z : ℂ) (h₁ : w ≠ z) (h₂ : w ≠ -z) :
    2*w^2-2*z^2 ≠ 0 := by
  rw [square_wick_difference]
  have hd : w-z ≠ 0 := sub_ne_zero.mpr h₁
  have hs : w+z ≠ 0 := by
    intro h
    apply h₂
    calc
      w = (w+z)-z := by ring
      _ = -z := by rw [h,zero_sub]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd) hs

end WickContractions

section PhaseSpace
-- Exact two-dimensional canonical phase space of one scalar mode.
def qarA10_symp (q p r s : ℝ) : ℝ := q*s-p*r

theorem symp_skew (q p r s : ℝ) : qarA10_symp q p r s = -qarA10_symp r s q p := by
  unfold qarA10_symp; ring

theorem symp_alternating (q p : ℝ) : qarA10_symp q p q p = 0 := by
  unfold qarA10_symp; ring

theorem symp_nondegenerate (q p : ℝ) (h : ∀ r s : ℝ, qarA10_symp q p r s = 0) : q=0 ∧ p=0 := by
  have hq := h 0 1
  have hp := h 1 0
  simp [qarA10_symp] at hq hp
  exact ⟨hq,hp⟩

theorem symp_matrix (a b c d q p r s : ℝ) :
    qarA10_symp (a*q+b*p) (c*q+d*p) (a*r+b*s) (c*r+d*s) = (a*d-b*c)*qarA10_symp q p r s := by
  unfold qarA10_symp; ring

theorem symp_matrix_iff (a b c d : ℝ) :
    (∀ q p r s : ℝ, qarA10_symp (a*q+b*p) (c*q+d*p) (a*r+b*s) (c*r+d*s) = qarA10_symp q p r s) ↔
    a*d-b*c=1 := by
  constructor
  · intro h
    have h₀ := h 1 0 0 1
    simpa [qarA10_symp, mul_comm] using h₀
  · intro h q p r s
    rw [symp_matrix,h,one_mul]

theorem symp_inverse_left (a b c d q p : ℝ) (h : a*d-b*c=1) :
    d*(a*q+b*p)-b*(c*q+d*p)=q ∧ -c*(a*q+b*p)+a*(c*q+d*p)=p := by
  constructor
  · linear_combination q*h
  · linear_combination p*h

theorem symp_inverse_right (a b c d q p : ℝ) (h : a*d-b*c=1) :
    a*(d*q-b*p)+b*(-c*q+a*p)=q ∧ c*(d*q-b*p)+d*(-c*q+a*p)=p := by
  constructor
  · linear_combination q*h
  · linear_combination p*h

theorem symp_composition (a b c d e f g h : ℝ) :
    (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring

theorem symp_ode_derivative (q p r s : ℝ → ℝ) (t Ω : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-Ω*q t) t)
    (hr : HasDerivAt r (s t) t) (hs : HasDerivAt s (-Ω*r t) t) :
    HasDerivAt (fun x => qarA10_symp (q x) (p x) (r x) (s x)) 0 t := by
  have H := (hq.mul hs).sub (hp.mul hr)
  unfold qarA10_symp
  convert H using 1 ; ring

theorem symp_hamiltonian_derivative (q p r s : ℝ → ℝ) (t A B C : ℝ)
    (hq : HasDerivAt q (A*q t+B*p t) t)
    (hp : HasDerivAt p (C*q t-A*p t) t)
    (hr : HasDerivAt r (A*r t+B*s t) t)
    (hs : HasDerivAt s (C*r t-A*s t) t) :
    HasDerivAt (fun x => qarA10_symp (q x) (p x) (r x) (s x)) 0 t := by
  have H := (hq.mul hs).sub (hp.mul hr)
  unfold qarA10_symp
  convert H using 1 ; ring

theorem canonical_covariance_invariance (a b c d x y z : ℝ) :
    (a^2*x+2*a*b*y+b^2*z)*(c^2*x+2*c*d*y+d^2*z)-
      (a*c*x+(a*d+b*c)*y+b*d*z)^2 = (a*d-b*c)^2*(x*z-y^2) := by ring

theorem canonical_uncertainty_invariance (a b c d x y z : ℝ) (h : a*d-b*c=1)
    (hu : (1/4:ℝ) ≤ x*z-y^2) :
    (1/4:ℝ) ≤ (a^2*x+2*a*b*y+b^2*z)*(c^2*x+2*c*d*y+d^2*z)-
      (a*c*x+(a*d+b*c)*y+b*d*z)^2 := by
  rw [canonical_covariance_invariance,h]
  simpa using hu

end PhaseSpace

section CausalResponse
variable {X : Type*}
-- A pointwise qarA10_retarded kernel is NOT a multiplication of distributions.
noncomputable def qarA10_retarded (past : X → X → Prop) (K : X → X → ℂ) (x y : X) : ℂ := by
  classical
  exact if past x y then -Complex.I*K x y else 0

theorem retarded_future_zero (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : ¬ past x y) : qarA10_retarded past K x y = 0 := by
  classical
  simp [qarA10_retarded,h]

theorem retarded_past_value (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : past x y) : qarA10_retarded past K x y = -Complex.I*K x y := by
  classical
  simp [qarA10_retarded,h]

theorem retarded_nonzero (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : past x y) (hk : K x y ≠ 0) : qarA10_retarded past K x y ≠ 0 := by
  rw [retarded_past_value past K x y h]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk

theorem retarded_add (past : X → X → Prop) (K L : X → X → ℂ) (x y : X) :
    qarA10_retarded past (fun u v => K u v+L u v) x y = qarA10_retarded past K x y+qarA10_retarded past L x y := by
  classical
  by_cases h : past x y <;> simp [qarA10_retarded,h,mul_add]

theorem retarded_causal_split (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (hp : past x y) (hf : ¬ past y x) :
    qarA10_retarded past K x y-qarA10_retarded past K y x = -Complex.I*K x y := by
  rw [retarded_past_value past K x y hp, retarded_future_zero past K y x hf,sub_zero]

-- Contact distributions are represented here by their defining annihilation
-- on tests in a designated off-diagonal subspace. No topology is assumed.
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def qarA10_localOn (S : Submodule ℂ V) (L : V →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ S, L f=0

theorem local_add (S : Submodule ℂ V) (L M : V →ₗ[ℂ] ℂ)
    (hL : qarA10_localOn S L) (hM : qarA10_localOn S M) : qarA10_localOn S (L+M) := by
  intro f hf
  change L f+M f=0
  rw [hL f hf,hM f hf,add_zero]

theorem local_smul (S : Submodule ℂ V) (L : V →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : qarA10_localOn S L) : qarA10_localOn S (c • L) := by
  intro f hf
  change c*L f=0
  rw [hL f hf,mul_zero]

theorem local_difference (S : Submodule ℂ V) (L M : V →ₗ[ℂ] ℂ)
    (hL : qarA10_localOn S L) (hM : qarA10_localOn S M) : qarA10_localOn S (L-M) := by
  intro f hf
  change L f-M f=0
  rw [hL f hf,hM f hf,sub_zero]

theorem contact_cannot_cancel (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : qarA10_localOn S L) (f : V) (hf : f ∈ S) (hR : R f ≠ 0) : (R+L) f ≠ 0 := by
  change R f+L f ≠ 0
  rw [hL f hf,add_zero]
  exact hR

theorem contact_invariant_restriction (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : qarA10_localOn S L) : ∀ f ∈ S, (R+L) f=R f := by
  intro f hf
  change R f+L f=R f
  rw [hL f hf,add_zero]

theorem response_nonlocal_after_contact (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : qarA10_localOn S L) (hR : ¬ qarA10_localOn S R) : ¬ qarA10_localOn S (R+L) := by
  intro h
  apply hR
  intro f hf
  rw [← contact_invariant_restriction S R L hL f hf]
  exact h f hf

end CausalResponse

section Geometry
-- Geometric identities for radial Hessians, with actual differentiation
-- of the radial world function still to be connected to the AX97 family.
theorem radial_eigen_radial (u v x y z : ℝ) (h : x^2+y^2+z^2=1) :
    (u*x*x+v*(1-x*x))*x + (u-v)*x*y*y + (u-v)*x*z*z=u*x := by
  linear_combination ((u-v)*x)*h

theorem radial_eigen_transverse (u v x y z a b c : ℝ) (h : x*a+y*b+z*c=0) :
    (u*x*x+v*(1-x*x))*a+(u-v)*x*y*b+(u-v)*x*z*c=v*a := by
  linear_combination ((u-v)*x)*h

theorem radial_spatial_det (u v x y z : ℝ) (h : x^2+y^2+z^2=1) :
    let A := v+(u-v)*x^2
    let B := v+(u-v)*y^2
    let C := v+(u-v)*z^2
    let D := (u-v)*x*y
    let E := (u-v)*x*z
    let F := (u-v)*y*z
    A*B*C+2*D*E*F-A*F^2-B*E^2-C*D^2 = u*v^2 := by
  dsimp
  linear_combination ((u-v)*v^2)*h

theorem radial_four_det (a b c d v : ℝ) :
    a*d*v*v-b*c*v*v=(a*d-b*c)*v^2 := by ring

theorem radial_four_det_nonzero (a b c d v : ℝ) (h : a*d-b*c ≠ 0) (hv : v ≠ 0) :
    (a*d-b*c)*v^2 ≠ 0 := mul_ne_zero h (pow_ne_zero 2 hv)

-- Four dimensional conformal metric volume density = a^4 for positive a.
theorem conformal_volume_positive (a : ℝ) (ha : 0<a) : 0<a^4 := by positivity

theorem vanVleck_conformal_weight (D a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    D/(a^4*b^4)*(a*b)^4=D := by
  field_simp [ha,hb]

theorem flat_world_eikonal (t x y z : ℝ) :
    -t^2+x^2+y^2+z^2=2*((-t^2+x^2+y^2+z^2)/2) := by ring

theorem conformal_massless_mode (a da dda q dq ddq k : ℝ) (ha : a ≠ 0) :
    let φ := q/a
    let dφ := dq/a-q*da/a^2
    let ddφ := ddq/a-2*dq*da/a^2-q*dda/a^2+2*q*da^2/a^3
    ddφ+2*(da/a)*dφ+(k^2+dda/a)*φ=(ddq+k^2*q)/a := by
  dsimp
  field_simp [ha] ; ring

theorem conformal_mode_solution (a da dda q dq ddq k : ℝ) (ha : a ≠ 0)
    (h : ddq+k^2*q=0) :
    (ddq/a-2*dq*da/a^2-q*dda/a^2+2*q*da^2/a^3)+
    2*(da/a)*(dq/a-q*da/a^2)+(k^2+dda/a)*(q/a)=0 := by
  calc
    _ = (ddq+k^2*q)/a := conformal_massless_mode a da dda q dq ddq k ha
    _ = 0 := by rw [h,zero_div]

theorem conformal_canonical_symp (a da q p r s : ℝ) (ha : a ≠ 0) :
    a^2*qarA10_symp (q/a) (p/a-q*da/a^2) (r/a) (s/a-r*da/a^2)=qarA10_symp q p r s := by
  unfold qarA10_symp
  field_simp [ha] ; ring

theorem conformal_mode_product (a b q r : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (q/a)*(r/b)*(a*b)=q*r := by field_simp [ha,hb]

-- Differentiate an actual quotient rather than merely naming its jet.
theorem conformal_field_derivative (a q : ℝ → ℝ) (t da dq : ℝ)
    (ha : HasDerivAt a da t) (hq : HasDerivAt q dq t) (hn : a t ≠ 0) :
    HasDerivAt (fun x => q x/a x) (dq/a t-q t*da/(a t)^2) t := by
  have H := hq.div ha hn
  convert H using 1 ; field_simp [hn]

-- Coincidence jet of reciprocal powers; these are actual first derivatives.
theorem reciprocal_scale_derivative (a : ℝ → ℝ) (t da : ℝ)
    (ha : HasDerivAt a da t) (hn : a t ≠ 0) :
    HasDerivAt (fun x => 1/a x) (-da/(a t)^2) t := by
  have H := (hasDerivAt_const t (1:ℝ)).div ha hn
  convert H using 1 ; simp

end Geometry

section Transport
-- Product differentiation for the Hadamard transport amplitude. Inputs
-- are derivatives of actual scalar functions on a parameterized curve.
theorem transport_product (U V : ℝ → ℝ) (t u v c : ℝ)
    (hU : HasDerivAt U u t) (hV : HasDerivAt V v t)
    (hu : u+c*U t=0) (hv : v-c*V t=0) :
    HasDerivAt (fun s => U s*V s) 0 t := by
  have H := hU.mul hV
  have hz : u*V t+U t*v=0 := by
    linear_combination V t*hu+U t*hv
  rw [hz] at H
  exact H

theorem transport_ratio (U V : ℝ → ℝ) (t u v c : ℝ)
    (hU : HasDerivAt U u t) (hV : HasDerivAt V v t)
    (hn : V t ≠ 0) (hu : u+c*U t=0) (hv : v+c*V t=0) :
    HasDerivAt (fun s => U s/V s) 0 t := by
  have H := hU.div hV hn
  have hz : u*V t-U t*v=0 := by
    linear_combination V t*hu-U t*hv
  rw [hz,zero_div] at H
  exact H

theorem transport_square (U : ℝ → ℝ) (t u c : ℝ)
    (hU : HasDerivAt U u t) (hu : u+c*U t=0) :
    HasDerivAt (fun s => (U s)^2) (-2*c*(U t)^2) t := by
  have H := hU.mul hU
  have hz : u*U t+U t*u = -2*c*(U t)^2 := by
    linear_combination (2*U t)*hu
  rw [hz] at H
  rw [show (fun s => (U s)^2) = (U * U) by
    funext s
    exact pow_two (U s)]
  exact H

theorem transport_square_root (U : ℝ → ℝ) (t u c : ℝ)
    (_hU : HasDerivAt U u t) (hn : U t ≠ 0)
    (h : 2*U t*u+2*c*(U t)^2=0) : u+c*U t=0 := by
  have hz : (2*U t)*(u+c*U t)=0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hn)

-- Hadamard transport coefficient recurrence at coincidence in dimension four
-- for the convention 2 sigma^mu nabla_mu U + (box sigma - 4) U = 0.
-- The geometric values of box sigma and P U are external to these identities.
theorem hadamard_V0_coincidence (v p : ℝ) (h : 2*v = -p) : v = -p/2 := by linarith

theorem hadamard_recursion_coincidence (n : ℕ) (v p : ℝ)
    (h : 2*((n:ℝ)+1)*((n:ℝ)+2)*v = -p) :
    v = -p/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hd : 2*((n:ℝ)+1)*((n:ℝ)+2) ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  linear_combination h

end Transport

section Canonical
-- Time-dependent quadratic Hamiltonian, with both solutions on the same flow.
theorem ax99_symplectic_flow (q p r s A B C : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (A t*q t+B t*p t) t)
    (hp : ∀ t, HasDerivAt p (C t*q t-A t*p t) t)
    (hr : ∀ t, HasDerivAt r (A t*r t+B t*s t) t)
    (hs : ∀ t, HasDerivAt s (C t*r t-A t*s t) t) (x y : ℝ) :
    qarA10_symp (q x) (p x) (r x) (s x) = qarA10_symp (q y) (p y) (r y) (s y) := by
  have hd (t : ℝ) := symp_hamiltonian_derivative q p r s t (A t) (B t) (C t) (hq t) (hp t) (hr t) (hs t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

theorem ax99_oscillator_flow (q p r s Ω : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-Ω t*q t) t)
    (hr : ∀ t, HasDerivAt r (s t) t) (hs : ∀ t, HasDerivAt s (-Ω t*r t) t) (x y : ℝ) :
    qarA10_symp (q x) (p x) (r x) (s x) = qarA10_symp (q y) (p y) (r y) (s y) := by
  have hd (t : ℝ) := symp_ode_derivative q p r s t (Ω t) (hq t) (hp t) (hr t) (hs t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

theorem ax99_fundamental_det (q p r s Ω : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-Ω t*q t) t)
    (hr : ∀ t, HasDerivAt r (s t) t) (hs : ∀ t, HasDerivAt s (-Ω t*r t) t)
    (h0 : q 0=1) (h1 : p 0=0) (h2 : r 0=0) (h3 : s 0=1) (t : ℝ) :
    q t*s t-r t*p t=1 := by
  have h := ax99_oscillator_flow q p r s Ω hq hp hr hs t 0
  rw [h0,h1,h2,h3] at h
  simpa [qarA10_symp,mul_comm] using h

-- Kernel of the canonical commutator from a normalized fundamental pair.
def qarA10_modeKernel (q r : ℝ → ℝ) (x y : ℝ) : ℝ := q y*r x-r y*q x

theorem ax99_kernel_skew (q r : ℝ → ℝ) (x y : ℝ) :
    qarA10_modeKernel q r x y = -qarA10_modeKernel q r y x := by unfold qarA10_modeKernel; ring

theorem ax99_kernel_diagonal (q r : ℝ → ℝ) (x : ℝ) : qarA10_modeKernel q r x x=0 := by unfold qarA10_modeKernel; ring

theorem ax99_kernel_dx (q p r s : ℝ → ℝ) (x y : ℝ)
    (hq : HasDerivAt q (p x) x) (hr : HasDerivAt r (s x) x) :
    HasDerivAt (fun t => qarA10_modeKernel q r t y) (q y*s x-r y*p x) x :=
  (hr.const_mul (q y)).sub (hq.const_mul (r y))

theorem ax99_kernel_dy (q p r s : ℝ → ℝ) (x y : ℝ)
    (hq : HasDerivAt q (p y) y) (hr : HasDerivAt r (s y) y) :
    HasDerivAt (qarA10_modeKernel q r x) (p y*r x-s y*q x) y :=
  (hq.mul_const (r x)).sub (hr.mul_const (q x))

theorem ax99_kernel_dx_diag (q p r s : ℝ → ℝ) (x : ℝ)
    (hq : HasDerivAt q (p x) x) (hr : HasDerivAt r (s x) x)
    (h : q x*s x-r x*p x=1) : HasDerivAt (fun t => qarA10_modeKernel q r t x) 1 x := by
  rw [←h]
  exact ax99_kernel_dx q p r s x x hq hr

theorem ax99_kernel_dy_diag (q p r s : ℝ → ℝ) (x : ℝ)
    (hq : HasDerivAt q (p x) x) (hr : HasDerivAt r (s x) x)
    (h : q x*s x-r x*p x=1) : HasDerivAt (qarA10_modeKernel q r x) (-1) x := by
  apply (ax99_kernel_dy q p r s x x hq hr).congr_deriv
  linear_combination -h

theorem ax99_kernel_ddx (q p r s Ω : ℝ → ℝ) (x y : ℝ)
    (hp : HasDerivAt p (-Ω x*q x) x) (hs : HasDerivAt s (-Ω x*r x) x) :
    HasDerivAt (fun t => q y*s t-r y*p t) (-Ω x*qarA10_modeKernel q r x y) x := by
  apply ((hs.const_mul (q y)).sub (hp.const_mul (r y))).congr_deriv
  unfold qarA10_modeKernel
  ring

theorem ax99_kernel_ddy (q p r s Ω : ℝ → ℝ) (x y : ℝ)
    (hp : HasDerivAt p (-Ω y*q y) y) (hs : HasDerivAt s (-Ω y*r y) y) :
    HasDerivAt (fun t => p t*r x-s t*q x) (-Ω y*qarA10_modeKernel q r x y) y := by
  apply ((hp.mul_const (r x)).sub (hs.mul_const (q x))).congr_deriv
  unfold qarA10_modeKernel
  ring

theorem ax99_kernel_basis (q r : ℝ → ℝ) (a b c d x y : ℝ) :
    qarA10_modeKernel (fun t => a*q t+b*r t) (fun t => c*q t+d*r t) x y =
      (a*d-b*c)*qarA10_modeKernel q r x y := by unfold qarA10_modeKernel; ring

theorem ax99_kernel_basis_invariant (q r : ℝ → ℝ) (a b c d x y : ℝ) (h : a*d-b*c=1) :
    qarA10_modeKernel (fun t => a*q t+b*r t) (fun t => c*q t+d*r t) x y = qarA10_modeKernel q r x y := by
  rw [ax99_kernel_basis,h,one_mul]

theorem ax99_kernel_plucker (q r : ℝ → ℝ) (x y z t : ℝ) :
    qarA10_modeKernel q r x y*qarA10_modeKernel q r z t-qarA10_modeKernel q r x z*qarA10_modeKernel q r y t+
      qarA10_modeKernel q r x t*qarA10_modeKernel q r y z=0 := by unfold qarA10_modeKernel; ring

-- Actual second derivative equations in both variables, not just formal jets.
theorem ax99_kernel_bisolution (q p r s Ω : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-Ω t*q t) t)
    (hr : ∀ t, HasDerivAt r (s t) t) (hs : ∀ t, HasDerivAt s (-Ω t*r t) t) (x y : ℝ) :
    deriv (deriv (fun t => qarA10_modeKernel q r t y)) x + Ω x*qarA10_modeKernel q r x y=0 ∧
    deriv (deriv (qarA10_modeKernel q r x)) y + Ω y*qarA10_modeKernel q r x y=0 := by
  have hX : deriv (fun t => qarA10_modeKernel q r t y) = fun t => q y*s t-r y*p t := by
    funext t
    exact (ax99_kernel_dx q p r s t y (hq t) (hr t)).deriv
  have hY : deriv (qarA10_modeKernel q r x) = fun t => p t*r x-s t*q x := by
    funext t
    exact (ax99_kernel_dy q p r s x t (hq t) (hr t)).deriv
  rw [hX,hY,(ax99_kernel_ddx q p r s Ω x y (hp x) (hs x)).deriv,
    (ax99_kernel_ddy q p r s Ω x y (hp y) (hs y)).deriv]
  constructor <;> ring

-- Positive-frequency normalized oscillator, actual trigonometric solutions.
def qarA10_oscQ (k t : ℝ) : ℝ := Real.cos (k*t)
def qarA10_oscR (k t : ℝ) : ℝ := Real.sin (k*t)/k

theorem ax99_oscQ_derivative (k t : ℝ) : HasDerivAt (qarA10_oscQ k) (-k*Real.sin (k*t)) t := by
  apply (((hasDerivAt_id t).const_mul k).cos).congr_deriv
  simp only [id_eq]
  ring

theorem ax99_oscR_derivative (k t : ℝ) (hk : k≠0) : HasDerivAt (qarA10_oscR k) (Real.cos (k*t)) t := by
  apply (((hasDerivAt_id t).const_mul k).sin.div_const k).congr_deriv
  simp only [id_eq]
  field_simp [hk]

theorem ax99_osc_kernel (k x y : ℝ) : qarA10_modeKernel (qarA10_oscQ k) (qarA10_oscR k) x y=Real.sin (k*(x-y))/k := by
  unfold qarA10_modeKernel qarA10_oscQ qarA10_oscR
  rw [mul_sub,Real.sin_sub]
  ring

theorem ax99_osc_kernel_normalized (k x : ℝ) (hk : k≠0) :
    HasDerivAt (fun t => qarA10_modeKernel (qarA10_oscQ k) (qarA10_oscR k) t x) 1 x := by
  have H := ax99_kernel_dx (qarA10_oscQ k) (fun t => -k*Real.sin (k*t)) (qarA10_oscR k) (qarA10_oscQ k) x x
    (ax99_oscQ_derivative k x) (ax99_oscR_derivative k x hk)
  apply H.congr_deriv
  unfold qarA10_oscQ qarA10_oscR
  have h := Real.sin_sq_add_cos_sq (k*x)
  calc
    Real.cos (k*x)*Real.cos (k*x)-Real.sin (k*x)/k*(-k*Real.sin (k*x)) =
      Real.sin (k*x)^2+Real.cos (k*x)^2 := by
        field_simp [hk]
        ring
    _ = 1 := h

end Canonical

section Quadratic
variable {A : Type*} [Ring A]
-- Higher polynomial identities preserve locality of genuine algebra elements.
theorem ax99_comm_neg_left (a b : A) : qarA10_comm (-a) b = -qarA10_comm a b := by unfold qarA10_comm; noncomm_ring

theorem ax99_comm_neg_right (a b : A) : qarA10_comm a (-b) = -qarA10_comm a b := by unfold qarA10_comm; noncomm_ring

theorem ax99_comm_sub_left (a b c : A) : qarA10_comm (a-b) c = qarA10_comm a c-qarA10_comm b c := by unfold qarA10_comm; noncomm_ring

theorem ax99_comm_sub_right (a b c : A) : qarA10_comm a (b-c) = qarA10_comm a b-qarA10_comm a c := by unfold qarA10_comm; noncomm_ring

theorem ax99_comm_one_left (a : A) : qarA10_comm 1 a=0 := by unfold qarA10_comm; simp

theorem ax99_comm_one_right (a : A) : qarA10_comm a 1=0 := by unfold qarA10_comm; simp

theorem ax99_comm_pow_local (a b : A) (h : qarA10_comm a b=0) (n : ℕ) : qarA10_comm (a^n) b=0 := by
  induction n with
  | zero => simpa using ax99_comm_one_left b
  | succ n ih => rw [pow_succ,comm_mul_left,h,ih]; simp

theorem ax99_comm_powers_local (a b : A) (h : qarA10_comm a b=0) (n m : ℕ) : qarA10_comm (a^n) (b^m)=0 := by
  induction m with
  | zero => simpa using ax99_comm_one_right (a^n)
  | succ m ih => rw [pow_succ,comm_mul_right,ih,ax99_comm_pow_local a b h n]; simp

theorem ax99_central_counterterm (a b : A) (n m : ℤ) : qarA10_comm (a-(n:A)) (b-(m:A)) = qarA10_comm a b := by
  apply comm_central_sub
  · exact sub_eq_zero.mpr (Int.cast_commute n b).eq
  · exact sub_eq_zero.mpr (Int.cast_commute m a).eq.symm
  · exact sub_eq_zero.mpr (Int.cast_commute n (m : A)).eq

theorem ax99_ccr_quadratic (q p : A) (h : qarA10_comm q p=1) : qarA10_comm (q*q) p=q+q := by
  rw [comm_mul_left,h]; simp

theorem ax99_ccr_momentum (q p : A) (h : qarA10_comm q p=1) : qarA10_comm q (p*p)=p+p := by
  rw [comm_mul_right,h]; simp

theorem ax99_ccr_dilation_position (q p : A) (h : qarA10_comm q p=1) : qarA10_comm (q*p+p*q) q= -(q+q) := by
  have h' : qarA10_comm p q = -1 := by rw [comm_swap p q,h]
  simp only [comm_add_left,comm_mul_left,comm_self,h']
  noncomm_ring

theorem ax99_ccr_dilation_momentum (q p : A) (h : qarA10_comm q p=1) : qarA10_comm (q*p+p*q) p=p+p := by
  simp only [comm_add_left,comm_mul_left,comm_self,h]
  noncomm_ring

theorem ax99_ccr_square_square (q p : A) (h : qarA10_comm q p=1) : qarA10_comm (q*q) (p*p)=2*(q*p+p*q) := by
  rw [boson_square q p (by rw [h]; simp) (by rw [h]; simp),h,mul_one]

theorem ax99_car_nilpotent (q : A) (h : qarA10_anti q q=0) (h2 : ∀ x : A, x+x=0 → x=0) : q*q=0 := by
  exact h2 _ h

theorem ax99_car_even_odd_local (a b c : A) (hac : qarA10_anti a c=0) (hbc : qarA10_anti b c=0) : qarA10_comm (a*b) c=0 := by
  rw [car_linear,hac,hbc]; simp

theorem ax99_car_even_pair_local (a b c d e : A)
    (ha : qarA10_anti a e=0) (hb : qarA10_anti b e=0) (hc : qarA10_anti c e=0) (hd : qarA10_anti d e=0) :
    qarA10_comm (a*b+c*d) e=0 := by
  rw [comm_add_left,ax99_car_even_odd_local a b e ha hb,ax99_car_even_odd_local c d e hc hd]; simp

end Quadratic

section Wick
-- Finite-rank contractions. Analytic products of singular distributions are
-- not inferred from these identities.
theorem ax99_boson_cross_add_left (a b c d e f : ℂ) :
    qarA10_bosonCross (a+e) (b+f) c d=qarA10_bosonCross a b c d+qarA10_bosonCross e f c d := by unfold qarA10_bosonCross; ring

theorem ax99_boson_cross_add_right (a b c d e f : ℂ) :
    qarA10_bosonCross a b (c+e) (d+f)=qarA10_bosonCross a b c d+qarA10_bosonCross a b e f := by unfold qarA10_bosonCross; ring

theorem ax99_fermion_cross_add_left (a b c d e f : ℂ) :
    qarA10_fermionCross (a+e) (b+f) c d=qarA10_fermionCross a b c d+qarA10_fermionCross e f c d := by unfold qarA10_fermionCross; ring

theorem ax99_fermion_cross_add_right (a b c d e f : ℂ) :
    qarA10_fermionCross a b (c+e) (d+f)=qarA10_fermionCross a b c d+qarA10_fermionCross a b e f := by unfold qarA10_fermionCross; ring

theorem ax99_boson_cross_transpose (a b c d : ℂ) : qarA10_bosonCross a b c d=qarA10_bosonCross a c b d := by unfold qarA10_bosonCross; ring

theorem ax99_fermion_cross_transpose (a b c d : ℂ) : qarA10_fermionCross a b c d=qarA10_fermionCross a c b d := by unfold qarA10_fermionCross; ring

theorem ax99_fermion_rankone_zero (a b c d : ℂ) : qarA10_fermionCross (a*c) (a*d) (b*c) (b*d)=0 := by unfold qarA10_fermionCross; ring

theorem ax99_boson_rankone (a b c d : ℂ) : qarA10_bosonCross (a*c) (a*d) (b*c) (b*d)=2*a*b*c*d := by unfold qarA10_bosonCross; ring

theorem ax99_wick_commutator_decompose (a b c d A B C D : ℂ) :
    qarA10_bosonCross a b c d-qarA10_bosonCross A B C D =
      (a-A)*d+A*(d-D)+(b-B)*c+B*(c-C) := by unfold qarA10_bosonCross; ring

theorem ax99_car_commutator_decompose (a b c d A B C D : ℂ) :
    qarA10_fermionCross a b c d-qarA10_fermionCross A B C D =
      -(a-A)*d-A*(d-D)+(b-B)*c+B*(c-C) := by unfold qarA10_fermionCross; ring

theorem ax99_wick_conformal_weight (w z a b : ℂ) :
    2*(a*b*w)^2-2*(a*b*z)^2=(a*b)^2*(2*w^2-2*z^2) := by ring

theorem ax99_wick_conformal_nonzero (w z a b : ℂ) (ha : a≠0) (hb : b≠0) (h : 2*w^2-2*z^2≠0) :
    2*(a*b*w)^2-2*(a*b*z)^2≠0 := by
  rw [ax99_wick_conformal_weight]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ha hb)) h

-- Real symmetric and imaginary antisymmetric parts of a scalar two-point value.
theorem ax99_wick_real_imag (u v : ℝ) :
    2*((u:ℂ)+Complex.I*(v:ℂ))^2-2*((u:ℂ)-Complex.I*(v:ℂ))^2=8*Complex.I*(u:ℂ)*(v:ℂ) := by ring

theorem ax99_wick_retarded_real (u v : ℝ) :
    -Complex.I*(2*((u:ℂ)+Complex.I*(v:ℂ))^2-2*((u:ℂ)-Complex.I*(v:ℂ))^2)=8*(u:ℂ)*(v:ℂ) := by
  rw [ax99_wick_real_imag]
  linear_combination (-8*(u:ℂ)*(v:ℂ))*Complex.I_sq

end Wick

end
end EBPQuantumA10
/-! A10: strip all numerator terms above the denominator degree, modulo
parameter-dependent energy translations. No claim about the remaining proper
rational part is made. -/
section RationalDescentA10
open Set Polynomial

theorem qar_a10_rational_truncate (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℝ)
    (hc : ∀ t, a (d+1) t=a (d+1) 0) :
    qarA9RealRational a (d+1) Q x =
      fun t => qarA9RealRational a d Q x t + (Q.eval x)⁻¹*(x^(d+1)*a (d+1) 0) := by
  funext t
  simp only [qarA9RealRational, qarA6RealProfile, hc t, mul_add]

theorem qar_a10_rational_truncate_tail (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℝ)
    (hc : ∀ t, a (d+1) t=a (d+1) 0)
    (h : qarA6Tail (qarA9RealRational a (d+1) Q x)) :
    qarA6Tail (qarA9RealRational a d Q x) := by
  rw [qar_a10_rational_truncate a d Q x hc] at h
  exact (qar_a6_tail_shift_iff _ _).mp h

theorem qar_a10_rational_high_coefficients (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6Tail (qarA9RealRational a d Q x)) :
    ∀ k, Q.natDegree<k → (Q.map Complex.ofRealHom).natDegree<k → k≤d → ∀ t, a k t=a k 0 := by
  induction d with
  | zero => intro k hk hkc hkd; omega
  | succ d ih =>
    intro k hk hkc hkd t
    have htop := qar_a9_rational_tail_rigidity a (d+1) Q (by omega) (by omega) S hS h
    by_cases he : k=d+1
    · subst k; exact htop t
    · have hlow : ∀ x∈S, Q.eval x≠0 ∧ qarA6Tail (qarA9RealRational a d Q x) := by
        intro x hx
        exact ⟨(h x hx).1, qar_a10_rational_truncate_tail a d Q x htop (h x hx).2⟩
      exact ih hlow k hk hkc (by omega) t

theorem qar_a10_rational_high_actual (a : ℕ → ℝ → ℝ) (d : ℕ) (Q : Polynomial ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, Q.eval x≠0 ∧ qarA6AnyPeriod (qarA9RealRational a d Q x)) :
    ∀ k, Q.natDegree<k → (Q.map Complex.ofRealHom).natDegree<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a10_rational_high_coefficients a d Q S hS (fun x hx => ⟨(h x hx).1, ⟨0, by simpa using (h x hx).2⟩⟩)

end RationalDescentA10

/-! A10: time sampling before minimization. These inequalities apply to
positive definite two-by-two integrated observables, not an asserted
continuum stress tensor. -/
section SampledEnergyA10
open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable def qarA10IntegratedObservable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (K : X → ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (∫ x in S, (K x).1 ∂μ, ∫ x in S, (K x).2.1 ∂μ, ∫ x in S, (K x).2.2 ∂μ)

theorem qar_a10_integrated_pair {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (K : X → ℝ × ℝ × ℝ) (C : ℝ × ℝ × ℝ)
    (h1 : IntegrableOn (fun x => (K x).1) S μ)
    (h2 : IntegrableOn (fun x => (K x).2.1) S μ)
    (h3 : IntegrableOn (fun x => (K x).2.2) S μ) :
    (∫ x in S, qarA9Pair (K x) C ∂μ)=qarA9Pair (qarA10IntegratedObservable μ S K) C := by
  have ha := h1.mul_const C.1
  have hb := (h2.const_mul 2).mul_const C.2.1
  have hc := h3.mul_const C.2.2
  unfold qarA9Pair qarA10IntegratedObservable
  dsimp only
  have hab : Integrable (fun x => (K x).1 * C.1 + 2 * (K x).2.1 * C.2.1) (μ.restrict S) := ha.add hb
  have hsum := MeasureTheory.integral_add hab hc
  have hsum₂ := MeasureTheory.integral_add ha hb
  rw [hsum, hsum₂]
  simp only [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

theorem qar_a10_integrated_uncertainty_floor {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (K : X → ℝ × ℝ × ℝ) (C : ℝ × ℝ × ℝ)
    (h1 : IntegrableOn (fun x => (K x).1) S μ)
    (h2 : IntegrableOn (fun x => (K x).2.1) S μ)
    (h3 : IntegrableOn (fun x => (K x).2.2) S μ)
    (hK : qarA8Positive (qarA10IntegratedObservable μ S K))
    (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    Real.sqrt (qarA8Det (qarA10IntegratedObservable μ S K)) ≤ ∫ x in S, qarA9Pair (K x) C ∂μ := by
  rw [qar_a10_integrated_pair μ S K C h1 h2 h3]
  exact qar_a9_pair_uncertainty_floor _ _ hK hC hu

noncomputable def qarA10OptimalCovariance (K : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  qarA9GroundCovariance (-K.2.1/K.2.2) (qarA8Det K/K.2.2^2)

theorem qar_a10_optimal_positive (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    qarA8Positive (qarA10OptimalCovariance K) := by
  unfold qarA10OptimalCovariance
  exact qar_a9_ground_positive _ _ (div_pos hK.2 (sq_pos_of_ne_zero (SAP.positive_second hK).ne'))

theorem qar_a10_optimal_det (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    qarA8Det (qarA10OptimalCovariance K)=1/4 := by
  unfold qarA10OptimalCovariance
  exact qar_a9_ground_det _ _ (div_pos hK.2 (sq_pos_of_ne_zero (SAP.positive_second hK).ne'))

theorem qar_a10_optimal_attainment (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    qarA9Pair K (qarA10OptimalCovariance K)=Real.sqrt (qarA8Det K) := by
  have hw : 0<K.2.2 := SAP.positive_second hK
  have he : 0<qarA8Det K/K.2.2^2 := div_pos hK.2 (sq_pos_of_ne_zero hw.ne')
  rw [qar_a9_pair_shear K _ hw.ne']
  unfold qarA10OptimalCovariance
  rw [qar_a9_ground_numerator _ _ he]
  have hd : 0 ≤ qarA8Det K := hK.2.le
  rw [Real.sqrt_div hd, Real.sqrt_sq_eq_abs, abs_of_pos hw]
  field_simp [hw.ne']

theorem qar_a10_integrated_attainment {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (K : X → ℝ × ℝ × ℝ)
    (h1 : IntegrableOn (fun x => (K x).1) S μ)
    (h2 : IntegrableOn (fun x => (K x).2.1) S μ)
    (h3 : IntegrableOn (fun x => (K x).2.2) S μ)
    (hK : qarA8Positive (qarA10IntegratedObservable μ S K)) :
    ∃ C : ℝ × ℝ × ℝ, qarA8Positive C ∧ qarA8Det C=1/4 ∧
      (∫ x in S, qarA9Pair (K x) C ∂μ)=Real.sqrt (qarA8Det (qarA10IntegratedObservable μ S K)) := by
  refine ⟨qarA10OptimalCovariance _, qar_a10_optimal_positive _ hK, qar_a10_optimal_det _ hK, ?_⟩
  rw [qar_a10_integrated_pair μ S K _ h1 h2 h3]
  exact qar_a10_optimal_attainment _ hK

end SampledEnergyA10


/-! A11 transfer from EBP AK, AX79, AX94, AX96, AX97 and AX100.
Actual radial FLRW shooting, coordinate Hessians, eikonal and transport.
A global normal neighbourhood and general Hadamard identification are not claimed. -/
section EBPGeometryA11
open MeasureTheory Set Filter Topology
open scoped Topology SchwartzMap ENNReal BigOperators FourierTransform
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 2000000
noncomputable section
theorem ak_clock_global_inverse (F g : ℝ → ℝ) (lowerBound : ℝ) (hm : 0 < lowerBound)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ∀ x, lowerBound ≤ g x) (h0 : F 0=0) :
    ∃ θ : ℝ → ℝ, (∀ t, F (θ t)=t) ∧ (∀ x, θ (F x)=x) ∧ StrictMono θ ∧
      (∀ t, HasDerivAt θ ((g (θ t))⁻¹) t) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact lt_of_lt_of_le hm (hg x))
  have hlin : Monotone (fun x => F x-lowerBound*x) := by
    have hd (x : ℝ) : HasDerivAt (fun t => F t-lowerBound*t) (g x-lowerBound) x :=
      ((hF x).sub ((hasDerivAt_id x).const_mul lowerBound)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (hg x))
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hsurj : Function.Surjective F := by
    intro y
    let R := |y|/lowerBound+1
    have hR : 0<R := by dsimp [R]; positivity
    have hRm : lowerBound*R=|y|+lowerBound := by
      dsimp [R]
      calc
        lowerBound * (|y| / lowerBound + 1) = (|y| / lowerBound) * lowerBound + lowerBound := by ring
        _ = |y| + lowerBound := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
    have hhi := hlin (show (0:ℝ)≤R from hR.le)
    have hlo := hlin (show -R≤(0:ℝ) by linarith)
    dsimp only at hhi hlo
    rw [h0] at hhi hlo
    have hy : y ∈ Set.Icc (F (-R)) (F R) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R≤R by linarith) hcont.continuousOn hy
    exact ⟨x,hx⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective F ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  let θ : ℝ → ℝ := e.symm
  have hright (t : ℝ) : F (θ t)=t := e.apply_symm_apply t
  have hleft (x : ℝ) : θ (F x)=x := e.symm_apply_apply x
  have hc : Continuous θ := e.symm.continuous
  refine ⟨θ,hright,hleft,e.symm.strictMono,?_⟩
  intro t
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (hF (θ t))
    (ne_of_gt (lt_of_lt_of_le hm (hg (θ t)))) (Eventually.of_forall hright)

theorem ax79_local_split_path (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (K : avPairSpace → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (x : avSpaceTime)
    (p : ℝ → avPairSpace) (t : ℝ) (hp : Tendsto p (𝓝 t) (𝓝 (ax46Diagonal x))) :
    Tendsto (fun s => ∑ i ∈ Finset.range N, c i x * ax79SmoothJet (vs i) K (p s))
      (𝓝 t) (𝓝 (ax79LocalSplit N c vs K x)) :=
  (ax79_local_split_limit N c vs K hK x).comp hp

noncomputable def radialEnergy (a : ℝ → ℝ) (eta v w : ℝ → ℝ) (l : ℝ) : ℝ :=
  (a (eta l))^2*(-(v l)^2+(w l)^2)
noncomputable def radialMomentum (a : ℝ → ℝ) (eta w : ℝ → ℝ) (l : ℝ) : ℝ :=
  (a (eta l))^2*w l

noncomputable def branchQ (a E p : ℝ) : ℝ := Real.sqrt (p^2-E*a^2)
noncomputable def branchV (a E p : ℝ) : ℝ := branchQ a E p/a^2
noncomputable def branchW (a p : ℝ) : ℝ := p/a^2

theorem ax96_q_sq (a E p : ℝ) (h : 0 ≤ p^2-E*a^2) :
    branchQ a E p ^ 2 = p^2-E*a^2 := Real.sq_sqrt h

theorem ax96_q_pos (a E p : ℝ) (h : 0 < p^2-E*a^2) :
    0 < branchQ a E p := Real.sqrt_pos.2 h

theorem ax96_energy (a E p : ℝ) (ha : a ≠ 0) (h : 0 ≤ p^2-E*a^2) :
    a^2*(-branchV a E p ^ 2+branchW a p ^ 2)=E := by
  unfold branchV branchW
  field_simp [ha]
  rw [ax96_q_sq a E p h]
  ring

theorem ax96_momentum (a p : ℝ) (ha : a ≠ 0) : a^2*branchW a p=p := by
  unfold branchW
  field_simp [ha]

theorem ax96_velocity_pos (a E p : ℝ) (ha : a ≠ 0) (h : 0 < p^2-E*a^2) :
    0 < branchV a E p := div_pos (ax96_q_pos a E p h) (sq_pos_of_ne_zero ha)

theorem ax96_q_derivative (a : ℝ → ℝ) (E p t d : ℝ)
    (h : 0 < p^2-E*(a t)^2) (hd : HasDerivAt a d t) :
    HasDerivAt (fun s => branchQ (a s) E p) (-E*a t*d/branchQ (a t) E p) t := by
  have hh := (hasDerivAt_const t (p^2)).sub ((hd.pow 2).const_mul E)
  have hs := hh.sqrt (ne_of_gt h)
  unfold branchQ
  apply hs.congr_deriv
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
  ring

theorem ax96_w_derivative (a : ℝ → ℝ) (p t d : ℝ) (ha : a t ≠ 0)
    (hd : HasDerivAt a d t) :
    HasDerivAt (fun s => branchW (a s) p) (-2*d*p/(a t)^3) t := by
  unfold branchW
  apply ((hasDerivAt_const t p).div (hd.pow 2) (pow_ne_zero 2 ha)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [ha]
  ring

theorem ax96_v_derivative (a : ℝ → ℝ) (E p t d : ℝ) (ha : a t ≠ 0)
    (h : 0 < p^2-E*(a t)^2) (hd : HasDerivAt a d t) :
    HasDerivAt (fun s => branchV (a s) E p)
      ((-E*a t*d/branchQ (a t) E p)/(a t)^2-2*d*branchQ (a t) E p/(a t)^3) t := by
  unfold branchV
  apply ((ax96_q_derivative a E p t d h hd).div (hd.pow 2) (pow_ne_zero 2 ha)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [ha, ne_of_gt (ax96_q_pos (a t) E p h)]
  ring

theorem ax96_time_acceleration (a ap eta : ℝ → ℝ) (E p l : ℝ)
    (ha : a (eta l) ≠ 0) (h : 0 < p^2-E*(a (eta l))^2)
    (hd : HasDerivAt a (ap (eta l)) (eta l))
    (he : HasDerivAt eta (branchV (a (eta l)) E p) l) :
    HasDerivAt (fun s => branchV (a (eta s)) E p)
      (-(ap (eta l)/a (eta l))*(branchV (a (eta l)) E p ^ 2+branchW (a (eta l)) p ^ 2)) l := by
  have hh := (ax96_v_derivative a E p (eta l) (ap (eta l)) ha h hd).comp l he
  apply hh.congr_deriv
  unfold branchV branchW
  have hq := ne_of_gt (ax96_q_pos (a (eta l)) E p h)
  have hs : E * a (eta l)^2 + 2 * branchQ (a (eta l)) E p ^ 2 =
      branchQ (a (eta l)) E p ^ 2 + p^2 := by
    linarith [ax96_q_sq (a (eta l)) E p h.le]
  calc
    _ = -ap (eta l) * (E * a (eta l)^2 + 2 * branchQ (a (eta l)) E p ^ 2) /
        a (eta l)^5 := by
      field_simp [ha, hq]
      ring
    _ = -ap (eta l) * (branchQ (a (eta l)) E p ^ 2 + p^2) /
        a (eta l)^5 := by rw [hs]
    _ = _ := by
      field_simp [ha]

theorem ax96_space_acceleration (a ap eta : ℝ → ℝ) (E p l : ℝ)
    (ha : a (eta l) ≠ 0) (hd : HasDerivAt a (ap (eta l)) (eta l))
    (he : HasDerivAt eta (branchV (a (eta l)) E p) l) :
    HasDerivAt (fun s => branchW (a (eta s)) p)
      (-2*(ap (eta l)/a (eta l))*branchV (a (eta l)) E p*branchW (a (eta l)) p) l := by
  apply ((ax96_w_derivative a p (eta l) (ap (eta l)) ha hd).comp l he).congr_deriv
  unfold branchW
  field_simp [ha]

theorem ax96_inverse_time (L a eta : ℝ → ℝ) (E p l : ℝ)
    (ha : a (eta l) ≠ 0) (h : 0 < p^2-E*(a (eta l))^2)
    (hL : HasDerivAt L ((a (eta l))^2/branchQ (a (eta l)) E p) (eta l))
    (he : HasDerivAt eta (deriv eta l) l)
    (hi : (fun s => L (eta s)) =ᶠ[𝓝 l] fun s => s) :
    deriv eta l=branchV (a (eta l)) E p := by
  have hh := (hL.comp l he).congr_of_eventuallyEq hi.symm
  have hh' := hh.deriv.symm.trans (hasDerivAt_id l).deriv
  unfold branchV
  apply (eq_div_iff (pow_ne_zero 2 ha)).2
  field_simp [ne_of_gt (ax96_q_pos (a (eta l)) E p h)] at hh'
  nlinarith

theorem ax96_space_primitive (R a eta : ℝ → ℝ) (E p l : ℝ)
    (ha : a (eta l) ≠ 0) (h : 0 < p^2-E*(a (eta l))^2)
    (hR : HasDerivAt R (p/branchQ (a (eta l)) E p) (eta l))
    (he : HasDerivAt eta (branchV (a (eta l)) E p) l) :
    HasDerivAt (fun s => R (eta s)) (branchW (a (eta l)) p) l := by
  apply (hR.comp l he).congr_deriv
  unfold branchV branchW
  field_simp [ha, ne_of_gt (ax96_q_pos (a (eta l)) E p h)]

theorem ax96_branch_geodesic (a ap eta : ℝ → ℝ) (E p l : ℝ)
    (ha : a (eta l) ≠ 0) (h : 0 < p^2-E*(a (eta l))^2)
    (hd : HasDerivAt a (ap (eta l)) (eta l))
    (he : HasDerivAt eta (branchV (a (eta l)) E p) l) :
    radialEnergy a eta (fun s => branchV (a (eta s)) E p)
      (fun s => branchW (a (eta s)) p) l = E ∧
    radialMomentum a eta (fun s => branchW (a (eta s)) p) l = p ∧
    HasDerivAt (fun s => branchV (a (eta s)) E p)
      (-(ap (eta l)/a (eta l))*(branchV (a (eta l)) E p ^ 2+branchW (a (eta l)) p ^ 2)) l ∧
    HasDerivAt (fun s => branchW (a (eta s)) p)
      (-2*(ap (eta l)/a (eta l))*branchV (a (eta l)) E p*branchW (a (eta l)) p) l := by
  exact ⟨ax96_energy _ E p ha h.le, ax96_momentum _ p ha,
    ax96_time_acceleration a ap eta E p l ha h hd he,
    ax96_space_acceleration a ap eta E p l ha hd he⟩

noncomputable def branchSigma (L : ℝ → ℝ) (E x y : ℝ) : ℝ := E*(L y-L x)^2/2

theorem ax96_sigma_symm (L : ℝ → ℝ) (E x y : ℝ) :
    branchSigma L E x y=branchSigma L E y x := by
  unfold branchSigma
  ring

theorem ax96_sigma_diagonal (L : ℝ → ℝ) (E x : ℝ) : branchSigma L E x x=0 := by
  simp [branchSigma]

theorem ax96_sigma_null (L : ℝ → ℝ) (x y : ℝ) : branchSigma L 0 x y=0 := by
  simp [branchSigma]

-- Endpoint action identity, with momentum included. This is algebraic,
-- not a claim of differentiability of the boundary-value momentum map.
theorem ax96_endpoint_eikonal (a E p d : ℝ) (ha : a ≠ 0)
    (h : 0 ≤ p^2-E*a^2) :
    (-(d*branchQ a E p)^2+(d*p)^2)/a^2=E*d^2 := by
  field_simp [ha]
  ring_nf
  rw [ax96_q_sq a E p h]
  ring

theorem ax96_q_momentum_derivative (a E p : ℝ) (h : 0 < p^2-E*a^2) :
    HasDerivAt (fun z => branchQ a E z) (p/branchQ a E p) p := by
  have hd := ((hasDerivAt_id p).pow 2).sub (hasDerivAt_const p (E*a^2))
  unfold branchQ
  apply (hd.sqrt (ne_of_gt h)).congr_deriv
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
  ring

theorem ax96_radial_jacobian_integrand (a E p : ℝ) (h : 0 < p^2-E*a^2) :
    HasDerivAt (fun z => z/branchQ a E z) (-E*a^2/(branchQ a E p)^3) p := by
  have hq := ne_of_gt (ax96_q_pos a E p h)
  apply ((hasDerivAt_id p).div (ax96_q_momentum_derivative a E p h) hq).congr_deriv
  simp only [id_eq]
  field_simp [hq]
  nlinarith [ax96_q_sq a E p h.le]


section Clock

noncomputable def primitive (g : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ t in x..y, g t

theorem ax97_primitive_derivative (g : ℝ → ℝ) (hg : Continuous g) (x y : ℝ) :
    HasDerivAt (primitive g x) (g y) y :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable (μ := volume) x y)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivAt

theorem ax97_primitive_continuous (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
    Continuous (primitive g x) :=
  continuous_iff_continuousAt.mpr (fun y => (ax97_primitive_derivative g hg x y).continuousAt)

theorem ax97_primitive_diagonal (g : ℝ → ℝ) (x : ℝ) : primitive g x x = 0 := by
  simp [primitive]

theorem ax97_primitive_add (g : ℝ → ℝ) (hg : Continuous g) (x y z : ℝ) :
    primitive g x y + primitive g y z = primitive g x z :=
  intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable x y) (hg.intervalIntegrable y z)

theorem ax97_primitive_difference (g : ℝ → ℝ) (hg : Continuous g) (x y z : ℝ) :
    primitive g x z - primitive g x y = primitive g y z := by
  linarith only [ax97_primitive_add g hg x y z]

theorem ax97_primitive_positive (g : ℝ → ℝ) (hg : Continuous g) (x y : ℝ) (hxy : x<y)
    (hp : ∀ t ∈ Icc x y, 0<g t) : 0 < primitive g x y := by
  unfold primitive
  exact intervalIntegral.integral_pos hxy hg.continuousOn
    (fun t ht => (hp t ⟨ht.1.le,ht.2⟩).le) ⟨x,⟨le_rfl,hxy.le⟩,hp x ⟨le_rfl,hxy.le⟩⟩

-- Use the already audited global clock theorem, not an assumed inverse.
theorem ax97_primitive_inverse (g : ℝ → ℝ) (hg : Continuous g) (c x : ℝ)
    (hc : 0<c) (hb : ∀ t, c≤g t) :
    ∃ eta : ℝ → ℝ, eta 0=x ∧ StrictMono eta ∧
      (∀ l, primitive g x (eta l)=l) ∧ (∀ t, eta (primitive g x t)=t) ∧
      (∀ l, HasDerivAt eta ((g (eta l))⁻¹) l) := by
  obtain ⟨theta,hr,hl,hm,hd⟩ := ak_clock_global_inverse (primitive g 0) g c hc
    (ax97_primitive_derivative g hg 0) hb (ax97_primitive_diagonal g 0)
  let eta : ℝ → ℝ := fun l => theta (l+primitive g 0 x)
  have hright (l : ℝ) : primitive g x (eta l)=l := by
    have h := ax97_primitive_difference g hg 0 x (eta l)
    have h' : primitive g 0 (eta l)=l+primitive g 0 x := hr _
    linarith only [h,h']
  have hleft (t : ℝ) : eta (primitive g x t)=t := by
    change theta (primitive g x t+primitive g 0 x)=t
    rw [show primitive g x t+primitive g 0 x=primitive g 0 t by
      linarith only [ax97_primitive_add g hg 0 x t]]
    exact hl t
  refine ⟨eta,?_,?_,hright,hleft,?_⟩
  · simpa only [ax97_primitive_diagonal] using hleft x
  · intro l m hlm
    exact hm (by linarith : l+primitive g 0 x < m+primitive g 0 x)
  · intro l
    have h := (hd (l+primitive g 0 x)).comp l ((hasDerivAt_id l).add_const (primitive g 0 x))
    simpa only [id_eq,mul_one,Function.comp_def] using h

noncomputable def clippedQ (a : ℝ → ℝ) (E p d t : ℝ) : ℝ := max d (branchQ (a t) E p)
noncomputable def clippedClock (a : ℝ → ℝ) (E p d c t : ℝ) : ℝ :=
  max c ((a t)^2/clippedQ a E p d t)
noncomputable def clippedSpace (a : ℝ → ℝ) (E p d t : ℝ) : ℝ := p/clippedQ a E p d t

theorem ax97_branchQ_continuous (a : ℝ → ℝ) (ha : Continuous a) (E p : ℝ) :
    Continuous (fun t => branchQ (a t) E p) := by
  unfold branchQ
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (ha.pow 2)))

theorem ax97_clippedQ_continuous (a : ℝ → ℝ) (ha : Continuous a) (E p d : ℝ) :
    Continuous (clippedQ a E p d) :=
  continuous_const.max (ax97_branchQ_continuous a ha E p)

theorem ax97_clippedQ_pos (a : ℝ → ℝ) (E p d t : ℝ) (hd : 0<d) :
    0<clippedQ a E p d t := lt_of_lt_of_le hd (le_max_left _ _)

theorem ax97_clippedClock_continuous (a : ℝ → ℝ) (ha : Continuous a) (E p d c : ℝ) (hd : 0<d) :
    Continuous (clippedClock a E p d c) := by
  unfold clippedClock
  exact continuous_const.max ((ha.pow 2).div (ax97_clippedQ_continuous a ha E p d)
    (fun t => ne_of_gt (ax97_clippedQ_pos a E p d t hd)))

theorem ax97_clippedSpace_continuous (a : ℝ → ℝ) (ha : Continuous a) (E p d : ℝ) (hd : 0<d) :
    Continuous (clippedSpace a E p d) := by
  unfold clippedSpace
  exact continuous_const.div (ax97_clippedQ_continuous a ha E p d)
    (fun t => ne_of_gt (ax97_clippedQ_pos a E p d t hd))

theorem ax97_clippedClock_exact (a : ℝ → ℝ) (E p d c t : ℝ)
    (hq : d≤branchQ (a t) E p) (hc : c≤(a t)^2/branchQ (a t) E p) :
    clippedClock a E p d c t=(a t)^2/branchQ (a t) E p := by
  unfold clippedClock clippedQ
  rw [max_eq_right hq,max_eq_right hc]

theorem ax97_clippedSpace_exact (a : ℝ → ℝ) (E p d t : ℝ) (hq : d≤branchQ (a t) E p) :
    clippedSpace a E p d t=p/branchQ (a t) E p := by
  unfold clippedSpace clippedQ
  rw [max_eq_right hq]

-- Actual local solution, not merely a differential identity on a given curve.
-- The global clipped extension has no physical significance outside U.
structure LocalRadialGeodesic (a ap : ℝ → ℝ) (E p t0 : ℝ) where
  eta : ℝ → ℝ
  rho : ℝ → ℝ
  radius : ℝ
  radius_pos : 0<radius
  eta_zero : eta 0=t0
  rho_zero : rho 0=0
  monotone_time : StrictMono eta
  regular : ∀ l∈Ioo (-radius) radius, a (eta l)≠0 ∧ 0<p^2-E*(a (eta l))^2
  time_first : ∀ l∈Ioo (-radius) radius, HasDerivAt eta (branchV (a (eta l)) E p) l
  space_first : ∀ l∈Ioo (-radius) radius, HasDerivAt rho (branchW (a (eta l)) p) l
  time_second : ∀ l∈Ioo (-radius) radius,
    HasDerivAt (deriv eta) (-(ap (eta l)/a (eta l))*
      (branchV (a (eta l)) E p ^ 2+branchW (a (eta l)) p ^ 2)) l
  space_second : ∀ l∈Ioo (-radius) radius,
    HasDerivAt (deriv rho) (-2*(ap (eta l)/a (eta l))*branchV (a (eta l)) E p*branchW (a (eta l)) p) l

set_option maxHeartbeats 4000000 in
theorem ax97_local_geodesic_exists (a ap : ℝ → ℝ) (E p t0 : ℝ)
    (ha : Continuous a) (had : ∀ t, HasDerivAt a (ap t) t)
    (ha0 : a t0≠0) (h0 : 0<p^2-E*(a t0)^2) : Nonempty (LocalRadialGeodesic a ap E p t0) := by
  let Q : ℝ → ℝ := fun t => branchQ (a t) E p
  have hQ : Continuous Q := ax97_branchQ_continuous a ha E p
  have hQ0 : 0<Q t0 := ax96_q_pos _ E p h0
  let d := Q t0/2
  have hd : 0<d := by dsimp [d]; positivity
  let c := (a t0)^2/Q t0/2
  have hc : 0<c := by dsimp [c]; exact div_pos (div_pos (sq_pos_of_ne_zero ha0) hQ0) (by norm_num)
  let g := clippedClock a E p d c
  let r := clippedSpace a E p d
  have hg : Continuous g := ax97_clippedClock_continuous a ha E p d c hd
  have hr : Continuous r := ax97_clippedSpace_continuous a ha E p d hd
  obtain ⟨eta,he0,hem,_,_,hed⟩ := ax97_primitive_inverse g hg c t0 hc (fun _ => le_max_left _ _)
  let rho : ℝ → ℝ := fun l => primitive r t0 (eta l)
  have hec : Continuous eta := continuous_iff_continuousAt.mpr (fun l => (hed l).continuousAt)
  have hqne : Q t0≠0 := ne_of_gt hQ0
  have hfrac : ContinuousAt (fun t => (a t)^2/Q t) t0 := (ha.continuousAt.pow 2).div hQ.continuousAt hqne
  have hrad : Continuous (fun t => p^2-E*(a t)^2) := continuous_const.sub (continuous_const.mul (ha.pow 2))
  have hnear : ∀ᶠ t in 𝓝 t0, a t≠0 ∧ 0<p^2-E*(a t)^2 ∧ d<Q t ∧ c<(a t)^2/Q t := by
    have hdl : d<Q t0 := by dsimp [d]; linarith
    have hcl : c<(a t0)^2/Q t0 := by dsimp [c]; linarith [div_pos (sq_pos_of_ne_zero ha0) hQ0]
    filter_upwards [ha.continuousAt.eventually_ne ha0,
      continuousAt_const.eventually_lt hrad.continuousAt h0,
      continuousAt_const.eventually_lt hQ.continuousAt hdl,
      continuousAt_const.eventually_lt hfrac hcl] with t ht1 ht2 ht3 ht4
    exact ⟨ht1,ht2,ht3,ht4⟩
  have hen : Tendsto eta (𝓝 0) (𝓝 t0) := by rw [← he0]; exact hec.continuousAt
  have hnear' := hen.eventually hnear
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hnear'
  have hreg (l : ℝ) (hl : l∈Ioo (-eps) eps) :
      a (eta l)≠0 ∧ 0<p^2-E*(a (eta l))^2 ∧ d<Q (eta l) ∧ c<(a (eta l))^2/Q (eta l) := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hl
  have htime (l : ℝ) (hl : l∈Ioo (-eps) eps) : HasDerivAt eta (branchV (a (eta l)) E p) l := by
    obtain ⟨han,hpos,hqd,hcl⟩ := hreg l hl
    apply (hed l).congr_deriv
    change (clippedClock a E p d c (eta l))⁻¹=branchV (a (eta l)) E p
    rw [ax97_clippedClock_exact a E p d c (eta l) hqd.le hcl.le]
    unfold branchV
    rw [inv_div]
  have hspace (l : ℝ) (hl : l∈Ioo (-eps) eps) : HasDerivAt rho (branchW (a (eta l)) p) l := by
    obtain ⟨han,hpos,hqd,_⟩ := hreg l hl
    have h := (ax97_primitive_derivative r hr t0 (eta l)).comp l (htime l hl)
    apply h.congr_deriv
    change clippedSpace a E p d (eta l)*branchV (a (eta l)) E p=branchW (a (eta l)) p
    rw [ax97_clippedSpace_exact a E p d (eta l) hqd.le]
    unfold branchV branchW
    field_simp [han,ne_of_gt (ax96_q_pos _ E p hpos)]
  refine ⟨⟨eta,rho,eps,heps,he0,?_,hem,?_,htime,hspace,?_,?_⟩⟩
  · simp [rho,he0,ax97_primitive_diagonal]
  · intro l hl
    exact ⟨(hreg l hl).1,(hreg l hl).2.1⟩
  · intro l hl
    have h := ax96_time_acceleration a ap eta E p l (hreg l hl).1 (hreg l hl).2.1
      (had (eta l)) (htime l hl)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hl] with s hs
    exact (htime s hs).deriv
  · intro l hl
    have h := ax96_space_acceleration a ap eta E p l (hreg l hl).1 (had (eta l)) (htime l hl)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hl] with s hs
    exact (hspace s hs).deriv

theorem ax97_local_geodesic_energy {a ap : ℝ → ℝ} {E p t0 : ℝ}
    (G : LocalRadialGeodesic a ap E p t0) (l : ℝ) (hl : l∈Ioo (-G.radius) G.radius) :
    (a (G.eta l))^2*(-(deriv G.eta l)^2+(deriv G.rho l)^2)=E := by
  rw [(G.time_first l hl).deriv,(G.space_first l hl).deriv]
  exact ax96_energy _ E p (G.regular l hl).1 (G.regular l hl).2.le

theorem ax97_local_geodesic_momentum {a ap : ℝ → ℝ} {E p t0 : ℝ}
    (G : LocalRadialGeodesic a ap E p t0) (l : ℝ) (hl : l∈Ioo (-G.radius) G.radius) :
    (a (G.eta l))^2*deriv G.rho l=p := by
  rw [(G.space_first l hl).deriv]
  exact ax96_momentum _ p (G.regular l hl).1

-- Uniqueness of the clock equation on an arbitrary connected interval,
-- whenever the actual branch rate is positive there.
theorem ax97_clock_uniqueness (g eta theta : ℝ → ℝ) (hg : Continuous g)
    (hp : ∀ t, 0<g t) (U : Set ℝ) (ho : IsOpen U) (hc : IsPreconnected U)
    (he : ∀ l∈U, HasDerivAt eta ((g (eta l))⁻¹) l)
    (ht : ∀ l∈U, HasDerivAt theta ((g (theta l))⁻¹) l)
    (l0 l : ℝ) (hl0 : l0∈U) (hl : l∈U) (h0 : eta l0=theta l0) : eta l=theta l := by
  let F := primitive g 0
  have hF (t : ℝ) := ax97_primitive_derivative g hg 0 t
  have hm : StrictMono F := strictMono_of_deriv_pos (fun t => by
    change 0<deriv (primitive g 0) t
    rw [(hF t).deriv]
    exact hp t)
  have hd (s : ℝ) (hs : s∈U) : HasDerivAt (fun q => F (eta q)-F (theta q)) 0 s := by
    apply (((hF (eta s)).comp s (he s hs)).sub ((hF (theta s)).comp s (ht s hs))).congr_deriv
    rw [mul_inv_cancel₀ (ne_of_gt (hp (eta s))),mul_inv_cancel₀ (ne_of_gt (hp (theta s))),sub_self]
  have heq := ho.is_const_of_deriv_eq_zero hc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) hl hl0
  apply hm.injective
  change F (eta l)-F (theta l)=F (eta l0)-F (theta l0) at heq
  rw [h0,sub_self] at heq
  exact sub_eq_zero.mp heq

end Clock

section Shooting

-- A positive auxiliary square root gives a globally continuous extension.
-- For fixed endpoints the proof of admissibility is a compact-interval bound.
noncomputable def safeQ (a : ℝ → ℝ) (e t : ℝ) : ℝ := Real.sqrt (max (1/4:ℝ) (1-e*(a t)^2))
noncomputable def energyRadius (M : ℝ) : ℝ := 1/(2*(M^2+1))

theorem ax97_energyRadius_pos (M : ℝ) : 0<energyRadius M := by
  unfold energyRadius
  positivity

theorem ax97_safeQ_pos (a : ℝ → ℝ) (e t : ℝ) : 0<safeQ a e t :=
  Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem ax97_safeQ_sq (a : ℝ → ℝ) (e t : ℝ) :
    safeQ a e t ^ 2=max (1/4:ℝ) (1-e*(a t)^2) :=
  Real.sq_sqrt (le_trans (by norm_num) (le_max_left _ _))

theorem ax97_safeQ_joint (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun z : ℝ × ℝ => safeQ a z.1 z.2) := by
  unfold safeQ
  exact Real.continuous_sqrt.comp (continuous_const.max
    (continuous_const.sub (continuous_fst.mul ((ha.comp continuous_snd).pow 2))))

theorem ax97_safeQ_continuous (a : ℝ → ℝ) (ha : Continuous a) (e : ℝ) : Continuous (safeQ a e) :=
  (ax97_safeQ_joint a ha).comp (continuous_const.prodMk continuous_id)

theorem ax97_safeQ_inv_joint (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun z : ℝ × ℝ => (safeQ a z.1 z.2)⁻¹) :=
  (ax97_safeQ_joint a ha).inv₀ (fun z => ne_of_gt (ax97_safeQ_pos a z.1 z.2))

theorem ax97_safeQ_inv_continuous (a : ℝ → ℝ) (ha : Continuous a) (e : ℝ) :
    Continuous (fun t => (safeQ a e t)⁻¹) :=
  (ax97_safeQ_inv_joint a ha).comp (continuous_const.prodMk continuous_id)

theorem ax97_admissible_radicand (v e M : ℝ) (hM : |v|≤M) (he : |e|<energyRadius M) :
    1/2≤1-e*v^2 := by
  have hm : 0≤M := le_trans (abs_nonneg _) hM
  have hv : v^2≤M^2 := by nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hM) (add_nonneg (abs_nonneg v) hm)]
  have he' : |e| * (2*(M^2+1)) < 1 := (lt_div_iff₀ (by positivity : 0<2*(M^2+1))).mp he
  have h1 : e*v^2 ≤ |e| * v^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have h2 : |e| * v^2 ≤ |e| * M^2 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  nlinarith only [he',h1,h2,abs_nonneg e]

theorem ax97_safeQ_exact (a : ℝ → ℝ) (e t M : ℝ) (hM : |a t|≤M) (he : |e|<energyRadius M) :
    safeQ a e t=branchQ (a t) e 1 := by
  have h := ax97_admissible_radicand (a t) e M hM he
  unfold safeQ branchQ
  rw [max_eq_right (show (1/4:ℝ)≤1-e*(a t)^2 by linarith)]
  norm_num

theorem ax97_safeQ_exact_sq (a : ℝ → ℝ) (e t M : ℝ) (hM : |a t|≤M) (he : |e|<energyRadius M) :
    safeQ a e t ^ 2=1-e*(a t)^2 := by
  rw [ax97_safeQ_sq,max_eq_right]
  linarith [ax97_admissible_radicand (a t) e M hM he]

theorem ax97_safeQ_zero_energy (a : ℝ → ℝ) (t : ℝ) : safeQ a 0 t=1 := by
  unfold safeQ
  norm_num

theorem ax97_scale_compact_bound (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) :
    ∃ M : ℝ, 0≤M ∧ ∀ t∈uIcc x y, |a t|≤M := by
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (f:=a) ha.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun t ht => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hM t ht : |a t|≤M).trans (le_max_left _ _)

-- Divided powers, with a polynomial (not a singular difference quotient)
-- on the entire parameter square. This gives all orders of actual energy
-- differentiation without differentiating through an unproved integral.
def powerDiff : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => x^n+y*powerDiff n x y

theorem ax97_powerDiff_identity (n : ℕ) (x y : ℝ) :
    x^n-y^n=(x-y)*powerDiff n x y := by
  induction n with
  | zero => simp [powerDiff]
  | succ n ih =>
    rw [powerDiff]
    calc
      x^(n+1)-y^(n+1)=(x-y)*x^n+y*(x^n-y^n) := by rw [pow_succ,pow_succ]; ring
      _ = _ := by rw [ih]; ring

theorem ax97_powerDiff_diag (n : ℕ) (x : ℝ) : powerDiff (n+1) x x=(n+1:ℕ)*x^n := by
  induction n with
  | zero => simp [powerDiff]
  | succ n ih =>
    rw [powerDiff,ih]
    push_cast
    rw [pow_succ]
    ring

theorem ax97_powerDiff_continuous (n : ℕ) : Continuous (fun z : ℝ × ℝ => powerDiff n z.1 z.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun z : ℝ × ℝ => z.1^n+z.2*powerDiff n z.1 z.2)
    exact (continuous_fst.pow n).add (continuous_snd.mul ih)

noncomputable def moment (a b : ℝ → ℝ) (n : ℕ) (x y e : ℝ) : ℝ :=
  ∫ t in x..y, b t*(safeQ a e t)⁻¹^n

noncomputable def momentDiff (a b : ℝ → ℝ) (n : ℕ) (e B t : ℝ) : ℝ :=
  b t*((a t)^2/(safeQ a B t*safeQ a e t*(safeQ a B t+safeQ a e t)))*
    powerDiff n (safeQ a B t)⁻¹ (safeQ a e t)⁻¹

noncomputable def momentSlope (a b : ℝ → ℝ) (n : ℕ) (x y e B : ℝ) : ℝ :=
  ∫ t in x..y, momentDiff a b n e B t

theorem ax97_moment_integrand_joint (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => b z.2*(safeQ a z.1 z.2)⁻¹^n) :=
  (hb.comp continuous_snd).mul ((ax97_safeQ_inv_joint a ha).pow n)

theorem ax97_moment_integrand_continuous (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) (e : ℝ) :
    Continuous (fun t => b t*(safeQ a e t)⁻¹^n) :=
  hb.mul ((ax97_safeQ_inv_continuous a ha e).pow n)

theorem ax97_moment_continuous (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) (x y : ℝ) :
    Continuous (moment a b n x y) := by
  unfold moment
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ x y
  exact ax97_moment_integrand_joint a b ha hb n

theorem ax97_momentDiff_joint (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) (e : ℝ) :
    Continuous (fun z : ℝ × ℝ => momentDiff a b n e z.1 z.2) := by
  have hB := ax97_safeQ_joint a ha
  have he : Continuous (fun z : ℝ × ℝ => safeQ a e z.2) := (ax97_safeQ_continuous a ha e).comp continuous_snd
  have hden : Continuous (fun z : ℝ × ℝ => safeQ a z.1 z.2*safeQ a e z.2*
      (safeQ a z.1 z.2+safeQ a e z.2)) := (hB.mul he).mul (hB.add he)
  have hn (z : ℝ × ℝ) : safeQ a z.1 z.2*safeQ a e z.2*(safeQ a z.1 z.2+safeQ a e z.2)≠0 :=
    ne_of_gt (mul_pos (mul_pos (ax97_safeQ_pos a z.1 z.2) (ax97_safeQ_pos a e z.2))
      (add_pos (ax97_safeQ_pos a z.1 z.2) (ax97_safeQ_pos a e z.2)))
  unfold momentDiff
  exact ((hb.comp continuous_snd).mul (((ha.comp continuous_snd).pow 2).div hden hn)).mul
    ((ax97_powerDiff_continuous n).comp ((ax97_safeQ_inv_joint a ha).prodMk
      ((ax97_safeQ_inv_continuous a ha e).comp continuous_snd)))

theorem ax97_momentDiff_continuous (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) (e B : ℝ) :
    Continuous (momentDiff a b n e B) :=
  (ax97_momentDiff_joint a b ha hb n e).comp (continuous_const.prodMk continuous_id)

theorem ax97_momentSlope_continuous (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) (x y e : ℝ) :
    Continuous (momentSlope a b n x y e) := by
  unfold momentSlope
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ x y
  exact ax97_momentDiff_joint a b ha hb n e

theorem ax97_inverseQ_difference (a : ℝ → ℝ) (e B t M : ℝ) (hm : |a t|≤M)
    (he : |e|<energyRadius M) (hB : |B|<energyRadius M) :
    (safeQ a B t)⁻¹-(safeQ a e t)⁻¹ =
      (B-e)*((a t)^2/(safeQ a B t*safeQ a e t*(safeQ a B t+safeQ a e t))) := by
  have hqB := ax97_safeQ_pos a B t
  have hqe := ax97_safeQ_pos a e t
  have hsum := ne_of_gt (add_pos hqB hqe)
  have hq : safeQ a e t-safeQ a B t=(B-e)*(a t)^2/(safeQ a B t+safeQ a e t) := by
    apply (eq_div_iff hsum).2
    nlinarith only [ax97_safeQ_exact_sq a e t M hm he,ax97_safeQ_exact_sq a B t M hm hB]
  calc
    _ = (safeQ a e t-safeQ a B t)/(safeQ a B t*safeQ a e t) := by
      field_simp [ne_of_gt hqB,ne_of_gt hqe]
    _ = _ := by rw [hq]; field_simp [ne_of_gt hqB,ne_of_gt hqe,hsum]

theorem ax97_moment_point_difference (a b : ℝ → ℝ) (n : ℕ) (e B t M : ℝ) (hm : |a t|≤M)
    (he : |e|<energyRadius M) (hB : |B|<energyRadius M) :
    b t*(safeQ a B t)⁻¹^n-b t*(safeQ a e t)⁻¹^n=(B-e)*momentDiff a b n e B t := by
  calc
    _ = b t*((safeQ a B t)⁻¹^n-(safeQ a e t)⁻¹^n) := by ring
    _ = _ := by
      rw [ax97_powerDiff_identity,ax97_inverseQ_difference a e B t M hm he hB]
      unfold momentDiff
      ring

theorem ax97_moment_difference (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (x y e B M : ℝ) (hm : ∀ t∈uIcc x y, |a t|≤M)
    (he : |e|<energyRadius M) (hB : |B|<energyRadius M) :
    moment a b n x y B-moment a b n x y e=(B-e)*momentSlope a b n x y e B := by
  unfold moment momentSlope
  rw [← intervalIntegral.integral_sub
    ((ax97_moment_integrand_continuous a b ha hb n B).intervalIntegrable x y)
    ((ax97_moment_integrand_continuous a b ha hb n e).intervalIntegrable x y),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact ax97_moment_point_difference a b n e B t M (hm t ht) he hB

theorem ax97_momentDiff_diag (a b : ℝ → ℝ) (n : ℕ) (e t : ℝ) :
    momentDiff a b (n+1) e e t=((n+1:ℕ):ℝ)/2*(b t*(a t)^2*(safeQ a e t)⁻¹^(n+3)) := by
  unfold momentDiff
  rw [ax97_powerDiff_diag]
  have hq : safeQ a e t≠0 := ne_of_gt (ax97_safeQ_pos a e t)
  rw [pow_add,inv_pow]
  field_simp [hq]
  ring

theorem ax97_momentSlope_diag (a b : ℝ → ℝ) (n : ℕ) (x y e : ℝ) :
    momentSlope a b (n+1) x y e e=((n+1:ℕ):ℝ)/2*moment a (fun t => b t*(a t)^2) (n+3) x y e := by
  unfold momentSlope moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  exact ax97_momentDiff_diag a b n e t

set_option maxHeartbeats 4000000 in
theorem ax97_moment_derivative (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (x y e M : ℝ) (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    HasDerivAt (moment a b (n+1) x y)
      (((n+1:ℕ):ℝ)/2*moment a (fun t => b t*(a t)^2) (n+3) x y e) e := by
  rw [← ax97_momentSlope_diag a b n x y e]
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (momentSlope a b (n+1) x y e) (𝓝[≠] e)
      (𝓝 (momentSlope a b (n+1) x y e e)) :=
    (ax97_momentSlope_continuous a b ha hb (n+1) x y e).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hnear : ∀ᶠ B in 𝓝 e, |B|<energyRadius M :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const he
  filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with B hne hB
  have hneq : B≠e := hne
  rw [slope_fun_def_field]
  change momentSlope a b (n+1) x y e B = (moment a b (n+1) x y B - moment a b (n+1) x y e)/(B-e)
  rw [ax97_moment_difference a b ha hb (n+1) x y e B M hm he hB]
  field_simp [sub_ne_zero.mpr hneq]

-- A genuine all-order smoothness result for the endpoint shooting integrals.
set_option maxHeartbeats 4000000 in
theorem ax97_moment_all_orders (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (N : ℕ) :
    ∀ (b : ℝ → ℝ), Continuous b → ∀ n : ℕ,
      ContDiffOn ℝ (N : WithTop ENat) (moment a b (n+1) x y) (Ioo (-energyRadius M) (energyRadius M)) := by
  induction N with
  | zero =>
    intro b hb n
    exact contDiffOn_zero.mpr (ax97_moment_continuous a b ha hb (n+1) x y).continuousOn
  | succ N ih =>
    intro b hb n
    have hd (e : ℝ) (he : e∈Ioo (-energyRadius M) (energyRadius M)) :=
      ax97_moment_derivative a b ha hb n x y e M hm (abs_lt.mpr he)
    have hder : ContDiffOn ℝ (N : WithTop ENat) (deriv (moment a b (n+1) x y))
        (Ioo (-energyRadius M) (energyRadius M)) := by
      have h := (contDiffOn_const (c:=(((n+1:ℕ):ℝ)/2))).mul
        (ih (fun t => b t*(a t)^2) (hb.mul (ha.pow 2)) (n+2))
      apply h.congr
      intro e he
      exact (hd e he).deriv
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun e he => (hd e he).differentiableAt.differentiableWithinAt,by simp,hder⟩

theorem ax97_moment_zero_energy (a b : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    moment a b n x y 0=primitive b x y := by
  unfold moment primitive
  simp only [ax97_safeQ_zero_energy,inv_one,one_pow,mul_one]

theorem ax97_moment_positive (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (x y e : ℝ) (hxy : x<y) (hpos : ∀ t∈Icc x y, 0<b t) :
    0 < moment a b n x y e := by
  apply ax97_primitive_positive _ (ax97_moment_integrand_continuous a b ha hb n e) x y hxy
  intro t ht
  exact mul_pos (hpos t ht) (pow_pos (inv_pos.mpr (ax97_safeQ_pos a e t)) n)

noncomputable def radialEndpoint (a : ℝ → ℝ) (x y e : ℝ) : ℝ := moment a (fun _ => 1) 1 x y e
noncomputable def affineLength (a : ℝ → ℝ) (x y e : ℝ) : ℝ := moment a (fun t => (a t)^2) 1 x y e
noncomputable def radialJac (a : ℝ → ℝ) (x y e : ℝ) : ℝ := moment a (fun t => (a t)^2) 3 x y e/2
noncomputable def affineJac (a : ℝ → ℝ) (x y e : ℝ) : ℝ := moment a (fun t => (a t)^4) 3 x y e/2
noncomputable def shootingSigma (a : ℝ → ℝ) (x y e : ℝ) : ℝ := e*(affineLength a x y e)^2/2

theorem ax97_radialEndpoint_derivative (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    HasDerivAt (radialEndpoint a x y) (radialJac a x y e) e := by
  have h := ax97_moment_derivative a (fun _ => 1) ha continuous_const 0 x y e M hm he
  change HasDerivAt (moment a (fun _ => 1) 1 x y) _ e
  have hf : (fun t : ℝ => (1:ℝ)*(a t)^2) = (fun t => (a t)^2) := by funext t; simp
  rw [hf] at h
  apply h.congr_deriv
  unfold radialJac
  push_cast
  ring

theorem ax97_affineLength_derivative (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    HasDerivAt (affineLength a x y) (affineJac a x y e) e := by
  have h := ax97_moment_derivative a (fun t => (a t)^2) ha (ha.pow 2) 0 x y e M hm he
  have hf : (fun t => (a t)^2*(a t)^2)=(fun t => (a t)^4) := by funext t; ring
  rw [hf] at h
  change HasDerivAt (moment a (fun t => (a t)^2) 1 x y) _ e
  apply h.congr_deriv
  unfold affineJac
  push_cast
  ring

theorem ax97_radialEndpoint_continuous (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) :
    Continuous (radialEndpoint a x y) := ax97_moment_continuous a _ ha continuous_const 1 x y

theorem ax97_radialJac_pos (a : ℝ → ℝ) (ha : Continuous a) (x y e : ℝ) (hxy : x<y)
    (hn : ∀ t∈Icc x y, a t≠0) : 0<radialJac a x y e :=
  div_pos (ax97_moment_positive a _ ha (ha.pow 2) 3 x y e hxy (fun t ht => sq_pos_of_ne_zero (hn t ht))) (by norm_num)

theorem ax97_affineLength_pos (a : ℝ → ℝ) (ha : Continuous a) (x y e : ℝ) (hxy : x<y)
    (hn : ∀ t∈Icc x y, a t≠0) : 0<affineLength a x y e :=
  ax97_moment_positive a _ ha (ha.pow 2) 1 x y e hxy (fun t ht => sq_pos_of_ne_zero (hn t ht))

theorem ax97_radialEndpoint_null (a : ℝ → ℝ) (x y : ℝ) : radialEndpoint a x y 0=y-x := by
  unfold radialEndpoint
  rw [ax97_moment_zero_energy]
  simp [primitive,intervalIntegral.integral_const]

theorem ax97_affineLength_null (a : ℝ → ℝ) (x y : ℝ) :
    affineLength a x y 0=primitive (fun t => (a t)^2) x y := ax97_moment_zero_energy a _ 1 x y

theorem ax97_radialJac_null (a : ℝ → ℝ) (x y : ℝ) : radialJac a x y 0=affineLength a x y 0/2 := by
  unfold radialJac affineLength
  rw [ax97_moment_zero_energy,ax97_moment_zero_energy]

theorem ax97_affineJac_null (a : ℝ → ℝ) (x y : ℝ) :
    affineJac a x y 0=primitive (fun t => (a t)^4) x y/2 := by
  unfold affineJac
  rw [ax97_moment_zero_energy]

theorem ax97_radialJac_identity (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    radialJac a x y e=affineLength a x y e/2+e*affineJac a x y e := by
  unfold radialJac affineLength affineJac moment
  have h1 := ax97_moment_integrand_continuous a (fun t => (a t)^2) ha (ha.pow 2) 1 e
  have h3 := ax97_moment_integrand_continuous a (fun t => (a t)^4) ha (ha.pow 4) 3 e
  have h3' := h3.const_mul e
  have hi : (∫ t in x..y, (a t)^2*(safeQ a e t)⁻¹^3)=
      (∫ t in x..y, (a t)^2*(safeQ a e t)⁻¹)+(∫ t in x..y, e*((a t)^4*(safeQ a e t)⁻¹^3)) := by
    have h1' : Continuous (fun t => (a t)^2*(safeQ a e t)⁻¹) := by simpa only [pow_one] using h1
    rw [← intervalIntegral.integral_add (h1'.intervalIntegrable x y) (h3'.intervalIntegrable x y)]
    apply intervalIntegral.integral_congr
    intro t ht
    have hq := ne_of_gt (ax97_safeQ_pos a e t)
    have hs := ax97_safeQ_exact_sq a e t M (hm t ht) he
    field_simp [hq]
    nlinarith only [congrArg (fun s : ℝ => (a t)^2*s) hs]
  rw [intervalIntegral.integral_const_mul] at hi
  simp only [pow_one]
  change (∫ t in x..y, (a t)^2*(safeQ a e t)⁻¹^3)/2 = (∫ t in x..y, (a t)^2*(safeQ a e t)⁻¹)/2+e*((∫ t in x..y, (a t)^4*(safeQ a e t)⁻¹^3)/2)
  linarith only [hi]

theorem ax97_shootingSigma_derivative (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    HasDerivAt (shootingSigma a x y) (affineLength a x y e*radialJac a x y e) e := by
  have h := ((hasDerivAt_id e).mul ((ax97_affineLength_derivative a ha x y e M hm he).pow 2)).div_const 2
  unfold shootingSigma
  apply h.congr_deriv
  simp only [id_eq,Pi.pow_apply]
  rw [ax97_radialJac_identity a ha x y e M hm he]
  ring

end Shooting


open scoped Topology SchwartzMap ENNReal

section Inversion

-- Local inverse on a smaller image interval, proved by the intermediate
-- value theorem and elementary neighbourhood estimates. No inverse is
-- postulated in the endpoint shooting problem.
theorem ax97_local_inverse (F D : ℝ → ℝ) (u v lo hi : ℝ)
    (hlo : lo∈Ioo u v) (hhi : hi∈Ioo u v) (hlh : lo<hi)
    (hF : Continuous F) (hm : StrictMonoOn F (Ioo u v))
    (hd : ∀ e∈Ioo u v, HasDerivAt F (D e) e) (hp : ∀ e∈Ioo u v, 0<D e) :
    ∃ G : ℝ → ℝ,
      (∀ r∈Ioo (F lo) (F hi), G r∈Ioo u v ∧ F (G r)=r) ∧
      StrictMonoOn G (Ioo (F lo) (F hi)) ∧
      (∀ r∈Ioo (F lo) (F hi), HasDerivAt G ((D (G r))⁻¹) r) := by
  classical
  let J := Ioo (F lo) (F hi)
  have hex (r : ℝ) (hr : r∈J) : ∃ e, e∈Ioo u v ∧ F e=r := by
    obtain ⟨e,he,heq⟩ := intermediate_value_Icc hlh.le hF.continuousOn ⟨hr.1.le,hr.2.le⟩
    exact ⟨e,⟨lt_of_lt_of_le hlo.1 he.1,lt_of_le_of_lt he.2 hhi.2⟩,heq⟩
  let G : ℝ → ℝ := fun r => if hr : r∈J then Classical.choose (hex r hr) else 0
  have hG (r : ℝ) (hr : r∈J) : G r∈Ioo u v ∧ F (G r)=r := by
    dsimp only [G]
    rw [dite_eq_left hr]
    exact Classical.choose_spec (hex r hr)
  have hmono : StrictMonoOn G J := by
    intro r hr s hs hrs
    by_contra hn
    have hge := le_of_not_gt hn
    rcases lt_or_eq_of_le hge with h | h
    · have hh := hm (hG s hs).1 (hG r hr).1 h
      rw [(hG s hs).2,(hG r hr).2] at hh
      exact (not_lt_of_ge hrs.le) hh
    · have hh := congrArg F h
      rw [(hG s hs).2,(hG r hr).2] at hh
      exact (ne_of_lt hrs) hh.symm
  have hGc (r : ℝ) (hr : r∈J) : ContinuousAt G r := by
    apply Metric.continuousAt_iff'.2
    intro eps heps
    have hmem := (hG r hr).1
    let d := min eps (min (G r-u) (v-G r))/2
    have hmin : 0 < min eps (min (G r-u) (v-G r)) :=
      lt_min heps (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
    have hd0 : 0<d := div_pos hmin (by norm_num)
    have hde : d<eps := by
      dsimp [d]
      linarith [min_le_left eps (min (G r-u) (v-G r))]
    have hdu : d<G r-u := by
      dsimp [d]
      have hh := (min_le_right eps (min (G r-u) (v-G r))).trans (min_le_left (G r-u) (v-G r))
      linarith
    have hdv : d<v-G r := by
      dsimp [d]
      have hh := (min_le_right eps (min (G r-u) (v-G r))).trans (min_le_right (G r-u) (v-G r))
      linarith
    have hl : G r-d∈Ioo u v := ⟨by linarith,by linarith [hmem.2]⟩
    have hu : G r+d∈Ioo u v := ⟨by linarith [hmem.1],by linarith⟩
    have hlr := hm hl hmem (show G r-d<G r by linarith)
    have hur := hm hmem hu (show G r<G r+d by linarith)
    rw [(hG r hr).2] at hlr hur
    filter_upwards [isOpen_Ioo.mem_nhds hr,Ioo_mem_nhds hlr hur] with s hs hs'
    have hgs := hG s hs
    have hlow : G r-d<G s := by
      by_contra hn
      rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
      · have hh := hm hgs.1 hl h
        rw [hgs.2] at hh
        exact (not_lt_of_ge hs'.1.le) hh
      · have hh := congrArg F h
        rw [hgs.2] at hh
        exact (ne_of_lt hs'.1) hh.symm
    have hhigh : G s<G r+d := by
      by_contra hn
      rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
      · have hh := hm hu hgs.1 h
        rw [hgs.2] at hh
        exact (not_lt_of_ge hs'.2.le) hh
      · have hh := congrArg F h
        rw [hgs.2] at hh
        exact (ne_of_lt hs'.2) hh.symm
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩
  refine ⟨G,hG,hmono,?_⟩
  intro r hr
  apply HasDerivAt.of_local_left_inverse (hGc r hr) (hd (G r) (hG r hr).1)
    (ne_of_gt (hp (G r) (hG r hr).1))
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact (hG s hs).2

theorem ax97_radialEndpoint_strictMono (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    StrictMonoOn (radialEndpoint a x y) (Ioo (-energyRadius M) (energyRadius M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (ax97_radialEndpoint_continuous a ha x y).continuousOn
  intro e he
  rw [isOpen_Ioo.interior_eq] at he
  rw [(ax97_radialEndpoint_derivative a ha x y e M hm (abs_lt.mpr he)).deriv]
  exact ax97_radialJac_pos a ha x y e hxy hn

noncomputable def shootingDomain (a : ℝ → ℝ) (x y M : ℝ) : Set ℝ :=
  Ioo (radialEndpoint a x y (-(energyRadius M)/2)) (radialEndpoint a x y (energyRadius M/2))

theorem ax97_shootingDomain_open (a : ℝ → ℝ) (x y M : ℝ) : IsOpen (shootingDomain a x y M) := isOpen_Ioo

theorem ax97_shootingDomain_null_mem (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    y-x∈shootingDomain a x y M := by
  have hp := ax97_energyRadius_pos M
  have hmon := ax97_radialEndpoint_strictMono a ha x y M hxy hn hm
  have h0 : (0:ℝ)∈Ioo (-energyRadius M) (energyRadius M) := ⟨by linarith,hp⟩
  have hlo : -(energyRadius M)/2∈Ioo (-energyRadius M) (energyRadius M) := ⟨by linarith,by linarith⟩
  have hhi : energyRadius M/2∈Ioo (-energyRadius M) (energyRadius M) := ⟨by linarith,by linarith⟩
  rw [← ax97_radialEndpoint_null a x y]
  exact ⟨hmon hlo h0 (by linarith),hmon h0 hhi (by linarith)⟩

-- Actual energy shooting inverse, including its derivative and uniqueness.
structure ShootingInverse (a : ℝ → ℝ) (x y M : ℝ) where
  energy : ℝ → ℝ
  energy_mem : ∀ r∈shootingDomain a x y M, |energy r|<energyRadius M
  right_inverse : ∀ r∈shootingDomain a x y M, radialEndpoint a x y (energy r)=r
  strictly_mono : StrictMonoOn energy (shootingDomain a x y M)
  energy_derivative : ∀ r∈shootingDomain a x y M, HasDerivAt energy ((radialJac a x y (energy r))⁻¹) r
  null_mem : y-x∈shootingDomain a x y M
  energy_null : energy (y-x)=0

theorem ax97_shooting_inverse_exists (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    Nonempty (ShootingInverse a x y M) := by
  have hp := ax97_energyRadius_pos M
  have hmono := ax97_radialEndpoint_strictMono a ha x y M hxy hn hm
  have hlo : -(energyRadius M)/2∈Ioo (-energyRadius M) (energyRadius M) := ⟨by linarith,by linarith⟩
  have hhi : energyRadius M/2∈Ioo (-energyRadius M) (energyRadius M) := ⟨by linarith,by linarith⟩
  obtain ⟨G,hG,hGm,hGd⟩ := ax97_local_inverse (radialEndpoint a x y) (radialJac a x y)
    (-energyRadius M) (energyRadius M) (-(energyRadius M)/2) (energyRadius M/2) hlo hhi (by linarith)
    (ax97_radialEndpoint_continuous a ha x y) hmono
    (fun e he => ax97_radialEndpoint_derivative a ha x y e M hm (abs_lt.mpr he))
    (fun e _ => ax97_radialJac_pos a ha x y e hxy hn)
  have hnull := ax97_shootingDomain_null_mem a ha x y M hxy hn hm
  refine ⟨⟨G,(fun r hr => abs_lt.mpr (hG r hr).1),(fun r hr => (hG r hr).2),hGm,hGd,hnull,?_⟩⟩
  apply hmono.injOn (hG (y-x) hnull).1 (show (0:ℝ)∈Ioo (-energyRadius M) (energyRadius M) from ⟨by linarith,hp⟩)
  rw [(hG (y-x) hnull).2,ax97_radialEndpoint_null]

theorem ax97_shooting_energy_unique {a : ℝ → ℝ} {x y M : ℝ}
    (S : ShootingInverse a x y M) (ha : Continuous a) (hxy : x<y)
    (hn : ∀ t∈Icc x y, a t≠0) (hm : ∀ t∈uIcc x y, |a t|≤M)
    (r e : ℝ) (hr : r∈shootingDomain a x y M) (he : |e|<energyRadius M)
    (h : radialEndpoint a x y e=r) : S.energy r=e := by
  apply (ax97_radialEndpoint_strictMono a ha x y M hxy hn hm).injOn
    (abs_lt.mp (S.energy_mem r hr)) (abs_lt.mp he)
  rw [S.right_inverse r hr,h]

noncomputable def endpointSigma {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M) (r : ℝ) : ℝ :=
  shootingSigma a x y (S.energy r)

theorem ax97_endpointSigma_radial_derivative {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ha : Continuous a) (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (r : ℝ) (hr : r∈shootingDomain a x y M) :
    HasDerivAt (endpointSigma S) (affineLength a x y (S.energy r)) r := by
  have h := (ax97_shootingSigma_derivative a ha x y (S.energy r) M hm (S.energy_mem r hr)).comp r (S.energy_derivative r hr)
  apply h.congr_deriv
  rw [mul_assoc,mul_inv_cancel₀ (ne_of_gt (ax97_radialJac_pos a ha x y (S.energy r) hxy hn)),mul_one]

theorem ax97_endpointSigma_radial_second {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ha : Continuous a) (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (r : ℝ) (hr : r∈shootingDomain a x y M) :
    HasDerivAt (deriv (endpointSigma S)) (affineJac a x y (S.energy r)/radialJac a x y (S.energy r)) r := by
  have h := (ax97_affineLength_derivative a ha x y (S.energy r) M hm (S.energy_mem r hr)).comp r (S.energy_derivative r hr)
  have h' : HasDerivAt (fun s => affineLength a x y (S.energy s))
      (affineJac a x y (S.energy r)/radialJac a x y (S.energy r)) r := by
    simpa only [div_eq_mul_inv,Function.comp_def] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [(ax97_shootingDomain_open a x y M).mem_nhds hr] with s hs
  exact (ax97_endpointSigma_radial_derivative S ha hxy hn hm s hs).deriv

theorem ax97_endpointSigma_null {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M) :
    endpointSigma S (y-x)=0 := by
  simp [endpointSigma,shootingSigma,S.energy_null]

theorem ax97_endpointSigma_null_gradient {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ha : Continuous a) (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0)
    (hm : ∀ t∈uIcc x y, |a t|≤M) :
    HasDerivAt (endpointSigma S) (primitive (fun t => (a t)^2) x y) (y-x) := by
  have h := ax97_endpointSigma_radial_derivative S ha hxy hn hm (y-x) S.null_mem
  rw [S.energy_null,ax97_affineLength_null] at h
  exact h

theorem ax97_endpointSigma_null_hessian {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ha : Continuous a) (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0)
    (hm : ∀ t∈uIcc x y, |a t|≤M) :
    HasDerivAt (deriv (endpointSigma S))
      (primitive (fun t => (a t)^4) x y/primitive (fun t => (a t)^2) x y) (y-x) := by
  have h := ax97_endpointSigma_radial_second S ha hxy hn hm (y-x) S.null_mem
  rw [S.energy_null,ax97_affineJac_null,ax97_radialJac_null,ax97_affineLength_null] at h
  apply h.congr_deriv
  ring

theorem ax97_endpointSigma_sign {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ha : Continuous a) (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0)
    (r : ℝ) (hr : r∈shootingDomain a x y M) :
    (endpointSigma S r=0 ↔ r=y-x) ∧
    (0<endpointSigma S r ↔ y-x<r) ∧ (endpointSigma S r<0 ↔ r<y-x) := by
  have hp := ax97_affineLength_pos a ha x y (S.energy r) hxy hn
  have hsq : 0<(affineLength a x y (S.energy r))^2 := pow_pos hp 2
  have hm := S.strictly_mono
  have hzero := S.energy_null
  have hpos : 0<S.energy r ↔ y-x<r := by
    rw [← hzero]
    exact hm.lt_iff_lt S.null_mem hr
  have hneg : S.energy r<0 ↔ r<y-x := by
    rw [← hzero]
    exact hm.lt_iff_lt hr S.null_mem
  have heq : S.energy r=0 ↔ r=y-x := by
    rw [← hzero]
    constructor
    · exact fun h => hm.injOn hr S.null_mem h
    · intro h; rw [h]
  unfold endpointSigma shootingSigma
  constructor
  · rw [div_eq_zero_iff, mul_eq_zero]
    simp [ne_of_gt hsq,heq]
  constructor
  · constructor
    · intro h
      apply hpos.mp
      by_contra hn'
      have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn') hsq.le
      linarith
    · intro h
      exact div_pos (mul_pos (hpos.mpr h) hsq) (by norm_num)
  · constructor
    · intro h
      apply hneg.mp
      by_contra hn'
      have hh := mul_nonneg (le_of_not_gt hn') hsq.le
      linarith
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hneg.mpr h) hsq) (by norm_num)

end Inversion

section ExactShot

-- A globally positive extension of the clock rate is harmless. In this
-- theorem the scale factor is assumed nonvanishing on the chosen global
-- chart, and only the compact physical endpoint interval is used.
noncomputable def shotClockRate (a : ℝ → ℝ) (e t : ℝ) : ℝ := (a t)^2*(safeQ a e t)⁻¹
noncomputable def shotSpaceRate (a : ℝ → ℝ) (e t : ℝ) : ℝ := (safeQ a e t)⁻¹

theorem ax97_shotClockRate_continuous (a : ℝ → ℝ) (ha : Continuous a) (e : ℝ) :
    Continuous (shotClockRate a e) := (ha.pow 2).mul (ax97_safeQ_inv_continuous a ha e)

theorem ax97_shotClockRate_pos (a : ℝ → ℝ) (e t : ℝ) (hn : a t≠0) :
    0<shotClockRate a e t := mul_pos (sq_pos_of_ne_zero hn) (inv_pos.mpr (ax97_safeQ_pos a e t))

theorem ax97_shot_clock_integral (a : ℝ → ℝ) (x y e : ℝ) :
    primitive (shotClockRate a e) x y=affineLength a x y e := by
  simp only [primitive,shotClockRate,affineLength,moment,pow_one]

theorem ax97_shot_space_integral (a : ℝ → ℝ) (x y e : ℝ) :
    primitive (shotSpaceRate a e) x y=radialEndpoint a x y e := by
  simp only [primitive,shotSpaceRate,radialEndpoint,moment,pow_one,one_mul]

structure ExactRadialShot (a ap : ℝ → ℝ) (x y e : ℝ) where
  eta : ℝ → ℝ
  rho : ℝ → ℝ
  eta_zero : eta 0=x
  rho_zero : rho 0=0
  eta_end : eta (affineLength a x y e)=y
  rho_end : rho (affineLength a x y e)=radialEndpoint a x y e
  eta_range : ∀ l∈Icc 0 (affineLength a x y e), eta l∈Icc x y
  first_time : ∀ l∈Icc 0 (affineLength a x y e), HasDerivAt eta (branchV (a (eta l)) e 1) l
  first_space : ∀ l∈Icc 0 (affineLength a x y e), HasDerivAt rho (branchW (a (eta l)) 1) l
  second_time : ∀ l∈Icc 0 (affineLength a x y e),
    HasDerivAt (deriv eta) (-(ap (eta l)/a (eta l))*
      (branchV (a (eta l)) e 1 ^ 2+branchW (a (eta l)) 1 ^ 2)) l
  second_space : ∀ l∈Icc 0 (affineLength a x y e),
    HasDerivAt (deriv rho) (-2*(ap (eta l)/a (eta l))*branchV (a (eta l)) e 1*branchW (a (eta l)) 1) l

set_option maxHeartbeats 8000000 in
theorem ax97_exact_radial_shot_exists (a ap : ℝ → ℝ) (ha : Continuous a)
    (had : ∀ t, HasDerivAt a (ap t) t) (hn : ∀ t, a t≠0)
    (x y e M : ℝ) (hxy : x<y) (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    Nonempty (ExactRadialShot a ap x y e) := by
  let g := shotClockRate a e
  let F := primitive g x
  let L := affineLength a x y e
  have hg : Continuous g := ax97_shotClockRate_continuous a ha e
  have hF (t : ℝ) : HasDerivAt F (g t) t := ax97_primitive_derivative g hg x t
  have hp (t : ℝ) : 0<g t := ax97_shotClockRate_pos a e t (hn t)
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun t => by rw [(hF t).deriv]; exact hp t)
  have hFc : Continuous F := ax97_primitive_continuous g hg x
  let lo := x-1
  let hi := y+1
  let U := Ioo (lo-1) (hi+1)
  let J := Ioo (F lo) (F hi)
  have hlohi : lo<hi := by dsimp [lo,hi]; linarith
  obtain ⟨eta,hG,hGm,hGd⟩ := ax97_local_inverse F g (lo-1) (hi+1) lo hi
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hlohi hFc (hmono.strictMonoOn U)
    (fun t _ => hF t) (fun t _ => hp t)
  have hF0 : F x=0 := ax97_primitive_diagonal g x
  have hFL : F y=L := ax97_shot_clock_integral a x y e
  have hLp : 0<L := ax97_affineLength_pos a ha x y e hxy (fun t _ => hn t)
  have hleft : F lo<0 := by rw [← hF0]; exact hmono (by dsimp [lo]; linarith)
  have hright : L<F hi := by rw [← hFL]; exact hmono (by dsimp [hi]; linarith)
  have hJ (l : ℝ) (hl : l∈Icc 0 L) : l∈J := ⟨lt_of_lt_of_le hleft hl.1,lt_of_le_of_lt hl.2 hright⟩
  have h0 : (0:ℝ)∈Icc 0 L := ⟨le_rfl,hLp.le⟩
  have hL : L∈Icc 0 L := ⟨hLp.le,le_rfl⟩
  have he0 : eta 0=x := hmono.injective ((hG 0 (hJ 0 h0)).2.trans hF0.symm)
  have heL : eta L=y := hmono.injective ((hG L (hJ L hL)).2.trans hFL.symm)
  have hRange (l : ℝ) (hl : l∈Icc 0 L) : eta l∈Icc x y := by
    rw [← he0,← heL]
    exact ⟨hGm.monotoneOn (hJ 0 h0) (hJ l hl) hl.1,hGm.monotoneOn (hJ l hl) (hJ L hL) hl.2⟩
  have hU (l : ℝ) (hl : l∈Icc 0 L) : eta l∈uIcc x y := by
    rw [uIcc_of_le hxy.le]
    exact hRange l hl
  let rho : ℝ → ℝ := fun l => primitive (shotSpaceRate a e) x (eta l)
  have hR : Continuous (shotSpaceRate a e) := ax97_safeQ_inv_continuous a ha e
  have htAny (l : ℝ) (hl : l∈J) : HasDerivAt eta (safeQ a e (eta l)/(a (eta l))^2) l := by
    apply (hGd l hl).congr_deriv
    change ((a (eta l))^2*(safeQ a e (eta l))⁻¹)⁻¹=safeQ a e (eta l)/(a (eta l))^2
    rw [mul_inv_rev,inv_inv,div_eq_mul_inv]
  have hsAny (l : ℝ) (hl : l∈J) : HasDerivAt rho (branchW (a (eta l)) 1) l := by
    apply ((ax97_primitive_derivative (shotSpaceRate a e) hR x (eta l)).comp l (htAny l hl)).congr_deriv
    unfold shotSpaceRate branchW
    field_simp [hn (eta l),ne_of_gt (ax97_safeQ_pos a e (eta l))]
  have htime (l : ℝ) (hl : l∈Icc 0 L) : HasDerivAt eta (branchV (a (eta l)) e 1) l := by
    have h := htAny l (hJ l hl)
    rw [ax97_safeQ_exact a e (eta l) M (hm _ (hU l hl)) he] at h
    exact h
  have hspace (l : ℝ) (hl : l∈Icc 0 L) : HasDerivAt rho (branchW (a (eta l)) 1) l := hsAny l (hJ l hl)
  refine ⟨⟨eta,rho,he0,?_,heL,?_,hRange,htime,hspace,?_,?_⟩⟩
  · simp only [rho,he0,ax97_primitive_diagonal]
  · rw [show rho L=primitive (shotSpaceRate a e) x (eta L) from rfl,heL,ax97_shot_space_integral]
  · intro l hl
    have hrad := ax97_admissible_radicand (a (eta l)) e M (hm _ (hU l hl)) he
    have h := ax96_time_acceleration a ap eta e 1 l (hn _) (by norm_num; linarith) (had _) (htime l hl)
    apply h.congr_of_eventuallyEq
    have hc : ContinuousAt (fun s => 1-e*(a (eta s))^2) l :=
      continuousAt_const.sub (continuousAt_const.mul ((ha.continuousAt.comp (htime l hl).continuousAt).pow 2))
    have hnear : ∀ᶠ s in 𝓝 l, (1/4:ℝ)<1-e*(a (eta s))^2 :=
      continuousAt_const.eventually_lt hc (by linarith)
    filter_upwards [isOpen_Ioo.mem_nhds (hJ l hl),hnear] with s hs hrad'
    rw [(htAny s hs).deriv]
    unfold branchV safeQ branchQ
    rw [max_eq_right hrad'.le]
    norm_num
  · intro l hl
    have h := ax96_space_acceleration a ap eta e 1 l (hn _) (had _) (htime l hl)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (hJ l hl)] with s hs
    exact (hsAny s hs).deriv

theorem ax97_shot_actual_energy {a ap : ℝ → ℝ} {x y e : ℝ} (G : ExactRadialShot a ap x y e)
    (hn : ∀ t, a t≠0) (l : ℝ) (hl : l∈Icc 0 (affineLength a x y e))
    (h : 0≤1-e*(a (G.eta l))^2) :
    (a (G.eta l))^2*(-(deriv G.eta l)^2+(deriv G.rho l)^2)=e := by
  rw [(G.first_time l hl).deriv,(G.first_space l hl).deriv]
  apply ax96_energy _ e 1 (hn _)
  simpa only [one_pow] using h

theorem ax97_shot_actual_momentum {a ap : ℝ → ℝ} {x y e : ℝ} (G : ExactRadialShot a ap x y e)
    (hn : ∀ t, a t≠0) (l : ℝ) (hl : l∈Icc 0 (affineLength a x y e)) :
    (a (G.eta l))^2*deriv G.rho l=1 := by
  rw [(G.first_space l hl).deriv]
  exact ax96_momentum _ 1 (hn _)

-- The energy parameter is no longer arbitrary: the endpoint inverse gives
-- a genuine connecting radial geodesic and its action on the null tube.
theorem ax97_shooting_connects {a : ℝ → ℝ} {x y M : ℝ} (S : ShootingInverse a x y M)
    (ap : ℝ → ℝ) (ha : Continuous a) (had : ∀ t, HasDerivAt a (ap t) t)
    (hn : ∀ t, a t≠0) (hxy : x<y) (hm : ∀ t∈uIcc x y, |a t|≤M)
    (r : ℝ) (hr : r∈shootingDomain a x y M) :
    ∃ G : ExactRadialShot a ap x y (S.energy r), G.rho (affineLength a x y (S.energy r))=r := by
  obtain ⟨G⟩ := ax97_exact_radial_shot_exists a ap ha had hn x y (S.energy r) M hxy hm (S.energy_mem r hr)
  exact ⟨G,G.rho_end.trans (S.right_inverse r hr)⟩

theorem ax97_shot_rescaled_action {a ap : ℝ → ℝ} {x y e : ℝ} (G : ExactRadialShot a ap x y e)
    (hn : ∀ t, a t≠0) (hL : 0<affineLength a x y e) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (hrad : 0≤1-e*(a (G.eta (affineLength a x y e*s)))^2) :
    (a (G.eta (affineLength a x y e*s)))^2*
      (-(deriv (fun z => G.eta (affineLength a x y e*z)) s)^2+
        (deriv (fun z => G.rho (affineLength a x y e*z)) s)^2)/2=shootingSigma a x y e := by
  let L := affineLength a x y e
  have hl : L*s∈Icc 0 L := ⟨mul_nonneg hL.le hs.1,by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hs.2)]⟩
  have h1 := ((G.first_time (L*s) hl).comp s ((hasDerivAt_id s).const_mul L)).deriv
  have h2 := ((G.first_space (L*s) hl).comp s ((hasDerivAt_id s).const_mul L)).deriv
  have h1' : deriv (fun z => G.eta (L*z)) s=branchV (a (G.eta (L*s))) e 1*L := by
    simpa only [id_eq,mul_one,Function.comp_def] using h1
  have h2' : deriv (fun z => G.rho (L*z)) s=branchW (a (G.eta (L*s))) 1*L := by
    simpa only [id_eq,mul_one,Function.comp_def] using h2
  change (a (G.eta (L*s)))^2*(-(deriv (fun z => G.eta (L*z)) s)^2+
    (deriv (fun z => G.rho (L*z)) s)^2)/2=e*L^2/2
  rw [h1',h2']
  have he := ax96_energy (a (G.eta (L*s))) e 1 (hn _) (by simpa only [one_pow] using hrad)
  calc
    _ = ((a (G.eta (L*s)))^2*(-branchV (a (G.eta (L*s))) e 1 ^ 2+
      branchW (a (G.eta (L*s))) 1 ^ 2))*L^2/2 := by ring
    _ = _ := by rw [he]

end ExactShot


open scoped Topology SchwartzMap ENNReal

section MovingEndpoints

-- A genuine affine change of variables on the oriented Lebesgue integral;
-- the zero-length case is included in Mathlib's smul version.
noncomputable def endpointAverage (a b : ℝ → ℝ) (n : ℕ) (e x y : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, b ((y-x)*u+x)*(safeQ a e ((y-x)*u+x))⁻¹^n

theorem ax97_moment_interval_average (a b : ℝ → ℝ) (n : ℕ) (e x y : ℝ) :
    moment a b n x y e=(y-x)*endpointAverage a b n e x y := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
    (fun t => b t*(safeQ a e t)⁻¹^n) (y-x) x
  simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,moment,endpointAverage] using h.symm

theorem ax97_endpointAverage_diagonal (a b : ℝ → ℝ) (n : ℕ) (e x : ℝ) :
    endpointAverage a b n e x x=b x*(safeQ a e x)⁻¹^n := by
  simp [endpointAverage,intervalIntegral.integral_const]

theorem ax97_endpointAverage_joint (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ × ℝ => endpointAverage a b n z.1 z.2.1 z.2.2) := by
  unfold endpointAverage
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 1
  have ht : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      (z.1.2.2-z.1.2.1)*z.2+z.1.2.1) := by fun_prop
  exact (ax97_moment_integrand_joint a b ha hb n).comp ((continuous_fst.fst).prodMk ht)

theorem ax97_moment_joint (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ × ℝ => moment a b n z.2.1 z.2.2 z.1) := by
  have hf : (fun z : ℝ × ℝ × ℝ => moment a b n z.2.1 z.2.2 z.1)=
      (fun z => (z.2.2-z.2.1)*endpointAverage a b n z.1 z.2.1 z.2.2) :=
    funext (fun z => ax97_moment_interval_average a b n z.1 z.2.1 z.2.2)
  rw [hf]
  exact (continuous_snd.snd.sub continuous_snd.fst).mul (ax97_endpointAverage_joint a b ha hb n)

theorem ax97_moment_endpoint_add (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (e x y z : ℝ) :
    moment a b n x y e+moment a b n y z e=moment a b n x z e :=
  ax97_primitive_add _ (ax97_moment_integrand_continuous a b ha hb n e) x y z

theorem ax97_moment_endpoint_difference (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (e x y X Y : ℝ) :
    moment a b n X Y e-moment a b n x y e=
      (Y-y)*endpointAverage a b n e y Y-(X-x)*endpointAverage a b n e x X := by
  have h1 := ax97_moment_endpoint_add a b ha hb n e x y Y
  have h2 := ax97_moment_endpoint_add a b ha hb n e x X Y
  rw [← ax97_moment_interval_average,← ax97_moment_interval_average]
  linarith only [h1,h2]

-- Exact increment in all three variables; only the frozen energy interval
-- must meet the safe-root admissibility bound.
theorem ax97_moment_full_difference (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (x y X Y e E M : ℝ) (hm : ∀ t∈uIcc x y, |a t|≤M)
    (he : |e|<energyRadius M) (hE : |E|<energyRadius M) :
    moment a b n X Y E-moment a b n x y e=
      (E-e)*momentSlope a b n x y e E+
      (Y-y)*endpointAverage a b n E y Y-(X-x)*endpointAverage a b n E x X := by
  linarith only [ax97_moment_difference a b ha hb n x y e E M hm he hE,
    ax97_moment_endpoint_difference a b ha hb n E x y X Y]

-- Derivative from a continuous-coefficient exact increment, useful also for
-- the implicit endpoint inverse. This avoids assuming differentiability of
-- a quotient of coincident endpoint data.
theorem ax97_increment_derivative (F X Y E A B C : ℝ → ℝ) (t dx dy de : ℝ)
    (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t) (hE : HasDerivAt E de t)
    (hA : ContinuousAt A t) (hB : ContinuousAt B t) (hC : ContinuousAt C t)
    (heq : ∀ᶠ s in 𝓝 t, F s-F t=(E s-E t)*C s+(Y s-Y t)*B s-(X s-X t)*A s) :
    HasDerivAt F (de*C t+dy*B t-dx*A t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hE).mul (hC.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 := (hasDerivAt_iff_tendsto_slope.mp hY).mul (hB.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 := (hasDerivAt_iff_tendsto_slope.mp hX).mul (hA.tendsto.mono_left nhdsWithin_le_nhds)
  apply ((h1.add h2).sub h3).congr'
  filter_upwards [self_mem_nhdsWithin,heq.filter_mono nhdsWithin_le_nhds] with s hs h
  have hn : s≠t := hs
  simp only [slope_fun_def_field]
  rw [h]
  field_simp [sub_ne_zero.mpr hn]

theorem ax97_implicit_increment_derivative (R X Y E A B C : ℝ → ℝ) (t dr dx dy : ℝ)
    (hR : HasDerivAt R dr t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hA : ContinuousAt A t) (hB : ContinuousAt B t) (hC : ContinuousAt C t) (hn : C t≠0)
    (heq : ∀ᶠ s in 𝓝 t, R s-R t=(E s-E t)*C s+(Y s-Y t)*B s-(X s-X t)*A s) :
    HasDerivAt E ((dr-dy*B t+dx*A t)/C t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hY).mul (hB.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 := (hasDerivAt_iff_tendsto_slope.mp hX).mul (hA.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 := (((hasDerivAt_iff_tendsto_slope.mp hR).sub h1).add h2).div
    (hC.tendsto.mono_left nhdsWithin_le_nhds) hn
  apply h3.congr'
  filter_upwards [self_mem_nhdsWithin,heq.filter_mono nhdsWithin_le_nhds,
    (hC.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with s hs h hcn
  have hne : s≠t := hs
  simp only [Pi.div_apply,slope_fun_def_field]
  rw [h]
  field_simp [sub_ne_zero.mpr hne,hcn]
  ring

-- Full chain rule along arbitrary differentiable endpoint and energy curves.
-- No joint differentiability of a geodesic map is postulated.
set_option maxHeartbeats 4000000 in
theorem ax97_moment_moving_derivative (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (n : ℕ)
    (X Y E : ℝ → ℝ) (t dx dy de M : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hE : HasDerivAt E de t) (hm : ∀ s∈uIcc (X t) (Y t), |a s|≤M)
    (he : |E t|<energyRadius M) :
    HasDerivAt (fun s => moment a b (n+1) (X s) (Y s) (E s))
      (de*(((n+1:ℕ):ℝ)/2*moment a (fun s => b s*(a s)^2) (n+3) (X t) (Y t) (E t))+
        dy*(b (Y t)*(safeQ a (E t) (Y t))⁻¹^(n+1))-
        dx*(b (X t)*(safeQ a (E t) (X t))⁻¹^(n+1))) t := by
  let A := fun s => endpointAverage a b (n+1) (E s) (X t) (X s)
  let B := fun s => endpointAverage a b (n+1) (E s) (Y t) (Y s)
  let C := fun s => momentSlope a b (n+1) (X t) (Y t) (E t) (E s)
  have hA : ContinuousAt A t := (ax97_endpointAverage_joint a b ha hb (n+1)).continuousAt.comp
    (hE.continuousAt.prodMk (continuousAt_const.prodMk hX.continuousAt))
  have hB : ContinuousAt B t := (ax97_endpointAverage_joint a b ha hb (n+1)).continuousAt.comp
    (hE.continuousAt.prodMk (continuousAt_const.prodMk hY.continuousAt))
  have hC : ContinuousAt C t := (ax97_momentSlope_continuous a b ha hb (n+1) (X t) (Y t) (E t)).continuousAt.comp hE.continuousAt
  have heq : ∀ᶠ s in 𝓝 t, moment a b (n+1) (X s) (Y s) (E s)-moment a b (n+1) (X t) (Y t) (E t)=
      (E s-E t)*C s+(Y s-Y t)*B s-(X s-X t)*A s := by
    have hnear : ∀ᶠ s in 𝓝 t, |E s|<energyRadius M :=
      (continuous_abs.continuousAt.comp hE.continuousAt).eventually_lt continuousAt_const he
    filter_upwards [hnear] with s hs
    exact ax97_moment_full_difference a b ha hb (n+1) (X t) (Y t) (X s) (Y s) (E t) (E s) M hm he hs
  have h := ax97_increment_derivative _ X Y E A B C t dx dy de hX hY hE hA hB hC heq
  change HasDerivAt _ (de*momentSlope a b (n+1) (X t) (Y t) (E t) (E t)+
    dy*endpointAverage a b (n+1) (E t) (Y t) (Y t)-dx*endpointAverage a b (n+1) (E t) (X t) (X t)) t at h
  rw [ax97_momentSlope_diag,ax97_endpointAverage_diagonal,ax97_endpointAverage_diagonal] at h
  exact h

-- This is the actual implicit derivative, with only continuity of the
-- energy selection required. The preceding local inverse constructs such
-- selections, and the parametric inverse below gives them jointly.
set_option maxHeartbeats 4000000 in
theorem ax97_energy_moving_derivative (a : ℝ → ℝ) (ha : Continuous a) (X Y R E : ℝ → ℝ)
    (t dx dy dr M : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t) (hR : HasDerivAt R dr t)
    (hE : ContinuousAt E t) (hm : ∀ s∈uIcc (X t) (Y t), |a s|≤M) (he : |E t|<energyRadius M)
    (hxy : X t<Y t) (hn : ∀ s∈Icc (X t) (Y t), a s≠0)
    (hinv : ∀ᶠ s in 𝓝 t, radialEndpoint a (X s) (Y s) (E s)=R s) :
    HasDerivAt E ((dr-dy/(safeQ a (E t) (Y t))+dx/(safeQ a (E t) (X t)))/
      radialJac a (X t) (Y t) (E t)) t := by
  let A := fun s => endpointAverage a (fun _ => 1) 1 (E s) (X t) (X s)
  let B := fun s => endpointAverage a (fun _ => 1) 1 (E s) (Y t) (Y s)
  let C := fun s => momentSlope a (fun _ => 1) 1 (X t) (Y t) (E t) (E s)
  have hA : ContinuousAt A t := (ax97_endpointAverage_joint a _ ha continuous_const 1).continuousAt.comp
    (hE.prodMk (continuousAt_const.prodMk hX.continuousAt))
  have hB : ContinuousAt B t := (ax97_endpointAverage_joint a _ ha continuous_const 1).continuousAt.comp
    (hE.prodMk (continuousAt_const.prodMk hY.continuousAt))
  have hC : ContinuousAt C t := (ax97_momentSlope_continuous a _ ha continuous_const 1 (X t) (Y t) (E t)).continuousAt.comp hE
  have hCval : C t=radialJac a (X t) (Y t) (E t) := by
    dsimp [C,radialJac]
    rw [ax97_momentSlope_diag]
    simp only [one_mul]
    ring
  have hCn : C t≠0 := by rw [hCval]; exact ne_of_gt (ax97_radialJac_pos a ha _ _ _ hxy hn)
  have hnear : ∀ᶠ s in 𝓝 t, |E s|<energyRadius M :=
    (continuous_abs.continuousAt.comp hE).eventually_lt continuousAt_const he
  have heq : ∀ᶠ s in 𝓝 t, R s-R t=(E s-E t)*C s+(Y s-Y t)*B s-(X s-X t)*A s := by
    have hi0 := hinv.self_of_nhds
    filter_upwards [hinv,hnear] with s hs hs'
    rw [← hs,← hi0]
    exact ax97_moment_full_difference a _ ha continuous_const 1 (X t) (Y t) (X s) (Y s) (E t) (E s) M hm he hs'
  have h := ax97_implicit_increment_derivative R X Y E A B C t dr dx dy hR hX hY hA hB hC hCn heq
  apply h.congr_deriv
  rw [hCval]
  dsimp only [A,B]
  rw [ax97_endpointAverage_diagonal,ax97_endpointAverage_diagonal]
  simp only [pow_one,one_mul,div_eq_mul_inv]

-- With the implicit energy differentiated, the actual action derivative
-- has the correct endpoint covectors. This applies to arbitrary curves of
-- endpoints, not just the already fixed radial endpoint coordinate.
set_option maxHeartbeats 4000000 in
theorem ax97_sigma_moving_derivative (a : ℝ → ℝ) (ha : Continuous a) (X Y R E : ℝ → ℝ)
    (t dx dy dr M : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t) (hR : HasDerivAt R dr t)
    (hE : ContinuousAt E t) (hm : ∀ s∈uIcc (X t) (Y t), |a s|≤M) (he : |E t|<energyRadius M)
    (hxy : X t<Y t) (hn : ∀ s∈Icc (X t) (Y t), a s≠0)
    (hinv : ∀ᶠ s in 𝓝 t, radialEndpoint a (X s) (Y s) (E s)=R s) :
    HasDerivAt (fun s => shootingSigma a (X s) (Y s) (E s))
      (affineLength a (X t) (Y t) (E t)*
        (dr-dy*safeQ a (E t) (Y t)+dx*safeQ a (E t) (X t))) t := by
  let J := radialJac a (X t) (Y t) (E t)
  let L := affineLength a (X t) (Y t) (E t)
  let K := affineJac a (X t) (Y t) (E t)
  let qx := safeQ a (E t) (X t)
  let qy := safeQ a (E t) (Y t)
  let de := (dr-dy/qy+dx/qx)/J
  have hed : HasDerivAt E de t := ax97_energy_moving_derivative a ha X Y R E t dx dy dr M hX hY hR hE hm he hxy hn hinv
  have hd := ax97_moment_moving_derivative a (fun s => (a s)^2) ha (ha.pow 2) 0 X Y E t dx dy de M hX hY hed hm he
  have hf : (fun s => (a s)^2*(a s)^2)=(fun s => (a s)^4) := by funext s; ring
  rw [hf] at hd
  have hL : HasDerivAt (fun s => affineLength a (X s) (Y s) (E s))
      (de*K+dy*(a (Y t))^2/qy-dx*(a (X t))^2/qx) t := by
    apply hd.congr_deriv
    simp only [affineJac,K,qx,qy,div_eq_mul_inv]
    ring
  have h := (hed.mul (hL.pow 2)).div_const 2
  unfold shootingSigma
  apply h.congr_deriv
  simp only [Pi.pow_apply]
  have hj : J=L/2+E t*K := ax97_radialJac_identity a ha (X t) (Y t) (E t) M hm he
  have hjn : J≠0 := ne_of_gt (ax97_radialJac_pos a ha _ _ _ hxy hn)
  have hqx : qx≠0 := ne_of_gt (ax97_safeQ_pos a (E t) (X t))
  have hqy : qy≠0 := ne_of_gt (ax97_safeQ_pos a (E t) (Y t))
  have hx : qx^2=1-E t*(a (X t))^2 := ax97_safeQ_exact_sq a _ _ M (hm _ (by rw [uIcc_of_le hxy.le]; exact ⟨le_rfl,hxy.le⟩)) he
  have hy : qy^2=1-E t*(a (Y t))^2 := ax97_safeQ_exact_sq a _ _ M (hm _ (by rw [uIcc_of_le hxy.le]; exact ⟨hxy.le,le_rfl⟩)) he
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  change (de*L^2+E t*(2*L*(de*K+dy*(a (Y t))^2/qy-dx*(a (X t))^2/qx)))/2=
    L*(dr-dy*qy+dx*qx)
  have hdx : (1-E t*(a (X t))^2)/qx=qx := by rw [← hx]; field_simp [hqx]
  have hdy : (1-E t*(a (Y t))^2)/qy=qy := by rw [← hy]; field_simp [hqy]
  calc
    _ = L*(de*J+E t*(dy*(a (Y t))^2/qy-dx*(a (X t))^2/qx)) := by rw [hj]; ring
    _ = L*(dr-dy*((1-E t*(a (Y t))^2)/qy)+dx*((1-E t*(a (X t))^2)/qx)) := by
      dsimp only [de]
      field_simp [hjn,hqx,hqy]
      ring
    _ = _ := by rw [hdx,hdy]

end MovingEndpoints

section ParametricInverse

-- The family inverse is continuous in every external parameter, not just
-- the single radial endpoint. This proves the missing continuity assumption
-- of ax97_energy_moving_derivative on the open shooting tube.
theorem ax97_parametric_inverse {P : Type*} [TopologicalSpace P]
    (F : P → ℝ → ℝ) (R : P → ℝ) (D : Set P) (hD : IsOpen D)
    (u v lo hi : ℝ) (hlo : lo∈Ioo u v) (hhi : hi∈Ioo u v) (hlh : lo<hi)
    (hF : Continuous (Function.uncurry F)) (hR : Continuous R)
    (hm : ∀ p∈D, StrictMonoOn (F p) (Ioo u v))
    (hbracket : ∀ p∈D, F p lo<R p ∧ R p<F p hi) :
    ∃ G : P → ℝ, (∀ p∈D, G p∈Ioo u v ∧ F p (G p)=R p) ∧
      (∀ p∈D, ContinuousAt G p) := by
  classical
  have hex (p : P) (hp : p∈D) : ∃ e, e∈Ioo u v ∧ F p e=R p := by
    have hc : Continuous (F p) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨e,he,heq⟩ := intermediate_value_Icc hlh.le hc.continuousOn
      ⟨(hbracket p hp).1.le,(hbracket p hp).2.le⟩
    exact ⟨e,⟨lt_of_lt_of_le hlo.1 he.1,lt_of_le_of_lt he.2 hhi.2⟩,heq⟩
  let G : P → ℝ := fun p => if hp : p∈D then Classical.choose (hex p hp) else 0
  have hG (p : P) (hp : p∈D) : G p∈Ioo u v ∧ F p (G p)=R p := by
    dsimp only [G]
    rw [dite_eq_left hp]
    exact Classical.choose_spec (hex p hp)
  refine ⟨G,hG,?_⟩
  intro p hp
  apply Metric.continuousAt_iff'.2
  intro eps heps
  have hmem := (hG p hp).1
  let d := min eps (min (G p-u) (v-G p))/2
  have hmin : 0 < min eps (min (G p-u) (v-G p)) :=
    lt_min heps (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
  have hd0 : 0<d := div_pos hmin (by norm_num)
  have hde : d<eps := by dsimp [d]; linarith [min_le_left eps (min (G p-u) (v-G p))]
  have hdu : d<G p-u := by
    dsimp [d]
    have hh := (min_le_right eps (min (G p-u) (v-G p))).trans (min_le_left (G p-u) (v-G p))
    linarith
  have hdv : d<v-G p := by
    dsimp [d]
    have hh := (min_le_right eps (min (G p-u) (v-G p))).trans (min_le_right (G p-u) (v-G p))
    linarith
  have hl : G p-d∈Ioo u v := ⟨by linarith,by linarith [hmem.2]⟩
  have hu : G p+d∈Ioo u v := ⟨by linarith [hmem.1],by linarith⟩
  have hlr := hm p hp hl hmem (show G p-d<G p by linarith)
  have hur := hm p hp hmem hu (show G p<G p+d by linarith)
  rw [(hG p hp).2] at hlr hur
  have hleft : Continuous (fun q => F q (G p-d)) := hF.comp (continuous_id.prodMk continuous_const)
  have hright : Continuous (fun q => F q (G p+d)) := hF.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hD.mem_nhds hp,hleft.continuousAt.eventually_lt hR.continuousAt hlr,
    hR.continuousAt.eventually_lt hright.continuousAt hur] with q hq hq1 hq2
  have hgs := hG q hq
  have hlow : G p-d<G q := by
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
    · have hh := hm q hq hgs.1 hl h
      rw [hgs.2] at hh
      exact (not_lt_of_ge hq1.le) hh
    · have hh := congrArg (F q) h
      rw [hgs.2] at hh
      exact (ne_of_lt hq1) hh.symm
  have hhigh : G q<G p+d := by
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
    · have hh := hm q hq hu hgs.1 h
      rw [hgs.2] at hh
      exact (not_lt_of_ge hq2.le) hh
    · have hh := congrArg (F q) h
      rw [hgs.2] at hh
      exact (ne_of_lt hq2) hh.symm
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

-- Endpoint coordinates (initial time, final time, radial distance).
abbrev ShotPoint := ℝ × ℝ × ℝ

noncomputable def shotTube (a : ℝ → ℝ) (lo hi M : ℝ) : Set ShotPoint :=
  {z | lo<z.1 ∧ z.1<z.2.1 ∧ z.2.1<hi ∧
    radialEndpoint a z.1 z.2.1 (-(energyRadius M)/2)<z.2.2 ∧
    z.2.2<radialEndpoint a z.1 z.2.1 (energyRadius M/2)}

theorem ax97_radialEndpoint_joint (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun z : ShotPoint => radialEndpoint a z.1 z.2.1 z.2.2) :=
  (ax97_moment_joint a _ ha continuous_const 1).comp
    (continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst))

theorem ax97_shotTube_open (a : ℝ → ℝ) (ha : Continuous a) (lo hi M : ℝ) : IsOpen (shotTube a lo hi M) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change lo<z.1 ∧ z.1<z.2.1 ∧ z.2.1<hi ∧
    radialEndpoint a z.1 z.2.1 (-(energyRadius M)/2)<z.2.2 ∧
    z.2.2<radialEndpoint a z.1 z.2.1 (energyRadius M/2) at hz
  have hL : Continuous (fun z : ShotPoint => radialEndpoint a z.1 z.2.1 (-(energyRadius M)/2)) :=
    (ax97_radialEndpoint_joint a ha).comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))
  have hH : Continuous (fun z : ShotPoint => radialEndpoint a z.1 z.2.1 (energyRadius M/2)) :=
    (ax97_radialEndpoint_joint a ha).comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hz.1,
    continuous_fst.continuousAt.eventually_lt continuous_snd.fst.continuousAt hz.2.1,
    continuous_snd.fst.continuousAt.eventually_lt continuousAt_const hz.2.2.1,
    hL.continuousAt.eventually_lt continuous_snd.snd.continuousAt hz.2.2.2.1,
    continuous_snd.snd.continuousAt.eventually_lt hH.continuousAt hz.2.2.2.2] with w h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

structure ShotFamily (a : ℝ → ℝ) (lo hi M : ℝ) where
  energy : ShotPoint → ℝ
  admissible : ∀ z∈shotTube a lo hi M, |energy z|<energyRadius M
  inverse : ∀ z∈shotTube a lo hi M, radialEndpoint a z.1 z.2.1 (energy z)=z.2.2
  continuous : ∀ z∈shotTube a lo hi M, ContinuousAt energy z

theorem ax97_shotTube_bound {a : ℝ → ℝ} {lo hi M : ℝ} {z : ShotPoint}
    (hz : z∈shotTube a lo hi M) (hm : ∀ s∈Icc lo hi, |a s|≤M) :
    ∀ s∈uIcc z.1 z.2.1, |a s|≤M := by
  intro s hs
  rw [uIcc_of_le hz.2.1.le] at hs
  exact hm s ⟨lt_of_lt_of_le hz.1 hs.1 |>.le,lt_of_le_of_lt hs.2 hz.2.2.1 |>.le⟩

theorem ax97_shotTube_nonzero {a : ℝ → ℝ} {lo hi M : ℝ} {z : ShotPoint}
    (hz : z∈shotTube a lo hi M) (hn : ∀ s∈Icc lo hi, a s≠0) :
    ∀ s∈Icc z.1 z.2.1, a s≠0 := by
  intro s hs
  exact hn s ⟨(lt_of_lt_of_le hz.1 hs.1).le,(lt_of_le_of_lt hs.2 hz.2.2.1).le⟩

set_option maxHeartbeats 4000000 in
theorem ax97_shotFamily_exists (a : ℝ → ℝ) (ha : Continuous a) (lo hi M : ℝ)
    (hm : ∀ s∈Icc lo hi, |a s|≤M) (hn : ∀ s∈Icc lo hi, a s≠0) : Nonempty (ShotFamily a lo hi M) := by
  have hp := ax97_energyRadius_pos M
  let F : ShotPoint → ℝ → ℝ := fun z e => radialEndpoint a z.1 z.2.1 e
  have hF : Continuous (Function.uncurry F) := (ax97_radialEndpoint_joint a ha).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))
  obtain ⟨G,hG,hGc⟩ := ax97_parametric_inverse F (fun z => z.2.2) (shotTube a lo hi M)
    (ax97_shotTube_open a ha lo hi M) (-energyRadius M) (energyRadius M)
    (-(energyRadius M)/2) (energyRadius M/2)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith) hF continuous_snd.snd
    (fun z hz => ax97_radialEndpoint_strictMono a ha z.1 z.2.1 M hz.2.1
      (ax97_shotTube_nonzero hz hn) (ax97_shotTube_bound hz hm)) (fun z hz => hz.2.2.2)
  exact ⟨⟨G,(fun z hz => abs_lt.mpr (hG z hz).1),(fun z hz => (hG z hz).2),hGc⟩⟩

noncomputable def familySigma {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M) (z : ShotPoint) : ℝ :=
  shootingSigma a z.1 z.2.1 (S.energy z)

noncomputable def familyAffine {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M) (z : ShotPoint) : ℝ :=
  affineLength a z.1 z.2.1 (S.energy z)

theorem ax97_family_energy_null {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ s∈Icc lo hi, |a s|≤M) (hn : ∀ s∈Icc lo hi, a s≠0)
    (z : ShotPoint) (hz : z∈shotTube a lo hi M) (hnull : z.2.2=z.2.1-z.1) : S.energy z=0 := by
  apply (ax97_radialEndpoint_strictMono a ha z.1 z.2.1 M hz.2.1
    (ax97_shotTube_nonzero hz hn) (ax97_shotTube_bound hz hm)).injOn (abs_lt.mp (S.admissible z hz))
    (show (0:ℝ)∈Ioo (-energyRadius M) (energyRadius M) from ⟨by linarith [ax97_energyRadius_pos M],ax97_energyRadius_pos M⟩)
  rw [S.inverse z hz,ax97_radialEndpoint_null,hnull]

theorem ax97_family_curve_energy_derivative {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ s∈Icc lo hi, |a s|≤M) (hn : ∀ s∈Icc lo hi, a s≠0)
    (X Y R : ℝ → ℝ) (t dx dy dr : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hR : HasDerivAt R dr t) (hz : (X t,Y t,R t)∈shotTube a lo hi M) :
    HasDerivAt (fun s => S.energy (X s,Y s,R s))
      ((dr-dy/safeQ a (S.energy (X t,Y t,R t)) (Y t)+dx/safeQ a (S.energy (X t,Y t,R t)) (X t))/
        radialJac a (X t) (Y t) (S.energy (X t,Y t,R t))) t := by
  have hc := hX.continuousAt.prodMk (hY.continuousAt.prodMk hR.continuousAt)
  have hEc : ContinuousAt (fun s => S.energy (X s,Y s,R s)) t :=
    (S.continuous (X t,Y t,R t) hz).comp (x := t) hc
  have hnear : ∀ᶠ s in 𝓝 t, (X s,Y s,R s)∈shotTube a lo hi M :=
    hc.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  apply ax97_energy_moving_derivative a ha X Y R (fun s => S.energy (X s,Y s,R s))
    t dx dy dr M hX hY hR hEc (ax97_shotTube_bound hz hm) (S.admissible _ hz)
    hz.2.1 (ax97_shotTube_nonzero hz hn)
  filter_upwards [hnear] with s hs
  exact S.inverse _ hs

theorem ax97_family_curve_sigma_derivative {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ s∈Icc lo hi, |a s|≤M) (hn : ∀ s∈Icc lo hi, a s≠0)
    (X Y R : ℝ → ℝ) (t dx dy dr : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hR : HasDerivAt R dr t) (hz : (X t,Y t,R t)∈shotTube a lo hi M) :
    HasDerivAt (fun s => familySigma S (X s,Y s,R s))
      (familyAffine S (X t,Y t,R t)*
        (dr-dy*safeQ a (S.energy (X t,Y t,R t)) (Y t)+dx*safeQ a (S.energy (X t,Y t,R t)) (X t))) t := by
  have hc := hX.continuousAt.prodMk (hY.continuousAt.prodMk hR.continuousAt)
  have hEc : ContinuousAt (fun s => S.energy (X s,Y s,R s)) t :=
    (S.continuous (X t,Y t,R t) hz).comp (x := t) hc
  have hnear : ∀ᶠ s in 𝓝 t, (X s,Y s,R s)∈shotTube a lo hi M :=
    hc.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  apply ax97_sigma_moving_derivative a ha X Y R (fun s => S.energy (X s,Y s,R s))
    t dx dy dr M hX hY hR hEc (ax97_shotTube_bound hz hm) (S.admissible _ hz)
    hz.2.1 (ax97_shotTube_nonzero hz hn)
  filter_upwards [hnear] with s hs
  exact S.inverse _ hs

end ParametricInverse

open MeasureTheory Set Filter Topology
open scoped Topology SchwartzMap ENNReal

section EndpointGeometry

theorem ax97_family_curve_affine_derivative {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ s∈Icc lo hi, |a s|≤M) (hn : ∀ s∈Icc lo hi, a s≠0)
    (X Y R : ℝ → ℝ) (t dx dy dr : ℝ) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hR : HasDerivAt R dr t) (hz : (X t,Y t,R t)∈shotTube a lo hi M) :
    HasDerivAt (fun s => familyAffine S (X s,Y s,R s))
      (((dr-dy/safeQ a (S.energy (X t,Y t,R t)) (Y t)+dx/safeQ a (S.energy (X t,Y t,R t)) (X t))/
        radialJac a (X t) (Y t) (S.energy (X t,Y t,R t)))*affineJac a (X t) (Y t) (S.energy (X t,Y t,R t))+
        dy*((a (Y t))^2/safeQ a (S.energy (X t,Y t,R t)) (Y t))-
        dx*((a (X t))^2/safeQ a (S.energy (X t,Y t,R t)) (X t))) t := by
  have he := ax97_family_curve_energy_derivative S ha hm hn X Y R t dx dy dr hX hY hR hz
  have h := ax97_moment_moving_derivative a (fun s => (a s)^2) ha (ha.pow 2) 0 X Y
    (fun s => S.energy (X s,Y s,R s)) t dx dy _ M hX hY he (ax97_shotTube_bound hz hm) (S.admissible _ hz)
  have hf : (fun s => (a s)^2*(a s)^2)=(fun s => (a s)^4) := by funext s; ring
  rw [hf] at h
  simpa [familyAffine,affineLength,affineJac,div_eq_mul_inv,mul_comm] using h

-- Mixed time/radial block of the endpoint Hessian, expressed in the
-- shooting coordinates. Its determinant calculation is independent of
-- the subsequent geometric identification of the full four-dimensional block.
noncomputable def mixed00 (L J K qx qy ax ay : ℝ) : ℝ :=
  -(K/(qx*J)-ax^2/qx)*qy+L*ay^2/(2*qy*qx*J)
noncomputable def mixed01 (L J K qy ay : ℝ) : ℝ := K/J*qy-L*ay^2/(2*qy*J)
noncomputable def mixed10 (J K qx ax : ℝ) : ℝ := K/(qx*J)-ax^2/qx
noncomputable def mixed11 (J K : ℝ) : ℝ := -K/J

noncomputable def mixedDet (L J K qx qy ax ay : ℝ) : ℝ :=
  mixed00 L J K qx qy ax ay * mixed11 J K - mixed01 L J K qy ay * mixed10 J K qx ax

theorem ax97_mixed_det (L J K qx qy ax ay : ℝ) (hJ : J≠0) (hx : qx≠0) (hy : qy≠0) :
    mixedDet L J K qx qy ax ay = -L*ay^2*ax^2/(2*qy*qx*J) := by
  unfold mixedDet mixed00 mixed01 mixed10 mixed11
  field_simp [hJ,hx,hy]
  ring

noncomputable def vanVleckCandidate (L J qx qy ax ay r : ℝ) : ℝ :=
  L^3/(2*qx*qy*J*ax^2*ay^2*r^2)

theorem ax97_vanVleck_block_identity (L J K qx qy ax ay r : ℝ)
    (hJ : J≠0) (hx : qx≠0) (hy : qy≠0) (ha : ax≠0) (hb : ay≠0) (hr : r≠0) :
    -mixedDet L J K qx qy ax ay*(L/r)^2/(ax^4*ay^4)=vanVleckCandidate L J qx qy ax ay r := by
  rw [ax97_mixed_det _ _ _ _ _ _ _ hJ hx hy]
  unfold vanVleckCandidate
  field_simp [hJ,hx,hy,ha,hb,hr]

theorem ax97_vanVleck_positive (L J qx qy ax ay r : ℝ)
    (hL : 0<L) (hJ : 0<J) (hx : 0<qx) (hy : 0<qy) (ha : ax≠0) (hb : ay≠0) (hr : r≠0) :
    0<vanVleckCandidate L J qx qy ax ay r := by
  unfold vanVleckCandidate
  exact div_pos (pow_pos hL 3) (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hx) hy) hJ)
    (sq_pos_of_ne_zero ha)) (sq_pos_of_ne_zero hb)) (sq_pos_of_ne_zero hr))

theorem ax97_vanVleck_null (L ax ay r : ℝ) (hL : L≠0) (ha : ax≠0) (hb : ay≠0) (hr : r≠0) :
    vanVleckCandidate L (L/2) 1 1 ax ay r = (L/(ax*ay*r))^2 := by
  unfold vanVleckCandidate
  field_simp [hL,ha,hb,hr]

noncomputable def nullAmplitude (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  primitive (fun t => (a t)^2) x y/(a x*a y*(y-x))

theorem ax97_nullAmplitude_positive (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) (hxy : x<y)
    (hp : ∀ t∈Icc x y, 0<a t) : 0<nullAmplitude a x y := by
  unfold nullAmplitude
  apply div_pos
  · exact ax97_primitive_positive _ (ha.pow 2) x y hxy (fun t ht => pow_pos (hp t ht) 2)
  · exact mul_pos (mul_pos (hp x ⟨le_rfl,hxy.le⟩) (hp y ⟨hxy.le,le_rfl⟩)) (sub_pos.mpr hxy)

theorem ax97_nullAmplitude_derivative (a : ℝ → ℝ) (ha : Continuous a) (x y d : ℝ)
    (hx : a x≠0) (hy : a y≠0) (hxy : y≠x) (hd : HasDerivAt a d y) :
    HasDerivAt (nullAmplitude a x)
      ((a y)^2/(a x*a y*(y-x))-primitive (fun t => (a t)^2) x y*(d/a y+1/(y-x))/(a x*a y*(y-x))) y := by
  have hden := ((hd.const_mul (a x)).mul ((hasDerivAt_id y).sub_const x))
  have hn : a x*a y*(y-x)≠0 := mul_ne_zero (mul_ne_zero hx hy) (sub_ne_zero.mpr hxy)
  have h := (ax97_primitive_derivative _ (ha.pow 2) x y).div hden hn
  apply h.congr_deriv
  change ((a y)^2*(a x*a y*(y-x))-primitive (fun t => (a t)^2) x y*(a x*d*(y-x)+a x*a y*1))/(a x*a y*(y-x))^2 = _
  field_simp [hx,hy,sub_ne_zero.mpr hxy]

theorem ax97_null_transport_identity (L ax ay r d : ℝ) (ha : ax≠0) (hb : ay≠0) (hr : r≠0) :
    2*L/ay^2*(ay^2/(ax*ay*r)-L*(d/ay+1/r)/(ax*ay*r))+
    (2+2*L/ay^2*(d/ay+1/r)-4)*(L/(ax*ay*r))=0 := by
  field_simp [ha,hb,hr]
  ring

theorem ax97_nullAmplitude_transport (a : ℝ → ℝ) (ha : Continuous a) (x y d : ℝ)
    (hx : a x≠0) (hy : a y≠0) (hxy : y≠x) (hd : HasDerivAt a d y) :
    2*primitive (fun t => (a t)^2) x y/(a y)^2*deriv (nullAmplitude a x) y+
      (2+2*primitive (fun t => (a t)^2) x y/(a y)^2*(d/a y+1/(y-x))-4)*nullAmplitude a x y=0 := by
  rw [(ax97_nullAmplitude_derivative a ha x y d hx hy hxy hd).deriv]
  exact ax97_null_transport_identity _ _ _ _ _ hx hy (sub_ne_zero.mpr hxy)

end EndpointGeometry


-- Actual partial derivatives of the already constructed inverse shooting map.
theorem ax100_energy_dx {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => S.energy (u,y,r)) ((1/safeQ a (S.energy (x,y,r)) x)/(radialJac a x y (S.energy (x,y,r)))) x := by
  have H := ax97_family_curve_energy_derivative S ha hm hn (fun u : ℝ => u) (fun _ : ℝ => y) (fun _ : ℝ => r) x 1 0 0 (hasDerivAt_id x) (hasDerivAt_const x y) (hasDerivAt_const x r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

theorem ax100_energy_dy {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => S.energy (x,u,r)) ((-1/safeQ a (S.energy (x,y,r)) y)/(radialJac a x y (S.energy (x,y,r)))) y := by
  have H := ax97_family_curve_energy_derivative S ha hm hn (fun _ : ℝ => x) (fun u : ℝ => u) (fun _ : ℝ => r) y 0 1 0 (hasDerivAt_const y x) (hasDerivAt_id y) (hasDerivAt_const y r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

theorem ax100_energy_dr {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => S.energy (x,y,u)) (1/(radialJac a x y (S.energy (x,y,r)))) r := by
  have H := ax97_family_curve_energy_derivative S ha hm hn (fun _ : ℝ => x) (fun _ : ℝ => y) (fun u : ℝ => u) r 0 0 1 (hasDerivAt_const r x) (hasDerivAt_const r y) (hasDerivAt_id r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

theorem ax100_sigma_dx {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familySigma S (u,y,r)) ((familyAffine S (x,y,r))*(safeQ a (S.energy (x,y,r)) x)) x := by
  have H := ax97_family_curve_sigma_derivative S ha hm hn (fun u : ℝ => u) (fun _ : ℝ => y) (fun _ : ℝ => r) x 1 0 0 (hasDerivAt_id x) (hasDerivAt_const x y) (hasDerivAt_const x r) hz
  apply H.congr_deriv
  simp

theorem ax100_sigma_dy {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familySigma S (x,u,r)) (-(familyAffine S (x,y,r))*(safeQ a (S.energy (x,y,r)) y)) y := by
  have H := ax97_family_curve_sigma_derivative S ha hm hn (fun _ : ℝ => x) (fun u : ℝ => u) (fun _ : ℝ => r) y 0 1 0 (hasDerivAt_const y x) (hasDerivAt_id y) (hasDerivAt_const y r) hz
  apply H.congr_deriv
  simp

theorem ax100_sigma_dr {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familySigma S (x,y,u)) (familyAffine S (x,y,r)) r := by
  have H := ax97_family_curve_sigma_derivative S ha hm hn (fun _ : ℝ => x) (fun _ : ℝ => y) (fun u : ℝ => u) r 0 0 1 (hasDerivAt_const r x) (hasDerivAt_const r y) (hasDerivAt_id r) hz
  apply H.congr_deriv
  simp

theorem ax100_affine_dx {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familyAffine S (u,y,r)) ((1/safeQ a (S.energy (x,y,r)) x)/(radialJac a x y (S.energy (x,y,r)))*(affineJac a x y (S.energy (x,y,r)))-(a x)^2/(safeQ a (S.energy (x,y,r)) x)) x := by
  have H := ax97_family_curve_affine_derivative S ha hm hn (fun u : ℝ => u) (fun _ : ℝ => y) (fun _ : ℝ => r) x 1 0 0 (hasDerivAt_id x) (hasDerivAt_const x y) (hasDerivAt_const x r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

theorem ax100_affine_dy {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familyAffine S (x,u,r)) ((-1/safeQ a (S.energy (x,y,r)) y)/(radialJac a x y (S.energy (x,y,r)))*(affineJac a x y (S.energy (x,y,r)))+(a y)^2/(safeQ a (S.energy (x,y,r)) y)) y := by
  have H := ax97_family_curve_affine_derivative S ha hm hn (fun _ : ℝ => x) (fun u : ℝ => u) (fun _ : ℝ => r) y 0 1 0 (hasDerivAt_const y x) (hasDerivAt_id y) (hasDerivAt_const y r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

theorem ax100_affine_dr {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => familyAffine S (x,y,u)) (1/(radialJac a x y (S.energy (x,y,r)))*(affineJac a x y (S.energy (x,y,r)))) r := by
  have H := ax97_family_curve_affine_derivative S ha hm hn (fun _ : ℝ => x) (fun _ : ℝ => y) (fun u : ℝ => u) r 0 0 1 (hasDerivAt_const r x) (hasDerivAt_const r y) (hasDerivAt_id r) hz
  apply H.congr_deriv
  simp [div_eq_mul_inv]

-- Metric norm of both endpoint covectors, using the exact admissible root.
theorem ax100_covector_eikonal (L q A e : ℝ) (hA : A≠0) (hq : q^2=1-e*A^2) :
    (-(L*q)^2+L^2)/A^2=e*L^2 := by
  apply (div_eq_iff (pow_ne_zero 2 hA)).2
  calc
    _ = L^2*(1-q^2) := by ring
    _ = _ := by rw [hq]; ring

theorem ax100_endpoint_eikonal_x {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    (-(deriv (fun u => familySigma S (u,y,r)) x)^2+
      (deriv (fun u => familySigma S (x,y,u)) r)^2)/(a x)^2=2*familySigma S (x,y,r) := by
  rw [(ax100_sigma_dx S ha hm hn x y r hz).deriv,(ax100_sigma_dr S ha hm hn x y r hz).deriv]
  have hA : a x≠0 := ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩
  have hb : |a x|≤M := ax97_shotTube_bound hz hm x (by rw [uIcc_of_le hz.2.1.le]; exact ⟨le_rfl,hz.2.1.le⟩)
  have hq := ax97_safeQ_exact_sq a (S.energy (x,y,r)) x M hb (S.admissible _ hz)
  have H := ax100_covector_eikonal (familyAffine S (x,y,r)) (safeQ a (S.energy (x,y,r)) x) (a x) (S.energy (x,y,r)) hA hq
  unfold familySigma shootingSigma
  calc
    _ = S.energy (x,y,r)*(familyAffine S (x,y,r))^2 := H
    _ = _ := by unfold familyAffine; ring

theorem ax100_endpoint_eikonal_y {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    (-(deriv (fun u => familySigma S (x,u,r)) y)^2+
      (deriv (fun u => familySigma S (x,y,u)) r)^2)/(a y)^2=2*familySigma S (x,y,r) := by
  rw [(ax100_sigma_dy S ha hm hn x y r hz).deriv,(ax100_sigma_dr S ha hm hn x y r hz).deriv]
  have hA : a y≠0 := ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩
  have hb : |a y|≤M := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  have hq := ax97_safeQ_exact_sq a (S.energy (x,y,r)) y M hb (S.admissible _ hz)
  have H := ax100_covector_eikonal (familyAffine S (x,y,r)) (safeQ a (S.energy (x,y,r)) y) (a y) (S.energy (x,y,r)) hA hq
  unfold familySigma shootingSigma
  calc
    _ = (-(familyAffine S (x,y,r)*safeQ a (S.energy (x,y,r)) y)^2+
      (familyAffine S (x,y,r))^2)/(a y)^2 := by ring
    _ = S.energy (x,y,r)*(familyAffine S (x,y,r))^2 := H
    _ = _ := by unfold familyAffine; ring

-- Exact conformal connection in a Cartesian spatial frame, contracted
-- along a radial curve. No arbitrary connection coefficients are assumed.
def gammaTime (H v w : ℝ) : ℝ := H*(v^2+w^2)
def gammaSpace (H v w : ℝ) : ℝ := 2*H*v*w

theorem ax100_metric_compatibility (a d v w : ℝ) (_ha : a≠0) :
    2*a*d*v*(-v^2+w^2)+a^2*(2*v*gammaTime (d/a) v w-2*w*gammaSpace (d/a) v w)=0 := by
  unfold gammaTime gammaSpace
  field_simp [_ha]
  ring

theorem ax100_momentum_compatibility (a d v w : ℝ) (_ha : a≠0) :
    2*a*d*v*w-a^2*gammaSpace (d/a) v w=0 := by
  unfold gammaSpace
  field_simp [_ha]
  ring

theorem ax100_radial_geodesic_energy (a eta v w : ℝ → ℝ) (t d : ℝ)
    (ha : a (eta t)≠0) (hA : HasDerivAt a d (eta t)) (he : HasDerivAt eta (v t) t)
    (hv : HasDerivAt v (-gammaTime (d/a (eta t)) (v t) (w t)) t)
    (hw : HasDerivAt w (-gammaSpace (d/a (eta t)) (v t) (w t)) t) :
    HasDerivAt (fun u => (a (eta u))^2*(-(v u)^2+(w u)^2)) 0 t := by
  have H := ((hA.comp t he).pow 2).mul ((hv.pow 2).neg.add (hw.pow 2))
  apply H.congr_deriv
  simp [Function.comp_apply,Pi.pow_apply]
  linear_combination ax100_metric_compatibility (a (eta t)) d (v t) (w t) ha

theorem ax100_radial_geodesic_momentum (a eta v w : ℝ → ℝ) (t d : ℝ)
    (ha : a (eta t)≠0) (hA : HasDerivAt a d (eta t)) (he : HasDerivAt eta (v t) t)
    (hw : HasDerivAt w (-gammaSpace (d/a (eta t)) (v t) (w t)) t) :
    HasDerivAt (fun u => (a (eta u))^2*w u) 0 t := by
  have H := ((hA.comp t he).pow 2).mul hw
  apply H.congr_deriv
  simp [Function.comp_apply,Pi.pow_apply]
  linear_combination ax100_momentum_compatibility (a (eta t)) d (v t) (w t) ha

-- Exact algebra of the geometric Hadamard transport operator in dimension 4.
def transport (s b u du : ℝ) : ℝ := 2*s*du+(b-4)*u

theorem ax100_transport_add (s b u v du dv : ℝ) :
    transport s b (u+v) (du+dv)=transport s b u du+transport s b v dv := by unfold transport; ring

theorem ax100_transport_product (s b u v du dv : ℝ) :
    transport s b (u*v) (du*v+u*dv)=v*transport s b u du+2*s*u*dv := by unfold transport; ring

theorem ax100_transport_square (s b u du : ℝ) (h : transport s b u du=0) :
    s*(2*u*du)+(b-4)*u^2=0 := by
  unfold transport at h
  linear_combination u*h

theorem ax100_transport_ratio (s b u v du dv : ℝ) (_hv : v≠0)
    (hu : transport s b u du=0) (hV : transport s b v dv=0) :
    s*((du*v-u*dv)/v^2)=0 := by
  unfold transport at hu hV
  have H : s*(du*v-u*dv)=0 := by linear_combination (v*hu-u*hV)/2
  rw [←mul_div_assoc,H,zero_div]

-- Pole and logarithmic coefficients from the exact chain rule, expressed
-- through the contracted derivatives of sigma and U. The eikonal equation
-- eliminates the cubic pole; the transport equation eliminates the double pole.
theorem ax100_pole_cancellation (σ u du boxσ gradσ P : ℝ) (hσ : σ≠0)
    (he : gradσ=2*σ) (ht : 2*du+(boxσ-4)*u=0) :
    P/σ-2*du/σ^2-u*boxσ/σ^2+2*u*gradσ/σ^3=P/σ := by
  rw [he]
  calc
    _ = P/σ-(2*du+(boxσ-4)*u)/σ^2 := by
      field_simp [hσ]
      ring
    _ = _ := by rw [ht,zero_div,sub_zero]

theorem ax100_log_cancellation (σ v dv boxσ gradσ P logσ : ℝ) (hσ : σ≠0)
    (he : gradσ=2*σ) :
    P*logσ+2*dv/σ+v*boxσ/σ-v*gradσ/σ^2=P*logσ+(2*dv+(boxσ-2)*v)/σ := by
  rw [he]
  field_simp [hσ]
  ring

theorem ax100_parametrix_pole (σ u du boxσ gradσ PU v dv PV logσ : ℝ) (hσ : σ≠0)
    (he : gradσ=2*σ) (ht : 2*du+(boxσ-4)*u=0)
    (hv : PU+2*dv+(boxσ-2)*v=0) :
    (PU/σ-2*du/σ^2-u*boxσ/σ^2+2*u*gradσ/σ^3)+
      (PV*logσ+2*dv/σ+v*boxσ/σ-v*gradσ/σ^2)=PV*logσ := by
  rw [ax100_pole_cancellation σ u du boxσ gradσ PU hσ he ht,
    ax100_log_cancellation σ v dv boxσ gradσ PV logσ hσ he]
  calc
    _ = PV*logσ+(PU+2*dv+(boxσ-2)*v)/σ := by ring
    _ = _ := by rw [hv,zero_div,add_zero]

-- Smooth null amplitude and determinant: exact normalization, positivity and
-- transport inherited from the actual affine integral, not from arbitrary U.

theorem ax100_null_transport (a : ℝ → ℝ) (ha : Continuous a) (x y d : ℝ)
    (hx : a x≠0) (hy : a y≠0) (hxy : y≠x) (hd : HasDerivAt a d y) :
    transport (primitive (fun t => (a t)^2) x y/(a y)^2)
      (2+2*primitive (fun t => (a t)^2) x y/(a y)^2*(d/a y+1/(y-x)))
      (nullAmplitude a x y) (deriv (nullAmplitude a x) y)=0 := by
  unfold transport
  have H := ax97_nullAmplitude_transport a ha x y d hx hy hxy hd
  linear_combination H

-- In a regular coordinate neighborhood, the pole-subtraction distribution
-- and its smooth remainder give every finite point-split limit along every
-- approach curve. This does not assert that the subtraction is the unique
-- geometric Hadamard parametrix.
theorem ax100_subtraction_path (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (K : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace)
    (x : avSpaceTime) (p : ℝ → avPairSpace) (t : ℝ)
    (hp : Tendsto p (𝓝 t) (𝓝 (ax46Diagonal x))) :
    SmoothDifference (avPairConformal g (avPairVacuum 0)) (geometricSubtraction (avPairWeight g) K) K ∧
    Tendsto (fun s => ∑ i ∈ Finset.range N, c i x*ax79SmoothJet (vs i) K (p s))
      (𝓝 t) (𝓝 (ax79LocalSplit N c vs K x)) :=
  ⟨ax94_distributional_subtraction g hg K hK, ax79_local_split_path N c vs K hK.1 x p t hp⟩

theorem ax100_null_affine_normalization (a : ℝ → ℝ) (x : ℝ) :
    endpointAverage a (fun t => (a t)^2) 1 0 x x=(a x)^2 := by
  rw [ax97_endpointAverage_diagonal,ax97_safeQ_zero_energy]
  norm_num

theorem ax100_null_radialJac_normalization (a : ℝ → ℝ) (x : ℝ) :
    endpointAverage a (fun t => (a t)^2) 3 0 x x/2=(a x)^2/2 := by
  rw [ax97_endpointAverage_diagonal,ax97_safeQ_zero_energy]
  norm_num

theorem ax100_null_affineJac_normalization (a : ℝ → ℝ) (x : ℝ) :
    endpointAverage a (fun t => (a t)^4) 3 0 x x/2=(a x)^4/2 := by
  rw [ax97_endpointAverage_diagonal,ax97_safeQ_zero_energy]
  norm_num

theorem ax100_null_affine_limit (a : ℝ → ℝ) (ha : Continuous a) (x : ℝ) :
    Tendsto (fun z : ℝ × ℝ => endpointAverage a (fun t => (a t)^2) 1 0 z.1 z.2)
      (𝓝 (x,x)) (𝓝 ((a x)^2)) := by
  have H := (ax97_endpointAverage_joint a (fun t => (a t)^2) ha (ha.pow 2) 1).comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ × ℝ => ((0:ℝ),z)))
  have h := H.continuousAt (x := (x,x))
  change Tendsto (fun z : ℝ × ℝ => endpointAverage a (fun t => (a t)^2) 1 0 z.1 z.2)
    (𝓝 (x,x)) (𝓝 (endpointAverage a (fun t => (a t)^2) 1 0 x x)) at h
  rwa [ax100_null_affine_normalization] at h

-- Rescaled radial mixed Hessian: diagonal limit of K/J can be obtained
-- without dividing by the vanishing endpoint separation.
theorem ax100_average_ratio (a : ℝ → ℝ) (x y e : ℝ) (hxy : y≠x)
    (hJ : endpointAverage a (fun t => (a t)^2) 3 e x y≠0) :
    affineJac a x y e/radialJac a x y e=
      endpointAverage a (fun t => (a t)^4) 3 e x y/endpointAverage a (fun t => (a t)^2) 3 e x y := by
  unfold affineJac radialJac
  rw [ax97_moment_interval_average,ax97_moment_interval_average]
  field_simp [sub_ne_zero.mpr hxy,hJ]

theorem ax100_average_ratio_diagonal (a : ℝ → ℝ) (x : ℝ) (ha : a x≠0) :
    endpointAverage a (fun t => (a t)^4) 3 0 x x/endpointAverage a (fun t => (a t)^2) 3 0 x x=(a x)^2 := by
  rw [ax97_endpointAverage_diagonal,ax97_endpointAverage_diagonal,ax97_safeQ_zero_energy]
  simp only [inv_one,one_pow,mul_one]
  field_simp [ha]

-- Point-split limit is insensitive to smooth cutoffs which agree on a germ.
theorem ax100_jet_germ (vs : List avPairSpace) (K J : avPairSpace → ℂ) (x : avPairSpace)
    (h : K =ᶠ[𝓝 x] J) : ax79SmoothJet vs K =ᶠ[𝓝 x] ax79SmoothJet vs J := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    obtain ⟨U,hUeq,hU,hx⟩ := mem_nhds_iff.mp ih
    filter_upwards [hU.mem_nhds hx] with y hy
    have he : ax79SmoothJet vs K =ᶠ[𝓝 y] ax79SmoothJet vs J :=
      Filter.Eventually.mono (hU.mem_nhds hy) hUeq
    change fderiv ℝ (ax79SmoothJet vs K) y v=fderiv ℝ (ax79SmoothJet vs J) y v
    rw [he.fderiv_eq]

theorem ax100_split_germ (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace)
    (K J : avPairSpace → ℂ) (x : avSpaceTime) (h : K =ᶠ[𝓝 (ax46Diagonal x)] J) :
    ax79LocalSplit N c vs K x=ax79LocalSplit N c vs J x := by
  unfold ax79LocalSplit
  apply Finset.sum_congr rfl
  intro i _
  rw [(ax100_jet_germ (vs i) K J (ax46Diagonal x) h).eq_of_nhds]

-- Differentiation of the unclipped root through an actual moving energy.
-- The local equality follows from strict admissibility and continuity, not
-- from a global smoothness assertion about max.
theorem ax100_root_moving_energy (a E : ℝ → ℝ) (u t d M : ℝ)
    (hb : |a u|≤M) (he : |E t|<energyRadius M) (hE : HasDerivAt E d t) :
    HasDerivAt (fun v => safeQ a (E v) u) (-d*(a u)^2/(2*safeQ a (E t) u)) t := by
  have hp : 0<1-E t*(a u)^2 := by linarith [ax97_admissible_radicand (a u) (E t) M hb he]
  have h := ((hasDerivAt_const t (1:ℝ)).sub (hE.mul_const ((a u)^2))).sqrt (ne_of_gt hp)
  have hq : safeQ a (E t) u=Real.sqrt (1-E t*(a u)^2) := by
    rw [ax97_safeQ_exact a (E t) u M hb he]
    simp [branchQ]
  have hd : HasDerivAt (fun v => Real.sqrt (1-E v*(a u)^2))
      (-d*(a u)^2/(2*safeQ a (E t) u)) t := by
    apply h.congr_deriv
    rw [hq]
    simp [Pi.sub_apply]
  apply hd.congr_of_eventuallyEq
  have hnear : ∀ᶠ v in 𝓝 t, |E v|<energyRadius M :=
    (continuous_abs.continuousAt.comp hE.continuousAt).eventually_lt continuousAt_const he
  filter_upwards [hnear] with v hv
  rw [ax97_safeQ_exact a (E v) u M hb hv]
  simp [branchQ]

theorem ax100_final_root_dx {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => safeQ a (S.energy (u,y,r)) y)
      (-((1/(safeQ a (S.energy (x,y,r)) x))/(radialJac a x y (S.energy (x,y,r))))*(a y)^2/(2*(safeQ a (S.energy (x,y,r)) y))) x := by
  have hb : |a y|≤M := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  exact ax100_root_moving_energy a (fun u => S.energy (u,y,r)) y x _ M hb (S.admissible _ hz)
    (ax100_energy_dx S ha hm hn x y r hz)

theorem ax100_final_root_dr {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => safeQ a (S.energy (x,y,u)) y)
      (-(1/(radialJac a x y (S.energy (x,y,r))))*(a y)^2/(2*(safeQ a (S.energy (x,y,r)) y))) r := by
  have hb : |a y|≤M := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  exact ax100_root_moving_energy a (fun u => S.energy (x,y,u)) y r _ M hb (S.admissible _ hz)
    (ax100_energy_dr S ha hm hn x y r hz)

theorem ax100_mixed00_actual {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (u,v,r)) y) (mixed00 (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (safeQ a (S.energy (x,y,r)) y) (a x) (a y)) x := by
  have H := ((ax100_affine_dx S ha hm hn x y r hz).neg.mul (ax100_final_root_dx S ha hm hn x y r hz))
  have H' : HasDerivAt (fun u => -familyAffine S (u,y,r)*safeQ a (S.energy (u,y,r)) y) (mixed00 (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (safeQ a (S.energy (x,y,r)) y) (a x) (a y)) x := by
    apply H.congr_deriv
    unfold mixed00
    have hJ := ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
    have hx := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) x)
    have hy := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) y)
    simp only [Pi.neg_apply]
    field_simp [hJ,hx,hy]
  apply H'.congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (u,y,r)) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 x, (u,y,r)∈shotTube a lo hi M :=
    (hc.continuousAt (x := x)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  filter_upwards [hnear] with u hu
  exact (ax100_sigma_dy S ha hm hn u y r hu).deriv

theorem ax100_mixed01_actual {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (x,v,u)) y) (-(mixed01 (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) y) (a y))) r := by
  have H := ((ax100_affine_dr S ha hm hn x y r hz).neg.mul (ax100_final_root_dr S ha hm hn x y r hz))
  have H' : HasDerivAt (fun u => -familyAffine S (x,y,u)*safeQ a (S.energy (x,y,u)) y) (-(mixed01 (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) y) (a y))) r := by
    apply H.congr_deriv
    unfold mixed01
    have hJ := ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
    have hy := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) y)
    simp only [Pi.neg_apply]
    field_simp [hJ,hy]
    ring
  apply H'.congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (x,y,u)) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 r, (x,y,u)∈shotTube a lo hi M :=
    (hc.continuousAt (x := r)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  filter_upwards [hnear] with u hu
  exact (ax100_sigma_dy S ha hm hn x y u hu).deriv

theorem ax100_mixed10_actual {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (u,y,v)) r) (mixed10 (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (a x)) x := by
  have H := (ax100_affine_dx S ha hm hn x y r hz)
  have H' : HasDerivAt (fun u => familyAffine S (u,y,r)) (mixed10 (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (a x)) x := by
    apply H.congr_deriv
    unfold mixed10
    have hJ := ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
    have hx := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) x)
    field_simp [hJ,hx]
  apply H'.congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (u,y,r)) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 x, (u,y,r)∈shotTube a lo hi M :=
    (hc.continuousAt (x := x)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  filter_upwards [hnear] with u hu
  exact (ax100_sigma_dr S ha hm hn u y r hu).deriv

theorem ax100_mixed11_actual {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (x,y,v)) u) (-(mixed11 (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))))) r := by
  have H := (ax100_affine_dr S ha hm hn x y r hz)
  have H' : HasDerivAt (fun u => familyAffine S (x,y,u)) (-(mixed11 (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))))) r := by
    apply H.congr_deriv
    unfold mixed11

    ring
  apply H'.congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (x,y,u)) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 r, (x,y,u)∈shotTube a lo hi M :=
    (hc.continuousAt (x := r)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)
  filter_upwards [hnear] with u hu
  exact (ax100_sigma_dr S ha hm hn x y u hu).deriv

theorem ax100_actual_mixed_det {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    -(deriv (fun u => deriv (fun v => familySigma S (u,v,r)) y) x)*(deriv (fun u => deriv (fun v => familySigma S (x,y,v)) u) r)+(deriv (fun u => deriv (fun v => familySigma S (x,v,u)) y) r)*(deriv (fun u => deriv (fun v => familySigma S (u,y,v)) r) x) =
      -(familyAffine S (x,y,r))*(a y)^2*(a x)^2/(2*(safeQ a (S.energy (x,y,r)) y)*(safeQ a (S.energy (x,y,r)) x)*(radialJac a x y (S.energy (x,y,r)))) := by
  rw [(ax100_mixed00_actual S ha hm hn x y r hz).deriv,
      (ax100_mixed01_actual S ha hm hn x y r hz).deriv,
      (ax100_mixed10_actual S ha hm hn x y r hz).deriv,
      (ax100_mixed11_actual S ha hm hn x y r hz).deriv]
  have hJ := ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
  have hx := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) x)
  have hy := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) y)
  have H := ax97_mixed_det (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (affineJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (safeQ a (S.energy (x,y,r)) y) (a x) (a y) hJ hx hy
  unfold mixedDet at H
  linear_combination H


def transverseRadius (r s : ℝ) : ℝ := Real.sqrt (r^2+s^2)

theorem ax100_transverse_radius_pos (r s : ℝ) (hr : 0<r) : 0<transverseRadius r s := by
  unfold transverseRadius
  apply Real.sqrt_pos.2
  nlinarith [pow_pos hr 2,sq_nonneg s]

theorem ax100_transverse_radius_axis (r : ℝ) (hr : 0<r) : transverseRadius r 0=r := by
  unfold transverseRadius
  simpa using Real.sqrt_sq hr.le

theorem ax100_transverse_radius_continuous (r : ℝ) : Continuous (transverseRadius r) := by
  unfold transverseRadius
  fun_prop

theorem ax100_transverse_radius_derivative (r s : ℝ) (hr : 0<r) :
    HasDerivAt (transverseRadius r) (s/transverseRadius r s) s := by
  have hp : 0<r^2+s^2 := by nlinarith [pow_pos hr 2,sq_nonneg s]
  have H := ((hasDerivAt_const s (r^2)).add ((hasDerivAt_id s).pow 2)).sqrt (ne_of_gt hp)
  apply H.congr_deriv
  unfold transverseRadius
  simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
  ring

theorem ax100_transverse_radius_derivative_axis (r : ℝ) (hr : 0<r) :
    HasDerivAt (transverseRadius r) 0 0 := by
  simpa only [zero_div] using ax100_transverse_radius_derivative r 0 hr

theorem ax100_transverse_direction_derivative_axis (r : ℝ) (hr : 0<r) :
    HasDerivAt (fun s => s/transverseRadius r s) (1/r) 0 := by
  have H := (hasDerivAt_id (0:ℝ)).div (ax100_transverse_radius_derivative_axis r hr)
    (ne_of_gt (ax100_transverse_radius_pos r 0 hr))
  apply H.congr_deriv
  rw [ax100_transverse_radius_axis r hr]
  simp only [id_eq,one_mul,mul_zero,sub_zero]
  field_simp [ne_of_gt hr]

theorem ax100_transverse_world_first {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r s : ℝ) (hr : 0<r) (hz : (x,y,transverseRadius r s)∈shotTube a lo hi M) :
    HasDerivAt (fun v => familySigma S (x,y,transverseRadius r v))
      (familyAffine S (x,y,transverseRadius r s)*(s/transverseRadius r s)) s := by
  exact (ax100_sigma_dr S ha hm hn x y (transverseRadius r s) hz).comp s
    (ax100_transverse_radius_derivative r s hr)

theorem ax100_transverse_world_second {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hr : 0<r) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (deriv (fun s => familySigma S (x,y,transverseRadius r s)))
      (familyAffine S (x,y,r)/r) 0 := by
  have hr0 := ax100_transverse_radius_axis r hr
  have hz0 : (x,y,transverseRadius r 0)∈shotTube a lo hi M := by rw [hr0]; exact hz
  have H := ((ax100_affine_dr S ha hm hn x y (transverseRadius r 0) hz0).comp 0
    (ax100_transverse_radius_derivative_axis r hr)).mul (ax100_transverse_direction_derivative_axis r hr)
  have H' : HasDerivAt (fun s => familyAffine S (x,y,transverseRadius r s)*(s/transverseRadius r s))
      (familyAffine S (x,y,r)/r) 0 := by
    apply H.congr_deriv
    simp [Function.comp_apply,hr0,div_eq_mul_inv]
  apply H'.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => (x,y,transverseRadius r s)) :=
    continuous_const.prodMk (continuous_const.prodMk (ax100_transverse_radius_continuous r))
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), (x,y,transverseRadius r s)∈shotTube a lo hi M :=
    (hc.continuousAt (x := 0)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz0)
  filter_upwards [hnear] with s hs
  exact (ax100_transverse_world_first S ha hm hn x y r s hr hs).deriv

-- The two transverse endpoint coordinates enter via their difference.
-- Therefore the genuine mixed transverse Hessian is minus the pure one.
theorem ax100_transverse_mixed {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hr : 0<r) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun s => deriv (fun t => familySigma S (x,y,transverseRadius r (s-t))) 0)
      (-(familyAffine S (x,y,r)/r)) 0 := by
  have H := (ax100_transverse_world_second S ha hm hn x y r hr hz).neg
  apply H.congr_of_eventuallyEq
  have hz0 : (x,y,transverseRadius r 0)∈shotTube a lo hi M := by
    rw [ax100_transverse_radius_axis r hr]; exact hz
  have hc : Continuous (fun s : ℝ => (x,y,transverseRadius r s)) :=
    continuous_const.prodMk (continuous_const.prodMk (ax100_transverse_radius_continuous r))
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), (x,y,transverseRadius r s)∈shotTube a lo hi M :=
    (hc.continuousAt (x := 0)).tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz0)
  filter_upwards [hnear] with s hs
  have harg : HasDerivAt (fun t : ℝ => s-t) (-1) 0 := by
    have H : HasDerivAt (fun t : ℝ => -t + s) (-1) 0 :=
      ((hasDerivAt_id (0:ℝ)).neg).add_const s
    rw [show (fun t : ℝ => s-t) = (fun t : ℝ => -t+s) by
      funext t
      ring]
    exact H
  have h0 := ax100_transverse_world_first S ha hm hn x y r s hr hs
  have h0' : HasDerivAt (fun v => familySigma S (x,y,transverseRadius r v))
      (familyAffine S (x,y,transverseRadius r s)*(s/transverseRadius r s)) ((fun t : ℝ => s-t) 0) := by
    simpa only [sub_zero] using h0
  have h := h0'.comp 0 harg
  have h' : HasDerivAt (fun t => familySigma S (x,y,transverseRadius r (s-t)))
      (-(familyAffine S (x,y,transverseRadius r s)*(s/transverseRadius r s))) 0 := by
    apply h.congr_deriv
    ring
  change deriv (fun t => familySigma S (x,y,transverseRadius r (s-t))) 0 =
    -deriv (fun t => familySigma S (x,y,transverseRadius r t)) s
  rw [h'.deriv,(ax100_transverse_world_first S ha hm hn x y r s hr hs).deriv]

-- Determinant of the actual radial/transverse coordinate block. The
-- remaining identification with a general coordinate-independent Hessian
-- is explicitly not asserted here.
def actualMixedBlock {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M) (x y r : ℝ) : ℝ :=
  (-(deriv (fun u => deriv (fun v => familySigma S (u,v,r)) y) x)*(deriv (fun u => deriv (fun v => familySigma S (x,y,v)) u) r)+(deriv (fun u => deriv (fun v => familySigma S (x,v,u)) y) r)*(deriv (fun u => deriv (fun v => familySigma S (u,y,v)) r) x))*(deriv (fun s => deriv (fun t => familySigma S (x,y,transverseRadius r (s-t))) 0) 0)^2

theorem ax100_actual_four_block {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hr : 0<r) (hz : (x,y,r)∈shotTube a lo hi M) :
    -actualMixedBlock S x y r/((a x)^4*(a y)^4)=
      vanVleckCandidate (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r))) (safeQ a (S.energy (x,y,r)) x) (safeQ a (S.energy (x,y,r)) y) (a x) (a y) r := by
  unfold actualMixedBlock
  rw [ax100_actual_mixed_det S ha hm hn x y r hz,(ax100_transverse_mixed S ha hm hn x y r hr hz).deriv]
  have hJ := ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
  have hx := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) x)
  have hy := ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) y)
  have ha' := ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩
  have hb' := ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩
  unfold vanVleckCandidate
  field_simp [hJ,hx,hy,ha',hb',ne_of_gt hr]

theorem ax100_actual_four_block_positive {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hr : 0<r) (hz : (x,y,r)∈shotTube a lo hi M) :
    0< -actualMixedBlock S x y r/((a x)^4*(a y)^4) := by
  rw [ax100_actual_four_block S ha hm hn x y r hr hz]
  exact ax97_vanVleck_positive _ _ _ _ _ _ _
    (ax97_affineLength_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
    (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn))
    (ax97_safeQ_pos a (S.energy (x,y,r)) x) (ax97_safeQ_pos a (S.energy (x,y,r)) y)
    (ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩)
    (ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩) (ne_of_gt hr)


end
end EBPGeometryA11

/-! A11: coercivity of sampled quadratic energies and a quantitative
reference-surplus bound. The continuum mode identification and ultraviolet
majorant are explicit hypotheses, not implicit assumptions about Hadamard states. -/
section SampledGrowthA11
open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable def qarA11ShiftObservable (K : ℝ × ℝ × ℝ) (e : ℝ) : ℝ × ℝ × ℝ :=
  (K.1-e,K.2.1,K.2.2-e)

theorem qar_a11_trace_positive (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    0<qarA8Trace K := by
  exact add_pos hK.1 (SAP.positive_second hK)

theorem qar_a11_shift_det (K : ℝ × ℝ × ℝ) (e : ℝ) :
    qarA8Det (qarA11ShiftObservable K e)=qarA8Det K-e*qarA8Trace K+e^2 := by
  unfold qarA11ShiftObservable qarA8Det qarA8Trace
  dsimp only
  ring

theorem qar_a11_shift_pair (K C : ℝ × ℝ × ℝ) (e : ℝ) :
    qarA9Pair (qarA11ShiftObservable K e) C=qarA9Pair K C-e*qarA8Trace C := by
  unfold qarA11ShiftObservable qarA9Pair qarA8Trace
  dsimp only
  ring

theorem qar_a11_observable_coercive (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    ∃ e : ℝ, 0<e ∧ qarA8Positive (qarA11ShiftObservable K e) := by
  have hu : 0<K.1 := hK.1
  have hd : 0<qarA8Det K := hK.2
  have ht := qar_a11_trace_positive K hK
  let e := min (K.1/2) (qarA8Det K/(2*qarA8Trace K))
  have he : 0<e := lt_min (by positivity) (div_pos hd (by positivity))
  have he1 : e≤K.1/2 := min_le_left _ _
  have he2 : e≤qarA8Det K/(2*qarA8Trace K) := min_le_right _ _
  have he3 : e*(2*qarA8Trace K)≤qarA8Det K := (le_div_iff₀ (by positivity)).mp he2
  refine ⟨e,he,?_⟩
  constructor
  · change 0<K.1-e
    linarith
  · change 0<qarA8Det (qarA11ShiftObservable K e)
    rw [qar_a11_shift_det]
    nlinarith [sq_nonneg e]

theorem qar_a11_pair_trace_lower (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    ∃ e : ℝ, 0<e ∧ ∀ C : ℝ × ℝ × ℝ, qarA8Positive C →
      e*qarA8Trace C≤qarA9Pair K C := by
  obtain ⟨e,he,hshift⟩ := qar_a11_observable_coercive K hK
  refine ⟨e,he,fun C hC => ?_⟩
  have h := qar_a9_pair_positive _ C hshift hC
  rw [qar_a11_shift_pair] at h
  linarith

theorem qar_a11_sampled_hyperbolic_growth (a b c d : ℝ) (K C : ℝ × ℝ × ℝ)
    (hd : a*d-b*c=1) (hg : 4<(a+d)^2) (hK : qarA8Positive K) (hC : qarA8Positive C) :
    ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n : ℕ, A*R^n≤qarA9Pair K (qarA8Orbit a b c d C n) := by
  obtain ⟨e,he,h⟩ := qar_a11_pair_trace_lower K hK
  obtain ⟨A,R,hA,hR,hg'⟩ := qar_a8_hyperbolic_trace_growth a b c d C hd hg hC
  refine ⟨e*A,R,mul_pos he hA,hR,fun n => ?_⟩
  calc
    (e*A)*R^n = e*(A*R^n) := by ring
    _ ≤ e*qarA8Trace (qarA8Orbit a b c d C n) := mul_le_mul_of_nonneg_left (hg' n) he.le
    _ ≤ _ := h _ (qar_a8_orbit_positive a b c d C hd hC n)

theorem qar_a11_integrated_hyperbolic_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (K : X → ℝ × ℝ × ℝ) (C : ℝ × ℝ × ℝ)
    (a b c d : ℝ) (hd : a*d-b*c=1) (hg : 4<(a+d)^2) (hC : qarA8Positive C)
    (h1 : IntegrableOn (fun x => (K x).1) S μ)
    (h2 : IntegrableOn (fun x => (K x).2.1) S μ)
    (h3 : IntegrableOn (fun x => (K x).2.2) S μ)
    (hK : qarA8Positive (qarA10IntegratedObservable μ S K)) :
    ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n : ℕ,
      A*R^n≤∫ x in S, qarA9Pair (K x) (qarA8Orbit a b c d C n) ∂μ := by
  obtain ⟨A,R,hA,hR,h⟩ := qar_a11_sampled_hyperbolic_growth a b c d _ C hd hg hK hC
  refine ⟨A,R,hA,hR,fun n => ?_⟩
  rw [qar_a10_integrated_pair μ S K _ h1 h2 h3]
  exact h n

-- Exact rationalization of the surplus of a pure reference state in
-- reference-adapted symplectic coordinates. H is half the trace and D
-- is the squared norm of the traceless part of the sampled observable.
noncomputable def qarA11HalfTrace (K : ℝ × ℝ × ℝ) : ℝ := qarA8Trace K/2
noncomputable def qarA11OffDiagonalSq (K : ℝ × ℝ × ℝ) : ℝ :=
  ((K.1-K.2.2)/2)^2+K.2.1^2

theorem qar_a11_offdiag_nonnegative (K : ℝ × ℝ × ℝ) : 0≤qarA11OffDiagonalSq K := by
  unfold qarA11OffDiagonalSq
  positivity

theorem qar_a11_reference_discriminant (K : ℝ × ℝ × ℝ) :
    qarA11HalfTrace K ^ 2-qarA8Det K=qarA11OffDiagonalSq K := by
  unfold qarA11HalfTrace qarA8Trace qarA8Det qarA11OffDiagonalSq
  ring

theorem qar_a11_reference_floor_le (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    Real.sqrt (qarA8Det K)≤qarA11HalfTrace K := by
  have h := qar_a11_reference_discriminant K
  have hd := qar_a11_offdiag_nonnegative K
  have hs : (Real.sqrt (qarA8Det K))^2 = qarA8Det K := Real.sq_sqrt hK.2.le
  have ht : 0<qarA11HalfTrace K := div_pos (qar_a11_trace_positive K hK) (by norm_num)
  by_contra! hn
  have hm := mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg ht (Real.sqrt_nonneg (qarA8Det K)))
  nlinarith

theorem qar_a11_reference_surplus_exact (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    qarA11HalfTrace K-Real.sqrt (qarA8Det K)=
      qarA11OffDiagonalSq K/(qarA11HalfTrace K+Real.sqrt (qarA8Det K)) := by
  have ht : 0<qarA11HalfTrace K := div_pos (qar_a11_trace_positive K hK) (by norm_num)
  apply (eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg ht (Real.sqrt_nonneg _)))).2
  calc
    _ = qarA11HalfTrace K^2-(Real.sqrt (qarA8Det K))^2 := by ring
    _ = _ := by
      have hs : (Real.sqrt (qarA8Det K))^2 = qarA8Det K := Real.sq_sqrt hK.2.le
      rw [hs,qar_a11_reference_discriminant]

theorem qar_a11_reference_surplus_upper (K : ℝ × ℝ × ℝ) (hK : qarA8Positive K) :
    qarA11HalfTrace K-Real.sqrt (qarA8Det K)≤qarA11OffDiagonalSq K/qarA11HalfTrace K := by
  have ht : 0<qarA11HalfTrace K := div_pos (qar_a11_trace_positive K hK) (by norm_num)
  rw [qar_a11_reference_surplus_exact K hK]
  exact div_le_div_of_nonneg_left (qar_a11_offdiag_nonnegative K) ht (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem qar_a11_reference_pair (K : ℝ × ℝ × ℝ) :
    qarA9Pair K (1/2,0,1/2)=qarA11HalfTrace K := by
  change K.1*(1/2)+2*K.2.1*0+K.2.2*(1/2)=(K.1+K.2.2)/2
  ring

theorem qar_a11_reference_relative_lower (K C : ℝ × ℝ × ℝ)
    (hK : qarA8Positive K) (hC : qarA8Positive C) (hu : 1/4≤qarA8Det C) :
    -(qarA11OffDiagonalSq K/qarA11HalfTrace K)≤qarA9Pair K C-qarA11HalfTrace K := by
  linarith [qar_a9_pair_uncertainty_floor K C hK hC hu,qar_a11_reference_surplus_upper K hK]

theorem qar_a11_reference_majorant_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (K C : X → ℝ × ℝ × ℝ) (G : X → ℝ)
    (hK : ∀ x∈S, qarA8Positive (K x)) (hC : ∀ x∈S, qarA8Positive (C x))
    (hu : ∀ x∈S, 1/4≤qarA8Det (C x))
    (hG : IntegrableOn G S μ)
    (hF : IntegrableOn (fun x => qarA9Pair (K x) (C x)-qarA11HalfTrace (K x)) S μ)
    (hdom : ∀ x∈S, qarA11OffDiagonalSq (K x)/qarA11HalfTrace (K x)≤G x) :
    -(∫ x in S,G x ∂μ)≤∫ x in S, qarA9Pair (K x) (C x)-qarA11HalfTrace (K x) ∂μ := by
  apply qar_a9_relative_integral_floor μ S hS _ G hF hG
  intro x hx
  exact (neg_le_neg (hdom x hx)).trans (qar_a11_reference_relative_lower _ _ (hK x hx) (hC x hx) (hu x hx))

end SampledGrowthA11

/-! A11: a rational family with a single real pole and no polynomial
part beyond an arbitrary base profile. The reciprocal change of parameter
reduces all Laurent coefficients to the certified polynomial rigidity. -/
section ReciprocalRigidityA11
open Set

theorem qar_a11_reciprocal_injective (p : ℝ) : Function.Injective (fun x : ℝ => (x-p)⁻¹) := by
  intro x y h
  have h' := congrArg (fun z : ℝ => z⁻¹) h
  simp only [inv_inv] at h'
  linarith

theorem qar_a11_reciprocal_fibers (p y : ℝ) : {x : ℝ | (x-p)⁻¹=y}.Countable := by
  apply (Set.countable_singleton (p+y⁻¹)).mono
  intro x hx
  change (x-p)⁻¹=y at hx
  have h := congrArg (fun z : ℝ => z⁻¹) hx
  simp only [inv_inv] at h
  exact Set.mem_singleton_iff.mpr (by linarith)

theorem qar_a11_single_pole_rigidity (a : ℕ → ℝ → ℝ) (d : ℕ) (p : ℝ) (b : ℝ → ℝ)
    (S : Set ℝ) (hS : ¬ S.Countable)
    (h : ∀ x∈S, qarA6Tail (fun t => qarA6RealProfile a d ((x-p)⁻¹) t+b x)) :
    ∀ k, 0<k → k≤d → ∀ t, a k t=a k 0 :=
  qar_a6_poly_reparam_rigidity a d (fun x => (x-p)⁻¹) b (qar_a11_reciprocal_fibers p) S hS h

end ReciprocalRigidityA11

/-! Combine the sampled observable with energy-band integration. The
continuum identification of the integral with the renormalized stress is
not used without an explicit equality. -/
section SampledBandA11
open MeasureTheory Set Filter Topology

noncomputable def qarA11SampledOrbit {X : Type*} (a b c d : X → ℝ)
    (K C : X → ℝ × ℝ × ℝ) (n : ℕ) (x : X) : ℝ :=
  qarA9Pair (K x) (qarA8Orbit (a x) (b x) (c x) (d x) (C x) n)

theorem qar_a11_sampled_band_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (hμ : μ S≠0) (hfin : μ S≠⊤)
    (a b c d : X → ℝ) (K C : X → ℝ × ℝ × ℝ)
    (hd : ∀ x∈S, a x*d x-b x*c x=1) (hg : ∀ x∈S, 4<(a x+d x)^2)
    (hK : ∀ x∈S, qarA8Positive (K x)) (hC : ∀ x∈S, qarA8Positive (C x))
    (hm : ∀ n, Measurable (qarA11SampledOrbit a b c d K C n))
    (hi : ∀ n, IntegrableOn (qarA11SampledOrbit a b c d K C n) S μ) :
    ∃ A R : ℝ, 0<A ∧ 1<R ∧ ∀ n, A*R^n≤∫ x in S, qarA11SampledOrbit a b c d K C n x ∂μ := by
  apply qar_a8_integrated_exponential_growth μ _ hm S hS hμ hfin hi
  · intro n x hx
    exact (qar_a9_pair_positive _ _ (hK x hx)
      (qar_a8_orbit_positive _ _ _ _ _ (hd x hx) (hC x hx) n)).le
  · intro x hx
    exact qar_a11_sampled_hyperbolic_growth _ _ _ _ _ _ (hd x hx) (hg x hx) (hK x hx) (hC x hx)

theorem qar_a11_sampled_relative_uniform {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (a b c d : X → ℝ)
    (K C : X → ℝ × ℝ × ℝ) (G : X → ℝ)
    (hd : ∀ x∈S, a x*d x-b x*c x=1) (hK : ∀ x∈S, qarA8Positive (K x))
    (hC : ∀ x∈S, qarA8Positive (C x)) (hu : ∀ x∈S, 1/4≤qarA8Det (C x))
    (hG : IntegrableOn G S μ)
    (hi : ∀ n, IntegrableOn (fun x => qarA11SampledOrbit a b c d K C n x-qarA11HalfTrace (K x)) S μ)
    (hdom : ∀ x∈S, qarA11OffDiagonalSq (K x)/qarA11HalfTrace (K x)≤G x) :
    ∀ n, -(∫ x in S,G x ∂μ)≤∫ x in S, qarA11SampledOrbit a b c d K C n x-qarA11HalfTrace (K x) ∂μ := by
  intro n
  exact qar_a11_reference_majorant_integral μ S hS K
    (fun x => qarA8Orbit (a x) (b x) (c x) (d x) (C x) n) G hK
    (fun x hx => qar_a8_orbit_positive _ _ _ _ _ (hd x hx) (hC x hx) n)
    (fun x hx => qar_a8_orbit_uncertainty _ _ _ _ _ (hd x hx) (hu x hx) n)
    hG (hi n) hdom

theorem qar_a11_sampled_cutoff_floor {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : ℕ → Set X) (a b c d : X → ℝ)
    (K C : X → ℝ × ℝ × ℝ) (G : X → ℝ) (L : ℕ → ℝ) (B : ℝ)
    (hS : ∀ k, MeasurableSet (S k))
    (hd : ∀ k x, x∈S k → a x*d x-b x*c x=1)
    (hK : ∀ k x, x∈S k → qarA8Positive (K x))
    (hC : ∀ k x, x∈S k → qarA8Positive (C x))
    (hu : ∀ k x, x∈S k → 1/4≤qarA8Det (C x))
    (hG : ∀ k, IntegrableOn G (S k) μ)
    (hi : ∀ n k, IntegrableOn (fun x => qarA11SampledOrbit a b c d K C n x-qarA11HalfTrace (K x)) (S k) μ)
    (hdom : ∀ k x, x∈S k → qarA11OffDiagonalSq (K x)/qarA11HalfTrace (K x)≤G x)
    (hB : ∀ k, (∫ x in S k,G x ∂μ)≤B)
    (hlim : ∀ n, Tendsto (fun k => ∫ x in S k, qarA11SampledOrbit a b c d K C n x-qarA11HalfTrace (K x) ∂μ) atTop (𝓝 (L n))) :
    ∀ n, -B≤L n := by
  intro n
  apply qar_a9_cutoff_limit_floor _ _ _ (hlim n)
  intro k
  exact (neg_le_neg (hB k)).trans (qar_a11_sampled_relative_uniform μ (S k) (hS k) a b c d K C G
    (hd k) (hK k) (hC k) (hu k) (hG k) (fun j => hi j k) (hdom k) n)

-- A fixed reference subtraction on the growing band is harmless; the
-- remainder is allowed to be a continuum cutoff limit with a lower bound.
theorem qar_a11_sampled_balance_obstruction (F G P : ℕ → ℝ) (A R J B : ℝ)
    (hA : 0<A) (hR : 1<R) (hF : ∀ n,A*R^n≤F n)
    (hG : ∀ n,-B≤G n) (hP : ∀ n,P n=P 0) :
    ¬ ∀ n,F n-J+G n=P n := by
  intro h
  apply qar_a9_relative_backreaction_obstruction F (fun n => G n-J) P A R (B+J) hA hR hF
    (fun n => by linarith [hG n]) hP
  intro n
  have H := h n

  linarith

end SampledBandA11



/-! A12: EBP transport, local geometric subtraction and finite Hadamard recursion. -/
section EBPTransportA12
open MeasureTheory Set Filter Topology
open scoped Topology SchwartzMap ENNReal BigOperators FourierTransform
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 2000000
noncomputable section

theorem ax84_separation_diagonal (x : avSpaceTime) : separation (ax46Diagonal x) = 0 := by
  change x-x=0
  exact sub_self _

noncomputable def scale4 (A B C D t _r : ℝ) : ℝ :=
  ((A * t) + (B * (t)^2) + (C * (t)^3) + (D * (t)^4) + 1)

noncomputable def factor4 (A B C D t r : ℝ) : ℝ :=
  (((-1/180) * (A)^4 * (r)^2) + ((1/180) * r * (A)^4 * (t)^2) + ((1/60) * B * (A)^2 * (r)^2) + ((-1/60) * B * r * (A)^2 * (t)^2) + ((1/12) * r * (A)^2) + ((1/4) * (A)^2 * (t)^2) + ((1/6) * A * B * r * t) + ((1/3) * A * B * (t)^3) + ((3/20) * A * C * r * (t)^2) + ((1/4) * A * C * (t)^4) + (A * t) + ((4/45) * r * (B)^2 * (t)^2) + ((1/9) * (B)^2 * (t)^4) + ((2/3) * B * (t)^2) + ((1/2) * C * (t)^3) + ((2/5) * D * (t)^4) + 1)

noncomputable def quotient2 (A B C D t r : ℝ) : ℝ :=
  (((11/1440) * r * (A)^4) + ((-1/480) * (A)^4 * (t)^2) + ((-1/30) * B * r * (A)^2) + ((1/60) * B * (A)^2 * (t)^2) + ((1/12) * A * B * t) + ((1/20) * A * C * r) + ((1/10) * A * C * (t)^2) + ((1/40) * r * (B)^2) + ((13/360) * (B)^2 * (t)^2) + ((1/6) * B) + ((1/4) * C * t) + ((3/10) * D * (t)^2))

noncomputable def regularRemainder (A B C D t r : ℝ) : ℝ :=
  -quotient2 A B C D t r/(scale4 A B C D t r*factor4 A B C D t r)

theorem ax94_scale4_origin (A B C D : ℝ) : scale4 A B C D 0 0 = 1 := by
  norm_num [scale4]

theorem ax94_factor4_origin (A B C D : ℝ) : factor4 A B C D 0 0 = 1 := by
  norm_num [factor4]

theorem ax94_scale4_smooth (A B C D : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun p : ℝ × ℝ => scale4 A B C D p.1 p.2) := by
  unfold scale4
  fun_prop

theorem ax94_factor4_smooth (A B C D : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun p : ℝ × ℝ => factor4 A B C D p.1 p.2) := by
  unfold factor4
  fun_prop

theorem ax94_quotient2_smooth (A B C D : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun p : ℝ × ℝ => quotient2 A B C D p.1 p.2) := by
  unfold quotient2
  fun_prop

theorem ax94_regular_smooth_at (A B C D : ℝ) (p : ℝ × ℝ) (ha : scale4 A B C D p.1 p.2≠0) (hF : factor4 A B C D p.1 p.2≠0) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ℝ × ℝ => regularRemainder A B C D z.1 z.2) p := by
  unfold regularRemainder
  exact (ax94_quotient2_smooth A B C D).contDiffAt.neg.div
    ((ax94_scale4_smooth A B C D).mul (ax94_factor4_smooth A B C D)).contDiffAt (mul_ne_zero ha hF)

noncomputable def pairJetCoordinates (q : avPairSpace) : ℝ × ℝ :=
  (timeProjection (separation q),‖spaceProjection (separation q)‖^2)

noncomputable def pairJetRemainder (A B C D : ℝ) (q : avPairSpace) : ℂ :=
  (regularRemainder A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2 : ℂ)/(4*(Real.pi:ℂ)^2)

theorem ax94_pair_coordinates_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) pairJetCoordinates := by
  exact (timeProjection.contDiff.comp ax85c_separation_smooth).prodMk
    ((spaceProjection.contDiff.comp ax85c_separation_smooth).norm_sq ℝ)

theorem ax94_pair_coordinates_diagonal (x : avSpaceTime) : pairJetCoordinates (ax46Diagonal x)=(0,0) := by
  unfold pairJetCoordinates
  rw [ax84_separation_diagonal]
  simp

theorem ax94_pair_remainder_smooth_at (A B C D : ℝ) (q : avPairSpace)
    (ha : scale4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2≠0)
    (hF : factor4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2≠0) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (pairJetRemainder A B C D) q := by
  have h := (ax94_regular_smooth_at A B C D (pairJetCoordinates q) ha hF).comp q ax94_pair_coordinates_smooth.contDiffAt
  unfold pairJetRemainder
  rw [show (fun q : avPairSpace => (regularRemainder A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2 : ℂ)/(4*(Real.pi:ℂ)^2)) =
    (fun q => (regularRemainder A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2 : ℂ)*(4*(Real.pi:ℂ)^2)⁻¹) from funext (fun _ => div_eq_mul_inv _ _)]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q h).mul contDiffAt_const

theorem ax94_local_rational_extension (A B C D : ℝ) (x : avSpaceTime) :
    ∃ (K : avPairSpace → ℂ) (r : ℝ), 0<r ∧ Function.HasTemperateGrowth K ∧
      ∀ q∈Metric.closedBall (ax46Diagonal x) r, K q=pairJetRemainder A B C D q := by
  let p := ax46Diagonal x
  let F := fun q : avPairSpace => scale4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2 *
    factor4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2
  have hFc : Continuous F := ((ax94_scale4_smooth A B C D).continuous.comp ax94_pair_coordinates_smooth.continuous).mul
    ((ax94_factor4_smooth A B C D).continuous.comp ax94_pair_coordinates_smooth.continuous)
  have hp : F p≠0 := by
    dsimp [F,p]
    rw [ax94_pair_coordinates_diagonal]
    change scale4 A B C D 0 0 * factor4 A B C D 0 0≠0
    rw [ax94_scale4_origin,ax94_factor4_origin,one_mul]
    exact one_ne_zero
  have ho : IsOpen {q : avPairSpace | F q≠0} := isOpen_ne_fun hFc continuous_const
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp ho p hp
  let b : ContDiffBump p := ⟨R/4,R/2,by positivity,by linarith⟩
  let K := fun q : avPairSpace => (b q:ℂ)*pairJetRemainder A B C D q
  have hb : HasCompactSupport (fun q => (b q:ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall p (R/2)) (isCompact_closedBall _ _)
    intro q hq
    have hq' : q∈Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hq (by change (b q:ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hq'
    exact Metric.ball_subset_closedBall hq'
  have hKc : HasCompactSupport K := hb.mul_right
  have hts : tsupport (fun q => (b q:ℂ)) ⊆ Metric.closedBall p (R/2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro q hq
    have hq' : q∈Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hq (by change (b q:ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hq'
    exact Metric.ball_subset_closedBall hq'
  have hKs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q∈tsupport (fun y => (b y:ℂ))
    · have hqR : q∈Metric.ball p R := by
        have hh := hts hq
        rw [Metric.mem_closedBall] at hh
        rw [Metric.mem_ball]
        linarith
      have hne : F q≠0 := hRU hqR
      have ha : scale4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2≠0 := by
        intro hz
        exact hne (by unfold F; rw [hz,zero_mul])
      have hF : factor4 A B C D (pairJetCoordinates q).1 (pairJetCoordinates q).2≠0 := by
        intro hz
        exact hne (by unfold F; rw [hz,mul_zero])
      exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul (ax94_pair_remainder_smooth_at A B C D q ha hF)
    · apply (contDiff_const (c := (0:ℂ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with y hy
      have hz : (b y:ℂ)=0 := image_eq_zero_of_notMem_tsupport (f := fun y : avPairSpace => (b y:ℂ)) hy
      simp [K,hz]
  refine ⟨K,R/4,by positivity,hKc.hasTemperateGrowth hKs,?_⟩
  intro q hq
  change (b q:ℂ)*pairJetRemainder A B C D q=pairJetRemainder A B C D q
  rw [b.one_of_mem_closedBall hq]
  simp

noncomputable def extendedNullAmplitude (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  endpointAverage a (fun t => (a t)^2) 1 0 x y / (a x*a y)

theorem ax98_null_extension_offdiag (a : ℝ → ℝ) (x y : ℝ)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hxy : y ≠ x) :
    extendedNullAmplitude a x y = nullAmplitude a x y := by
  have h := ax97_moment_interval_average a (fun t => (a t)^2) 1 0 x y
  rw [ax97_moment_zero_energy] at h
  unfold extendedNullAmplitude nullAmplitude
  rw [h]
  field_simp [hx,hy,sub_ne_zero.mpr hxy]

theorem ax98_primitive_reverse (g : ℝ → ℝ) (hg : Continuous g) (x y : ℝ) :
    primitive g y x = -primitive g x y := by
  have h := ax97_primitive_add g hg x y x
  rw [ax97_primitive_diagonal] at h
  linarith

theorem ax101_null_block {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y : ℝ) (hz : (x,y,y-x)∈shotTube a lo hi M) :
    -actualMixedBlock S x y (y-x)/((a x)^4*(a y)^4) = (nullAmplitude a x y)^2 := by
  have hr : 0<y-x := sub_pos.mpr hz.2.1
  have he := ax97_family_energy_null S ha hm hn (x,y,y-x) hz rfl
  have hx := ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩
  have hy := ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩
  have hL := ne_of_gt (ax97_affineLength_pos a ha x y 0 hz.2.1 (ax97_shotTube_nonzero hz hn))
  rw [ax100_actual_four_block S ha hm hn x y (y-x) hr hz]
  unfold familyAffine
  rw [he,ax97_radialJac_null,ax97_safeQ_zero_energy,ax97_safeQ_zero_energy]
  rw [ax97_vanVleck_null _ _ _ _ hL hx hy (ne_of_gt hr),ax97_affineLength_null]
  rfl

theorem ax101_null_block_extended {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y : ℝ) (hz : (x,y,y-x)∈shotTube a lo hi M) :
    -actualMixedBlock S x y (y-x)/((a x)^4*(a y)^4) = (extendedNullAmplitude a x y)^2 := by
  rw [ax101_null_block S ha hm hn x y hz,ax98_null_extension_offdiag a x y
    (ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩)
    (ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩) (ne_of_gt hz.2.1)]

-- Cancel the endpoint separation before passing to coincidence.  This
-- construction uses the full energy parameter, not only the null ray.

def normalizedBlock (a : ℝ → ℝ) (e x y : ℝ) : ℝ :=
  (endpointAverage a (fun t => (a t)^2) 1 e x y)^3 /
    (safeQ a e x * safeQ a e y * endpointAverage a (fun t => (a t)^2) 3 e x y *
      (a x)^2 * (a y)^2 * (endpointAverage a (fun _ => 1) 1 e x y)^2)

theorem ax101_normalized_diagonal (a : ℝ → ℝ) (e x : ℝ) (hx : a x≠0) :
    normalizedBlock a e x x=1 := by
  unfold normalizedBlock
  simp only [ax97_endpointAverage_diagonal,one_mul,pow_one]
  field_simp [hx,ne_of_gt (ax97_safeQ_pos a e x)]

theorem ax101_normalized_den_diagonal (a : ℝ → ℝ) (e x : ℝ) (hx : a x≠0) :
    safeQ a e x * safeQ a e x * endpointAverage a (fun t => (a t)^2) 3 e x x *
      (a x)^2 * (a x)^2 * (endpointAverage a (fun _ => 1) 1 e x x)^2 ≠ 0 := by
  simp only [ax97_endpointAverage_diagonal,one_mul,pow_one]
  have hq := ne_of_gt (ax97_safeQ_pos a e x)
  simp [hq,hx]

theorem ax101_normalized_continuousAt (a : ℝ → ℝ) (ha : Continuous a) (e x : ℝ) (hx : a x≠0) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => normalizedBlock a z.1 z.2.1 z.2.2) (e,x,x) := by
  have hL := ax97_endpointAverage_joint a (fun t => (a t)^2) ha (ha.pow 2) 1
  have hJ := ax97_endpointAverage_joint a (fun t => (a t)^2) ha (ha.pow 2) 3
  have hR := ax97_endpointAverage_joint a (fun _ => 1) ha continuous_const 1
  have hQx := (ax97_safeQ_joint a ha).comp (continuous_fst.prodMk continuous_snd.fst : Continuous (fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)))
  have hQy := (ax97_safeQ_joint a ha).comp (continuous_fst.prodMk continuous_snd.snd : Continuous (fun z : ℝ × ℝ × ℝ => (z.1,z.2.2)))
  have hA := (ha.comp (continuous_snd.fst : Continuous (fun z : ℝ × ℝ × ℝ => z.2.1))).pow 2
  have hB := (ha.comp (continuous_snd.snd : Continuous (fun z : ℝ × ℝ × ℝ => z.2.2))).pow 2
  unfold normalizedBlock
  exact (hL.pow 3).continuousAt.div (((((hQx.mul hQy).mul hJ).mul hA).mul hB).mul (hR.pow 2)).continuousAt
    (ax101_normalized_den_diagonal a e x hx)

theorem ax101_normalized_limit (a : ℝ → ℝ) (ha : Continuous a) (e x : ℝ) (hx : a x≠0) :
    Tendsto (fun z : ℝ × ℝ × ℝ => normalizedBlock a z.1 z.2.1 z.2.2) (𝓝 (e,x,x)) (𝓝 1) := by
  have h := ax101_normalized_continuousAt a ha e x hx
  change Tendsto (fun z : ℝ × ℝ × ℝ => normalizedBlock a z.1 z.2.1 z.2.2) (𝓝 (e,x,x)) (𝓝 (normalizedBlock a e x x)) at h
  rwa [ax101_normalized_diagonal a e x hx] at h

theorem ax101_normalized_candidate (a : ℝ → ℝ) (e x y : ℝ) (hxy : y≠x)
    (hJ : endpointAverage a (fun t => (a t)^2) 3 e x y≠0)
    (hR : endpointAverage a (fun _ => 1) 1 e x y≠0) (hx : a x≠0) (hy : a y≠0) :
    vanVleckCandidate (affineLength a x y e) (radialJac a x y e)
      (safeQ a e x) (safeQ a e y) (a x) (a y) (radialEndpoint a x y e) = normalizedBlock a e x y := by
  unfold vanVleckCandidate affineLength radialJac radialEndpoint normalizedBlock
  simp only [ax97_moment_interval_average]
  field_simp [sub_ne_zero.mpr hxy,hJ,hR,hx,hy,ne_of_gt (ax97_safeQ_pos a e x),ne_of_gt (ax97_safeQ_pos a e y)]

-- The normalized extension agrees with the actual coordinate block on
-- the existing open shooting tube, not merely with an abstract formula.

theorem ax101_actual_normalized {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hr : 0<r) (hz : (x,y,r)∈shotTube a lo hi M) :
    -actualMixedBlock S x y r/((a x)^4*(a y)^4) = normalizedBlock a (S.energy (x,y,r)) x y := by
  have hx := ax97_shotTube_nonzero hz hn x ⟨le_rfl,hz.2.1.le⟩
  have hy := ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩
  have hJ : endpointAverage a (fun t => (a t)^2) 3 (S.energy (x,y,r)) x y≠0 := by
    intro h
    have hp := ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn)
    unfold radialJac at hp
    rw [ax97_moment_interval_average,h,mul_zero,zero_div] at hp
    exact (lt_irrefl 0) hp
  have hiR := S.inverse (x,y,r) hz
  have hR : endpointAverage a (fun _ => 1) 1 (S.energy (x,y,r)) x y≠0 := by
    intro h
    change radialEndpoint a x y (S.energy (x,y,r))=r at hiR
    unfold radialEndpoint at hiR
    rw [ax97_moment_interval_average,h,mul_zero] at hiR
    exact (ne_of_gt hr) hiR.symm
  rw [ax100_actual_four_block S ha hm hn x y r hr hz]
  have H := ax101_normalized_candidate a (S.energy (x,y,r)) x y (ne_of_gt hz.2.1) hJ hR hx hy
  change radialEndpoint a x y (S.energy (x,y,r))=r at hiR
  rw [hiR] at H
  exact H

theorem ax102_moment_dy (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (e x y : ℝ) :
    HasDerivAt (fun u => moment a b n x u e) (b y*(safeQ a e y)⁻¹^n) y :=
  ax97_primitive_derivative _ (ax97_moment_integrand_continuous a b ha hb n e) x y

theorem ax102_moment_reverse (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (e x y : ℝ) : moment a b n y x e = -moment a b n x y e :=
  ax98_primitive_reverse _ (ax97_moment_integrand_continuous a b ha hb n e) x y

theorem ax102_length_dy (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    HasDerivAt (fun u => affineLength a x u e) ((a y)^2/safeQ a e y) y := by
  simpa only [affineLength,pow_one,div_eq_mul_inv] using ax102_moment_dy a (fun t => (a t)^2) ha (ha.pow 2) 1 e x y

theorem ax102_radius_dy (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    HasDerivAt (fun u => radialEndpoint a x u e) (1/safeQ a e y) y := by
  simpa only [radialEndpoint,pow_one,div_eq_mul_inv,one_mul] using ax102_moment_dy a (fun _ => 1) ha continuous_const 1 e x y

theorem ax102_jac_dy (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    HasDerivAt (fun u => radialJac a x u e) ((a y)^2/(2*(safeQ a e y)^3)) y := by
  have H := (ax102_moment_dy a (fun t => (a t)^2) ha (ha.pow 2) 3 e x y).div_const 2
  apply H.congr_deriv
  rw [inv_pow]
  ring

theorem ax102_length_reverse (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    affineLength a y x e = -affineLength a x y e :=
  ax102_moment_reverse a _ ha (ha.pow 2) 1 e x y

theorem ax102_radius_reverse (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    radialEndpoint a y x e = -radialEndpoint a x y e :=
  ax102_moment_reverse a _ ha continuous_const 1 e x y

theorem ax102_jac_reverse (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    radialJac a y x e = -radialJac a x y e := by
  unfold radialJac
  rw [ax102_moment_reverse a (fun t => (a t)^2) ha (ha.pow 2) 3 e x y]
  ring

theorem ax102_sigma_reverse (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) :
    shootingSigma a y x e = shootingSigma a x y e := by
  unfold shootingSigma
  rw [ax102_length_reverse a ha]
  ring

theorem ax102_radius_positive (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ) (hxy : x<y) :
    0<radialEndpoint a x y e :=
  ax97_moment_positive a _ ha continuous_const 1 x y e hxy (fun _ _ => by norm_num)

-- Differentiation of the root with both energy and metric varying.  The
-- local unclipped condition is obtained from continuity of the radicand.

theorem ax102_root_curve (a E : ℝ → ℝ) (t d k M : ℝ)
    (ha : HasDerivAt a d t) (hE : HasDerivAt E k t)
    (hb : |a t|≤M) (he : |E t|<energyRadius M) :
    HasDerivAt (fun u => safeQ a (E u) u)
      (-(k*(a t)^2+E t*(2*a t*d))/(2*safeQ a (E t) t)) t := by
  have hrad := ax97_admissible_radicand (a t) (E t) M hb he
  have hp : 0<1-E t*(a t)^2 := by linarith
  have H := (hasDerivAt_const t (1:ℝ)).sub (hE.mul (ha.pow 2))
  have Hs := H.sqrt (ne_of_gt hp)
  have hq : safeQ a (E t) t=Real.sqrt (1-E t*(a t)^2) := by
    rw [ax97_safeQ_exact a (E t) t M hb he]
    simp [branchQ]
  have H' : HasDerivAt (fun u => Real.sqrt (1-E u*(a u)^2))
      (-(k*(a t)^2+E t*(2*a t*d))/(2*safeQ a (E t) t)) t := by
    apply Hs.congr_deriv
    rw [hq]
    simp [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  apply H'.congr_of_eventuallyEq
  have hnear : ∀ᶠ u in 𝓝 t, (1/4:ℝ)<1-E u*(a u)^2 :=
    continuousAt_const.eventually_lt H.continuousAt (by linarith)
  filter_upwards [hnear] with u hu
  unfold safeQ
  rw [max_eq_right hu.le]

theorem ax102_root_fixed (a : ℝ → ℝ) (e y d M : ℝ) (hd : HasDerivAt a d y)
    (hb : |a y|≤M) (he : |e|<energyRadius M) :
    HasDerivAt (safeQ a e) (-e*a y*d/safeQ a e y) y := by
  have H := ax102_root_curve a (fun _ => e) y d 0 M hd (hasDerivAt_const y e) hb he
  apply H.congr_deriv
  ring

-- The second derivatives in the final argument needed for the actual
-- coordinate wave operator (as opposed to the mixed determinant).

theorem ax102_final_root_dy {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r d : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) (hd : HasDerivAt a d y) :
    HasDerivAt (fun u => safeQ a (S.energy (x,u,r)) u)
      (-( (-1/safeQ a (S.energy (x,y,r)) y / radialJac a x y (S.energy (x,y,r)))*(a y)^2+
        S.energy (x,y,r)*(2*a y*d))/(2*safeQ a (S.energy (x,y,r)) y)) y := by
  have hb : |a y|≤M := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  exact ax102_root_curve a _ y d _ M hd (ax100_energy_dy S ha hm hn x y r hz) hb (S.admissible _ hz)

theorem ax102_sigma_yy {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r d : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) (hd : HasDerivAt a d y) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (x,v,r)) u)
      (-(((-1/safeQ a (S.energy (x,y,r)) y)/radialJac a x y (S.energy (x,y,r)))*affineJac a x y (S.energy (x,y,r))+(a y)^2/safeQ a (S.energy (x,y,r)) y)*safeQ a (S.energy (x,y,r)) y
       -familyAffine S (x,y,r)*(-((-1/safeQ a (S.energy (x,y,r)) y/radialJac a x y (S.energy (x,y,r)))*(a y)^2+S.energy (x,y,r)*(2*a y*d))/(2*safeQ a (S.energy (x,y,r)) y))) y := by
  have H := (ax100_affine_dy S ha hm hn x y r hz).neg.mul (ax102_final_root_dy S ha hm hn x y r d hz hd)
  apply (H.congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (x,u,r)) := by fun_prop
  filter_upwards [hc.continuousAt.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)] with u hu
  exact (ax100_sigma_dy S ha hm hn x u r hu).deriv

theorem ax102_sigma_rr {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) :
    HasDerivAt (fun u => deriv (fun v => familySigma S (x,y,v)) u)
      (1/radialJac a x y (S.energy (x,y,r))*affineJac a x y (S.energy (x,y,r))) r := by
  apply (ax100_affine_dr S ha hm hn x y r hz).congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => (x,y,u)) := by fun_prop
  filter_upwards [hc.continuousAt.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)] with u hu
  exact (ax100_sigma_dr S ha hm hn x y u hu).deriv

-- The coordinate d'Alembertian of a radial scalar in conformal FLRW.

def radialBox (A d r fy fyy fr frr : ℝ) : ℝ :=
  (-fyy-2*(d/A)*fy+frr+2*fr/r)/A^2

def boxValue (A d r L J q e : ℝ) : ℝ :=
  1+L/A^2*(-e*A*d/q+A^2/(2*q^2*J)+2*(d/A)*q+2/r)

theorem ax102_box_algebra (A d r L J K q e : ℝ) (hA : A≠0) (hq : q≠0) (hJ : J≠0) :
    radialBox A d r (-L*q) (-((-1/q)/J*K+A^2/q)*q-L*(-((-1/q/J)*A^2+e*(2*A*d))/(2*q))) L (1/J*K)
      =boxValue A d r L J q e := by
  unfold radialBox boxValue
  field_simp [hA,hq,hJ]
  ring

theorem ax102_actual_box {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (x y r d : ℝ) (hz : (x,y,r)∈shotTube a lo hi M) (hd : HasDerivAt a d y) :
    radialBox (a y) d r (deriv (fun u => familySigma S (x,u,r)) y)
      (deriv (fun u => deriv (fun v => familySigma S (x,v,r)) u) y)
      (deriv (fun u => familySigma S (x,y,u)) r)
      (deriv (fun u => deriv (fun v => familySigma S (x,y,v)) u) r) =
      boxValue (a y) d r (familyAffine S (x,y,r)) (radialJac a x y (S.energy (x,y,r)))
        (safeQ a (S.energy (x,y,r)) y) (S.energy (x,y,r)) := by
  rw [(ax100_sigma_dy S ha hm hn x y r hz).deriv,(ax102_sigma_yy S ha hm hn x y r d hz hd).deriv,
    (ax100_sigma_dr S ha hm hn x y r hz).deriv,(ax102_sigma_rr S ha hm hn x y r hz).deriv]
  exact ax102_box_algebra _ _ _ _ _ _ _ _
    (ax97_shotTube_nonzero hz hn y ⟨hz.2.1.le,le_rfl⟩)
    (ne_of_gt (ax97_safeQ_pos a (S.energy (x,y,r)) y))
    (ne_of_gt (ax97_radialJac_pos a ha x y (S.energy (x,y,r)) hz.2.1 (ax97_shotTube_nonzero hz hn)))

-- Logarithmic derivative of the actual determinant on a fixed-energy ray.

def logDeltaRate (A d r L J q e : ℝ) : ℝ :=
  3*A^2/(q*L)+e*A*d/q^2-A^2/(2*q^3*J)-2*d/A-2/(q*r)

theorem ax102_transport_algebra (A d r L J q e : ℝ)
    (hA : A≠0) (hL : L≠0) (hq : q≠0) (hJ : J≠0) (hr : r≠0) :
    L*q/A^2*logDeltaRate A d r L J q e+boxValue A d r L J q e-4=0 := by
  unfold logDeltaRate boxValue
  field_simp [hA,hL,hq,hJ,hr]
  ring

-- Derivative of the denominator in the determinant, with all endpoint
-- variations retained (including the conformal volume).

def deltaDen (a : ℝ → ℝ) (e x y : ℝ) : ℝ :=
  2*safeQ a e x*safeQ a e y*radialJac a x y e*(a x)^2*(a y)^2*(radialEndpoint a x y e)^2

def denRate (A d r J q e : ℝ) : ℝ :=
  -e*A*d/q^2+A^2/(2*q^3*J)+2*d/A+2/(q*r)

theorem ax102_den_rate_algebra (A d r J q e c : ℝ)
    (hA : A≠0) (hr : r≠0) (hJ : J≠0) (hq : q≠0) :
    ((c*(-e*A*d/q)*J+c*q*(A^2/(2*q^3)))*A^2+c*q*J*(2*A*d))*r^2+
      c*q*J*A^2*(2*r*(1/q)) = c*q*J*A^2*r^2*denRate A d r J q e := by
  unfold denRate
  field_simp [hA,hr,hJ,hq]

theorem ax102_den_derivative (a : ℝ → ℝ) (ha : Continuous a) (e x y d M : ℝ)
    (hd : HasDerivAt a d y) (hb : |a y|≤M) (he : |e|<energyRadius M)
    (hA : a y≠0) (hJ : radialJac a x y e≠0) (hr : radialEndpoint a x y e≠0) :
    HasDerivAt (deltaDen a e x) (deltaDen a e x y*denRate (a y) d (radialEndpoint a x y e) (radialJac a x y e) (safeQ a e y) e) y := by
  have H := (((((ax102_root_fixed a e y d M hd hb he).const_mul (2*safeQ a e x)).mul
    (ax102_jac_dy a ha e x y)).mul_const ((a x)^2)).mul (hd.pow 2)).mul ((ax102_radius_dy a ha e x y).pow 2)
  have H' : HasDerivAt (deltaDen a e x) _ y := H
  apply H'.congr_deriv
  unfold deltaDen
  simp only [Pi.mul_apply,Pi.pow_apply]
  have h := ax102_den_rate_algebra (a y) d (radialEndpoint a x y e) (radialJac a x y e) (safeQ a e y) e
    (2*safeQ a e x*(a x)^2) hA hr hJ (ne_of_gt (ax97_safeQ_pos a e y))
  linear_combination h

def rayDelta (a : ℝ → ℝ) (e x y : ℝ) : ℝ :=
  vanVleckCandidate (affineLength a x y e) (radialJac a x y e) (safeQ a e x) (safeQ a e y) (a x) (a y) (radialEndpoint a x y e)

theorem ax102_ray_delta_derivative (a : ℝ → ℝ) (ha : Continuous a) (e x y d M : ℝ)
    (hd : HasDerivAt a d y) (hb : |a y|≤M) (he : |e|<energyRadius M)
    (hx : a x≠0) (hy : a y≠0) (hL : affineLength a x y e≠0)
    (hJ : radialJac a x y e≠0) (hr : radialEndpoint a x y e≠0) :
    HasDerivAt (rayDelta a e x) (rayDelta a e x y*logDeltaRate (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e) y := by
  have hq := ne_of_gt (ax97_safeQ_pos a e y)
  have hqx := ne_of_gt (ax97_safeQ_pos a e x)
  have hD : deltaDen a e x y≠0 := by
    unfold deltaDen
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hqx) hq) hJ) (pow_ne_zero 2 hx)) (pow_ne_zero 2 hy)) (pow_ne_zero 2 hr)
  have H := ((ax102_length_dy a ha e x y).pow 3).div (ax102_den_derivative a ha e x y d M hd hb he hy hJ hr) hD
  have H' : HasDerivAt (rayDelta a e x) _ y := H
  apply H'.congr_deriv
  unfold rayDelta vanVleckCandidate deltaDen logDeltaRate denRate
  simp only [Pi.pow_apply]
  field_simp [hx,hy,hL,hJ,hr,hq,hqx]
  ring

theorem ax102_ray_delta_positive (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) : 0<rayDelta a e x y :=
  ax97_vanVleck_positive _ _ _ _ _ _ _ (ax97_affineLength_pos a ha x y e hxy hn)
    (ax97_radialJac_pos a ha x y e hxy hn) (ax97_safeQ_pos a e x) (ax97_safeQ_pos a e y)
    (hn x ⟨le_rfl,hxy.le⟩) (hn y ⟨hxy.le,le_rfl⟩) (ne_of_gt (ax102_radius_positive a ha e x y hxy))

theorem ax102_ray_delta_transport (a : ℝ → ℝ) (ha : Continuous a) (e x y d M : ℝ)
    (hd : HasDerivAt a d y) (hb : |a y|≤M) (he : |e|<energyRadius M)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) :
    affineLength a x y e*safeQ a e y/(a y)^2*deriv (rayDelta a e x) y+
      (boxValue (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e-4)*rayDelta a e x y=0 := by
  have hx := hn x ⟨le_rfl,hxy.le⟩
  have hy := hn y ⟨hxy.le,le_rfl⟩
  have hL := ne_of_gt (ax97_affineLength_pos a ha x y e hxy hn)
  have hJ := ne_of_gt (ax97_radialJac_pos a ha x y e hxy hn)
  have hr := ne_of_gt (ax102_radius_positive a ha e x y hxy)
  rw [(ax102_ray_delta_derivative a ha e x y d M hd hb he hx hy hL hJ hr).deriv]
  linear_combination rayDelta a e x y * ax102_transport_algebra (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e hy hL (ne_of_gt (ax97_safeQ_pos a e y)) hJ hr

-- Square root transport: the leading Hadamard amplitude on the ray.

def rayU (a : ℝ → ℝ) (e x y : ℝ) : ℝ := Real.sqrt (rayDelta a e x y)

theorem ax102_ray_U_square (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) : (rayU a e x y)^2=rayDelta a e x y :=
  Real.sq_sqrt (ax102_ray_delta_positive a ha e x y hxy hn).le

theorem ax102_ray_U_positive (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) : 0<rayU a e x y :=
  Real.sqrt_pos.2 (ax102_ray_delta_positive a ha e x y hxy hn)

theorem ax102_ray_U_derivative (a : ℝ → ℝ) (ha : Continuous a) (e x y d M : ℝ)
    (hd : HasDerivAt a d y) (hb : |a y|≤M) (he : |e|<energyRadius M)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) :
    HasDerivAt (rayU a e x) (rayU a e x y*logDeltaRate (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e/2) y := by
  have H := ax102_ray_delta_derivative a ha e x y d M hd hb he (hn x ⟨le_rfl,hxy.le⟩) (hn y ⟨hxy.le,le_rfl⟩)
    (ne_of_gt (ax97_affineLength_pos a ha x y e hxy hn)) (ne_of_gt (ax97_radialJac_pos a ha x y e hxy hn))
    (ne_of_gt (ax102_radius_positive a ha e x y hxy))
  have H' := H.sqrt (ne_of_gt (ax102_ray_delta_positive a ha e x y hxy hn))
  apply H'.congr_deriv
  change rayDelta a e x y * _ / (2*rayU a e x y) = _
  rw [← ax102_ray_U_square a ha e x y hxy hn]
  field_simp [ne_of_gt (ax102_ray_U_positive a ha e x y hxy hn)]

theorem ax102_ray_U_transport (a : ℝ → ℝ) (ha : Continuous a) (e x y d M : ℝ)
    (hd : HasDerivAt a d y) (hb : |a y|≤M) (he : |e|<energyRadius M)
    (hxy : x<y) (hn : ∀ u∈Icc x y, a u≠0) :
    transport (affineLength a x y e*safeQ a e y/(a y)^2)
      (boxValue (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e)
      (rayU a e x y) (deriv (rayU a e x) y)=0 := by
  rw [(ax102_ray_U_derivative a ha e x y d M hd hb he hxy hn).deriv]
  unfold transport
  linear_combination rayU a e x y * ax102_transport_algebra (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e
    (hn y ⟨hxy.le,le_rfl⟩) (ne_of_gt (ax97_affineLength_pos a ha x y e hxy hn))
    (ne_of_gt (ax97_safeQ_pos a e y)) (ne_of_gt (ax97_radialJac_pos a ha x y e hxy hn))
    (ne_of_gt (ax102_radius_positive a ha e x y hxy))

-- On the actual shooting tube the ray parameter is recovered by uniqueness,
-- so the ray transport is attached to the very same mixed Hessian.

theorem ax102_energy_recovered {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    S.energy (x,y,radialEndpoint a x y e)=e := by
  apply (ax97_radialEndpoint_strictMono a ha x y M hz.2.1 (ax97_shotTube_nonzero hz hn) (ax97_shotTube_bound hz hm)).injOn
    (abs_lt.mp (S.admissible _ hz)) (abs_lt.mp he)
  exact S.inverse _ hz

theorem ax102_actual_ray_sigma {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    familySigma S (x,y,radialEndpoint a x y e)=shootingSigma a x y e := by
  unfold familySigma
  rw [ax102_energy_recovered S ha hm hn e x y he hz]

theorem ax102_actual_ray_affine {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    familyAffine S (x,y,radialEndpoint a x y e)=affineLength a x y e := by
  unfold familyAffine
  rw [ax102_energy_recovered S ha hm hn e x y he hz]

theorem ax102_actual_ray_delta {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    -actualMixedBlock S x y (radialEndpoint a x y e)/((a x)^4*(a y)^4)=rayDelta a e x y := by
  rw [ax100_actual_four_block S ha hm hn x y _ (ax102_radius_positive a ha e x y hz.2.1) hz,
    ax102_actual_ray_affine S ha hm hn e x y he hz,ax102_energy_recovered S ha hm hn e x y he hz]
  rfl

theorem ax102_ray_U_actual {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    Real.sqrt (-actualMixedBlock S x y (radialEndpoint a x y e)/((a x)^4*(a y)^4))=rayU a e x y := by
  rw [ax102_actual_ray_delta S ha hm hn e x y he hz]
  rfl

theorem ax102_ray_U_actual_derivative {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y d : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M)
    (hd : HasDerivAt a d y) :
    HasDerivAt (fun u => Real.sqrt (-actualMixedBlock S x u (radialEndpoint a x u e)/((a x)^4*(a u)^4)))
      (rayU a e x y*logDeltaRate (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e/2) y := by
  have hb := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  apply (ax102_ray_U_derivative a ha e x y d M hd hb he hz.2.1 (ax97_shotTube_nonzero hz hn)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun u : ℝ => (x,u,radialEndpoint a x u e)) y :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => x) y).prodMk
      ((hasDerivAt_id y).continuousAt.prodMk (ax102_radius_dy a ha e x y).continuousAt)
  filter_upwards [hc.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz)] with u hu
  exact ax102_ray_U_actual S ha hm hn e x u he hu

theorem ax102_actual_ray_box {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y d : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) (hd : HasDerivAt a d y) :
    radialBox (a y) d (radialEndpoint a x y e)
      (deriv (fun u => familySigma S (x,u,radialEndpoint a x y e)) y)
      (deriv (fun u => deriv (fun v => familySigma S (x,v,radialEndpoint a x y e)) u) y)
      (deriv (fun u => familySigma S (x,y,u)) (radialEndpoint a x y e))
      (deriv (fun u => deriv (fun v => familySigma S (x,y,v)) u) (radialEndpoint a x y e)) =
      boxValue (a y) d (radialEndpoint a x y e) (affineLength a x y e) (radialJac a x y e) (safeQ a e y) e := by
  rw [ax102_actual_box S ha hm hn x y _ d hz hd,ax102_actual_ray_affine S ha hm hn e x y he hz,
    ax102_energy_recovered S ha hm hn e x y he hz]

-- The pole transport for the actual Hessian square root, with the actual
-- radial coordinate wave operator of the same world function.

theorem ax102_actual_U_transport {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y d : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) (hd : HasDerivAt a d y) :
    transport (affineLength a x y e*safeQ a e y/(a y)^2)
      (radialBox (a y) d (radialEndpoint a x y e)
        (deriv (fun u => familySigma S (x,u,radialEndpoint a x y e)) y)
        (deriv (fun u => deriv (fun v => familySigma S (x,v,radialEndpoint a x y e)) u) y)
        (deriv (fun u => familySigma S (x,y,u)) (radialEndpoint a x y e))
        (deriv (fun u => deriv (fun v => familySigma S (x,y,v)) u) (radialEndpoint a x y e)))
      (Real.sqrt (-actualMixedBlock S x y (radialEndpoint a x y e)/((a x)^4*(a y)^4)))
      (deriv (fun u => Real.sqrt (-actualMixedBlock S x u (radialEndpoint a x u e)/((a x)^4*(a u)^4))) y)=0 := by
  have hb := ax97_shotTube_bound hz hm y (by rw [uIcc_of_le hz.2.1.le]; exact ⟨hz.2.1.le,le_rfl⟩)
  rw [ax102_actual_ray_box S ha hm hn e x y d he hz hd,ax102_ray_U_actual S ha hm hn e x y he hz,
    (ax102_ray_U_actual_derivative S ha hm hn e x y d he hz hd).deriv]
  rw [← (ax102_ray_U_derivative a ha e x y d M hd hb he hz.2.1 (ax97_shotTube_nonzero hz hn)).deriv]
  exact ax102_ray_U_transport a ha e x y d M hd hb he hz.2.1 (ax97_shotTube_nonzero hz hn)

-- Normalized determinant and amplitude extend continuously to coincidence.

theorem ax102_normalized_U_limit (a : ℝ → ℝ) (ha : Continuous a) (e x : ℝ) (hx : a x≠0) :
    Tendsto (fun z : ℝ × ℝ × ℝ => Real.sqrt (normalizedBlock a z.1 z.2.1 z.2.2)) (𝓝 (e,x,x)) (𝓝 1) := by
  have H := (Real.continuous_sqrt.continuousAt (x := (1:ℝ))).tendsto.comp (ax101_normalized_limit a ha e x hx)
  simpa only [Function.comp_def,Real.sqrt_one] using H

theorem ax102_average_positive (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (e x y : ℝ) (hxy : x<y) (hp : ∀ t∈Icc x y, 0<b t) :
    0<endpointAverage a b n e x y := by
  have H := ax97_moment_positive a b ha hb n x y e hxy hp
  rw [ax97_moment_interval_average] at H
  exact pos_of_mul_pos_right H (sub_nonneg.mpr hxy.le)

theorem ax102_ray_normalized (a : ℝ → ℝ) (ha : Continuous a) (e x y : ℝ)
    (hxy : x<y) (hn : ∀ t∈Icc x y, a t≠0) : rayDelta a e x y=normalizedBlock a e x y := by
  unfold rayDelta
  exact ax101_normalized_candidate a e x y (ne_of_gt hxy)
    (ne_of_gt (ax102_average_positive a _ ha (ha.pow 2) 3 e x y hxy (fun t ht => sq_pos_of_ne_zero (hn t ht))))
    (ne_of_gt (ax102_average_positive a _ ha continuous_const 1 e x y hxy (fun _ _ => by norm_num)))
    (hn x ⟨le_rfl,hxy.le⟩) (hn y ⟨hxy.le,le_rfl⟩)

-- Construct the inhomogeneous transport hierarchy by a genuine integral.
-- The source P U or P V_n must be supplied by the coordinate wave operator;
-- the theorem does not identify it with an arbitrary supplied function.

def sourcePrimitive (F : ℝ → ℝ) (x y : ℝ) : ℝ := primitive F x y

theorem ax102_sourcePrimitive_derivative (F : ℝ → ℝ) (hF : Continuous F) (x y : ℝ) :
    HasDerivAt (sourcePrimitive F x) (F y) y := ax97_primitive_derivative F hF x y

theorem ax102_sourcePrimitive_zero (F : ℝ → ℝ) (x : ℝ) : sourcePrimitive F x x=0 :=
  ax97_primitive_diagonal F x

def recursionWeight (L U : ℝ) (m : ℕ) : ℝ := U/L^m

def recursionRate (L U dL dU : ℝ) (m : ℕ) : ℝ :=
  dU/L^m-U*((m:ℝ)*L^(m-1)*dL)/(L^m)^2

theorem ax102_recursionWeight_derivative (L U : ℝ → ℝ) (y l u : ℝ) (m : ℕ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hn : L y≠0) :
    HasDerivAt (fun z => recursionWeight (L z) (U z) m) (recursionRate (L y) (U y) l u m) y := by
  have H := hU.div (hL.pow m) (pow_ne_zero m hn)
  apply H.congr_deriv
  unfold recursionRate
  simp only [Pi.pow_apply]
  rw [sub_div]
  have hp : L y ^ m ≠ 0 := pow_ne_zero m hn
  have Hcancel : u * L y ^ m / (L y ^ m)^2 = u / L y ^ m := by
    field_simp [hp]
  rw [Hcancel]

theorem ax102_power_log (L : ℝ) (m : ℕ) (_hL : L≠0) :
    (m:ℝ)*L^(m-1)*L=(m:ℝ)*L^m := by
  cases m with
  | zero => simp
  | succ m => simp only [Nat.succ_sub_one,pow_succ]; ring

theorem ax102_recursion_rate_simplify (L U dL dU : ℝ) (m : ℕ) (hL : L≠0) :
    recursionRate L U dL dU m = dU/L^m-(m:ℝ)*U*dL/L^(m+1) := by
  unfold recursionRate
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ L (m+1), pow_succ L m]
    field_simp [hL]

theorem ax102_integrating_factor_algebra (L U dL dU s b I F : ℝ) (m : ℕ)
    (hL : L≠0) (hclock : s*dL=L) (hU : 2*s*dU+(b-4)*U=0) :
    2*s*((dU/L^m-(m:ℝ)*U*dL/L^(m+1))*I+U/L^m*F)+
      (b-4+2*(m:ℝ))*(U/L^m*I)=2*s*U/L^m*F := by
  rw [pow_succ L m]
  field_simp [hL]
  linear_combination I*L*hU-2*(m:ℝ)*U*I*hclock

def recursionSolution (L U F : ℝ → ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  recursionWeight (L y) (U y) m*sourcePrimitive F x y

theorem ax102_recursionSolution_derivative (L U F : ℝ → ℝ) (m : ℕ) (x y l u : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hF : Continuous F) (hn : L y≠0) :
    HasDerivAt (recursionSolution L U F m x)
      ((u/(L y)^m-(m:ℝ)*U y*l/(L y)^(m+1))*sourcePrimitive F x y+recursionWeight (L y) (U y) m*F y) y := by
  have H := (ax102_recursionWeight_derivative L U y l u m hL hU hn).mul (ax102_sourcePrimitive_derivative F hF x y)
  rw [ax102_recursion_rate_simplify _ _ _ _ _ hn] at H
  exact H

theorem ax102_recursion_transport (L U F : ℝ → ℝ) (m : ℕ) (x y l u s b : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hF : Continuous F) (hn : L y≠0)
    (hclock : s*l=L y) (ht : 2*s*u+(b-4)*U y=0) :
    2*s*deriv (recursionSolution L U F m x) y+(b-4+2*(m:ℝ))*recursionSolution L U F m x y =
      2*s*U y/(L y)^m*F y := by
  rw [(ax102_recursionSolution_derivative L U F m x y l u hL hU hF hn).deriv]
  unfold recursionSolution recursionWeight
  exact ax102_integrating_factor_algebra _ _ _ _ _ _ _ _ _ hn hclock ht

theorem ax102_recursion_source_cancel (s U L P : ℝ) (m : ℕ)
    (hs : s≠0) (hU : U≠0) (hL : L≠0) :
    2*s*U/L^m*(-P*L^m/(2*s*U)) = -P := by
  field_simp [hs,hU,hL]

theorem ax102_inhomogeneous_transport (L U F : ℝ → ℝ) (m : ℕ) (x y l u s b P : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hF : Continuous F) (hn : L y≠0)
    (hs : s≠0) (hUn : U y≠0) (hclock : s*l=L y) (ht : 2*s*u+(b-4)*U y=0)
    (hsource : F y = -P*(L y)^m/(2*s*U y)) :
    2*s*deriv (recursionSolution L U F m x) y+(b-4+2*(m:ℝ))*recursionSolution L U F m x y = -P := by
  rw [ax102_recursion_transport L U F m x y l u s b hL hU hF hn hclock ht,hsource]
  exact ax102_recursion_source_cancel _ _ _ _ _ hs hUn hn

-- Point-split subtraction is independent of the choice of cutoff extension
-- when the same smooth germ is represented near coincidence.

theorem ax102_cutoff_extension_germ (A B C D : ℝ) (x : avSpaceTime)
    (K : avPairSpace → ℂ) (r : ℝ) (hr : 0<r)
    (hK : ∀ q∈Metric.closedBall (ax46Diagonal x) r, K q=pairJetRemainder A B C D q) :
    K =ᶠ[𝓝 (ax46Diagonal x)] pairJetRemainder A B C D := by
  filter_upwards [Metric.ball_mem_nhds (ax46Diagonal x) hr] with q hq
  exact hK q (Metric.ball_subset_closedBall hq)

theorem ax102_cutoff_independence (A B C D : ℝ) (x : avSpaceTime)
    (K J : avPairSpace → ℂ) (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (hK : ∀ q∈Metric.closedBall (ax46Diagonal x) r, K q=pairJetRemainder A B C D q)
    (hJ : ∀ q∈Metric.closedBall (ax46Diagonal x) s, J q=pairJetRemainder A B C D q)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace) :
    ax79LocalSplit N c vs K x=ax79LocalSplit N c vs J x :=
  ax100_split_germ N c vs K J x ((ax102_cutoff_extension_germ A B C D x K r hr hK).trans
    (ax102_cutoff_extension_germ A B C D x J s hs hJ).symm)

theorem ax102_cutoff_split_limit (A B C D : ℝ) (x : avSpaceTime)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace) :
    ∃ K : avPairSpace → ℂ, Function.HasTemperateGrowth K ∧
      Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x*ax79SmoothJet (vs i) K q)
        (𝓝 (ax46Diagonal x)) (𝓝 (ax79LocalSplit N c vs (pairJetRemainder A B C D) x)) := by
  obtain ⟨K,r,hr,hK,hEq⟩ := ax94_local_rational_extension A B C D x
  refine ⟨K,hK,?_⟩
  rw [← ax100_split_germ N c vs K (pairJetRemainder A B C D) x (ax102_cutoff_extension_germ A B C D x K r hr hEq)]
  exact ax79_local_split_limit N c vs K hK.1 x

def jet2 (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv f) x

theorem ax103_first_mul (f g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => f t*g t) x = deriv f x*g x+f x*deriv g x :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

theorem ax103_second_mul (f g : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hg : ∀ t, DifferentiableAt ℝ g t)
    (hff : DifferentiableAt ℝ (deriv f) x) (hgg : DifferentiableAt ℝ (deriv g) x) :
    jet2 (fun t => f t*g t) x = jet2 f x*g x+2*deriv f x*deriv g x+f x*jet2 g x := by
  have H : deriv (fun t => f t*g t) = fun t => deriv f t*g t+f t*deriv g t :=
    funext (fun t => ax103_first_mul f g t (hf t) (hg t))
  unfold jet2
  rw [H]
  change deriv (deriv f * g + f * deriv g) x = _
  rw [((hff.hasDerivAt.mul (hg x).hasDerivAt).add ((hf x).hasDerivAt.mul hgg.hasDerivAt)).deriv]
  ring

theorem ax103_first_add (f g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => f t+g t) x = deriv f x+deriv g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

theorem ax103_second_add (f g : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hg : ∀ t, DifferentiableAt ℝ g t)
    (hff : DifferentiableAt ℝ (deriv f) x) (hgg : DifferentiableAt ℝ (deriv g) x) :
    jet2 (fun t => f t+g t) x = jet2 f x+jet2 g x := by
  have H : deriv (fun t => f t+g t) = fun t => deriv f t+deriv g t :=
    funext (fun t => ax103_first_add f g t (hf t) (hg t))
  unfold jet2
  rw [H]
  change deriv (deriv f + deriv g) x = _
  exact (hff.hasDerivAt.add hgg.hasDerivAt).deriv

-- Actual radial coordinate Klein-Gordon expression (potential includes curvature).

def radialField (a V : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (y r : ℝ) : ℝ :=
  radialBox (a y) (deriv a y) r (deriv (fun t => f t r) y)
    (jet2 (fun t => f t r) y) (deriv (f y) r) (jet2 (f y) r) + V y*f y r

def radialGradient (a : ℝ → ℝ) (f g : ℝ → ℝ → ℝ) (y r : ℝ) : ℝ :=
  (-(deriv (fun t => f t r) y)*deriv (fun t => g t r) y + deriv (f y) r*deriv (g y) r)/(a y)^2

-- Separate regularity of the actual slices suffices for this coordinate identity.

def SliceC2 (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ r t, DifferentiableAt ℝ (fun u => f u r) t) ∧
  (∀ r t, DifferentiableAt ℝ (deriv (fun u => f u r)) t) ∧
  (∀ y r, DifferentiableAt ℝ (f y) r) ∧
  (∀ y r, DifferentiableAt ℝ (deriv (f y)) r)

theorem ax103_field_product (a V : ℝ → ℝ) (f g : ℝ → ℝ → ℝ) (y r : ℝ)
    (hf : SliceC2 f) (hg : SliceC2 g) :
    radialField a V (fun t z => f t z*g t z) y r =
      g y r*radialField a V f y r+f y r*radialField a (fun _ => 0) g y r+2*radialGradient a f g y r := by
  unfold radialField radialGradient radialBox
  rw [ax103_first_mul _ _ y (hf.1 r y) (hg.1 r y),
    ax103_second_mul _ _ y (hf.1 r) (hg.1 r) (hf.2.1 r y) (hg.2.1 r y),
    ax103_first_mul _ _ r (hf.2.2.1 y r) (hg.2.2.1 y r),
    ax103_second_mul _ _ r (hf.2.2.1 y) (hg.2.2.1 y) (hf.2.2.2 y r) (hg.2.2.2 y r)]
  ring

theorem ax103_field_add (a V : ℝ → ℝ) (f g : ℝ → ℝ → ℝ) (y r : ℝ)
    (hf : SliceC2 f) (hg : SliceC2 g) :
    radialField a V (fun t z => f t z+g t z) y r = radialField a V f y r+radialField a V g y r := by
  unfold radialField radialBox
  rw [ax103_first_add _ _ y (hf.1 r y) (hg.1 r y),
    ax103_second_add _ _ y (hf.1 r) (hg.1 r) (hf.2.1 r y) (hg.2.1 r y),
    ax103_first_add _ _ r (hf.2.2.1 y r) (hg.2.2.1 y r),
    ax103_second_add _ _ r (hf.2.2.1 y) (hg.2.2.1 y) (hf.2.2.2 y r) (hg.2.2.2 y r)]
  ring

-- Source is now defined by the actual coordinate field expression, rather
-- than by an independently chosen scalar P on the ray.

def fieldSource (a V L U s : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -radialField a V f t (R t)*(L t)^m/(2*s t*U t)

theorem ax103_field_source_transport (a V L U s : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) (m : ℕ) (x y l u b : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y)
    (hF : Continuous (fieldSource a V L U s f R m)) (hn : L y≠0)
    (hs : s y≠0) (hUn : U y≠0) (hc : s y*l=L y) (ht : 2*s y*u+(b-4)*U y=0) :
    2*s y*deriv (recursionSolution L U (fieldSource a V L U s f R m) m x) y+
      (b-4+2*(m:ℝ))*recursionSolution L U (fieldSource a V L U s f R m) m x y =
      -radialField a V f y (R y) := by
  exact ax102_inhomogeneous_transport L U _ m x y l u (s y) b _ hL hU hF hn hs hUn hc ht rfl

-- Conformal conjugation of the coordinate expression, using actual second jets.

theorem ax103_conformal_jet_algebra (A d dd q qt qtt qr qrr r : ℝ) (hA : A≠0) :
    radialBox A d r (qt/A-q*d/A^2)
      (qtt/A-2*qt*d/A^2-q*dd/A^2+2*q*d^2/A^3) (qr/A) (qrr/A)
      -dd/A^3*(q/A) = (-qtt+qrr+2*qr/r)/A^3 := by
  unfold radialBox
  field_simp [hA]
  ring

-- Off-cone Hadamard recursion: P(V_n sigma^n) and logarithmic residual.
-- The identities below are algebraic contractions of actual jets when supplied
-- by radialField and radialGradient. No distributional boundary is asserted.

theorem ax103_power_contraction (s b v dv P : ℝ) (n : ℕ) :
    s*(P)+ (n:ℝ)*(2*dv+(b+2*(n:ℝ)-2)*v) =
    s*P+ (n:ℝ)*(2*dv+(b-4+2*((n:ℝ)+1))*v) := by ring

theorem ax103_log_coefficient (s b v dv P : ℝ) (n : ℕ) :
    (2*dv+(b-2+4*(n:ℝ))*v)+s*P =
    s*P+2*dv+(b-2+4*(n:ℝ))*v := by ring

theorem ax103_next_source_normalization (P : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*(-P/((n:ℝ)+1)) = -P := by
  have h : (n:ℝ)+1≠0 := by positivity
  field_simp [h]

theorem ax103_recursion_coefficient_cancel (P T : ℝ) (n : ℕ)
    (h : T = -P/((n:ℝ)+1)) : P+((n:ℝ)+1)*T=0 := by
  rw [h,ax103_next_source_normalization]
  ring

-- Finite telescoping of the logarithmic coefficients to arbitrary order.

theorem ax103_finite_residual (P T : ℕ → ℝ) (s : ℝ) (N : ℕ)
    (h : ∀ n, P n+T (n+1)=0) :
    (∑ n ∈ Finset.range N, (P n*s^n+T (n+1)*s^n))=0 := by
  apply Finset.sum_eq_zero
  intro n _hn
  calc
    _ = (P n+T (n+1))*s^n := by ring
    _ = 0 := by rw [h n,zero_mul]

theorem ax103_finite_log_tail (P T : ℕ → ℝ) (s : ℝ) (N : ℕ)
    (h : ∀ n, P n+T (n+1)=0) :
    (∑ n ∈ Finset.range N, (P n*s^n+T (n+1)*s^n))+P N*s^N=P N*s^N := by
  rw [ax103_finite_residual P T s N h,zero_add]

theorem ax104_power_first (f : ℝ → ℝ) (x : ℝ) (n : ℕ)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t => f t^n) x = (n:ℝ)*f x^(n-1)*deriv f x := by
  exact (hf.hasDerivAt.pow n).deriv

theorem ax104_power_second_succ (f : ℝ → ℝ) (x : ℝ) (n : ℕ)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hff : DifferentiableAt ℝ (deriv f) x) :
    jet2 (fun t => f t^(n+2)) x =
      ((n:ℝ)+2)*(((n:ℝ)+1)*f x^n*(deriv f x)^2+f x^(n+1)*jet2 f x) := by
  have he : deriv (fun t => f t^(n+2)) = fun t => ((n:ℝ)+2)*f t^(n+1)*deriv f t := by
    funext t
    rw [ax104_power_first f t (n+2) (hf t)]
    have hn : n+2-1=n+1 := by omega
    rw [hn]
    push_cast
    rfl
  have H := (((hf x).hasDerivAt.pow (n+1)).const_mul ((n:ℝ)+2)).mul hff.hasDerivAt
  unfold jet2
  rw [he]
  change deriv ((fun y => ((n:ℝ)+2)*(f^(n+1)) y) * deriv f) x = _
  rw [H.deriv]
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

-- The following identities use the actual coordinate box formula.

theorem ax104_box_chain (A d r fy fyy fr frr p p2 : ℝ) :
    radialBox A d r (p*fy) (p2*fy^2+p*fyy) (p*fr) (p2*fr^2+p*frr) =
      p*radialBox A d r fy fyy fr frr + p2*(-fy^2+fr^2)/A^2 := by
  unfold radialBox
  ring

theorem ax104_chain_eikonal (A d r fy fyy fr frr s p p2 : ℝ)
    (h : (-fy^2+fr^2)/A^2=2*s) :
    radialBox A d r (p*fy) (p2*fy^2+p*fyy) (p*fr) (p2*fr^2+p*frr) =
      p*radialBox A d r fy fyy fr frr+2*s*p2 := by
  rw [ax104_box_chain,mul_div_assoc,h]
  ring

theorem ax104_inverse_chain (A d r fy fyy fr frr s : ℝ)
    (hs : s≠0) (h : (-fy^2+fr^2)/A^2=2*s) :
    radialBox A d r (-fy/s^2) (2*fy^2/s^3-fyy/s^2) (-fr/s^2) (2*fr^2/s^3-frr/s^2) =
      (4-radialBox A d r fy fyy fr frr)/s^2 := by
  have h1 (v : ℝ) : -v/s^2=(-1/s^2)*v := by ring
  have h2 (v w : ℝ) : 2*v^2/s^3-w/s^2=(2/s^3)*v^2+(-1/s^2)*w := by ring
  rw [h1 fy,h2 fy fyy,h1 fr,h2 fr frr,ax104_chain_eikonal A d r fy fyy fr frr s (-1/s^2) (2/s^3) h]
  generalize radialBox A d r fy fyy fr frr=B
  field_simp [hs]
  ring

theorem ax104_log_chain (A d r fy fyy fr frr s : ℝ)
    (hs : s≠0) (h : (-fy^2+fr^2)/A^2=2*s) :
    radialBox A d r (fy/s) (fyy/s-fy^2/s^2) (fr/s) (frr/s-fr^2/s^2) =
      (radialBox A d r fy fyy fr frr-2)/s := by
  have h1 (v : ℝ) : v/s=(1/s)*v := by ring
  have h2 (v w : ℝ) : w/s-v^2/s^2=(-1/s^2)*v^2+(1/s)*w := by ring
  rw [h1 fy,h2 fy fyy,h1 fr,h2 fr frr,ax104_chain_eikonal A d r fy fyy fr frr s (1/s) (-1/s^2) h]
  generalize radialBox A d r fy fyy fr frr=B
  field_simp [hs]
  ring

-- Hadamard pole and logarithmic product formulae, with independent contractions.

def poleResidual (s b U PU D : ℝ) := PU/s+(4*U-b*U-2*D)/s^2

def logResidual (s b V PV D : ℝ) := PV*Real.log |s|+((b-2)*V+2*D)/s

theorem ax104_pole_transport_cancels (s b U PU D : ℝ)
    (h : 2*D+(b-4)*U=0) : poleResidual s b U PU D=PU/s := by
  unfold poleResidual
  have hz : 4*U-b*U-2*D=0 := by linarith
  rw [hz,zero_div,add_zero]

theorem ax104_log_transport_cancels (s b V PV D PU : ℝ) (_hs : s≠0)
    (h : 2*D+(b-2)*V = -PU) :
    PU/s+logResidual s b V PV D=PV*Real.log |s| := by
  unfold logResidual
  rw [add_comm ((b-2)*V) (2*D),h]
  rw [neg_div]
  ring

theorem ax104_parametrix_residual (s b U PU DU V PV DV : ℝ) (hs : s≠0)
    (hU : 2*DU+(b-4)*U=0) (hV : 2*DV+(b-2)*V= -PU) :
    poleResidual s b U PU DU+logResidual s b V PV DV=PV*Real.log |s| := by
  rw [ax104_pole_transport_cancels _ _ _ _ _ hU]
  exact ax104_log_transport_cancels _ _ _ _ _ _ hs hV

-- For coefficient V_(n+1), the transport operator includes the integer factor.

def coeffTransport (b v D : ℝ) (n : ℕ) := 2*D+(b+2*(n:ℝ))*v

theorem ax104_coeff_recurrence (b v D P : ℝ) (n : ℕ)
    (h : coeffTransport b v D n = -P/((n:ℝ)+1)) :
    P+((n:ℝ)+1)*coeffTransport b v D n=0 := by
  exact ax103_recursion_coefficient_cancel P _ n h

theorem ax104_finite_telescoping (P T : ℕ → ℝ) (s : ℝ) (N : ℕ)
    (h : ∀ n, P n+((n:ℝ)+1)*T n=0) :
    (∑ n ∈ Finset.range N, (P n*s^n+((n:ℝ)+1)*T n*s^n))+P N*s^N=P N*s^N := by
  have hz : (∑ n ∈ Finset.range N, (P n*s^n+((n:ℝ)+1)*T n*s^n))=0 := by
    apply Finset.sum_eq_zero
    intro n _
    calc
      _ = (P n+((n:ℝ)+1)*T n)*s^n := by ring
      _ = 0 := by rw [h n,zero_mul]
  rw [hz,zero_add]

-- Uniqueness of the transported coefficient on a connected open interval.
-- The integrating-factor derivative is derived, not assumed.

def inverseWeight (L U : ℝ) (m : ℕ) := L^m/U

theorem ax104_inverse_weight_derivative (L U : ℝ → ℝ) (m : ℕ) (y l u : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hn : U y≠0) :
    HasDerivAt (fun z => inverseWeight (L z) (U z) m)
      (((m:ℝ)*L y^(m-1)*l*U y-L y^m*u)/(U y)^2) y := by
  have H := (hL.pow m).div hU hn
  change HasDerivAt (L^m / U) _ y
  exact H

theorem ax104_inverse_weight_rate (L U l u s b : ℝ) (m : ℕ)
    (hL : L≠0) (hU : U≠0) (hc : s*l=L) (ht : 2*s*u+(b-4)*U=0) :
    2*s*(((m:ℝ)*L^(m-1)*l*U-L^m*u)/U^2) = (b-4+2*(m:ℝ))*inverseWeight L U m := by
  have hp := ax102_power_log L m hL
  unfold inverseWeight
  field_simp [hU]
  linear_combination 2*U*(m:ℝ)*L^(m-1)*hc - L^m*ht + 2*U*hp

theorem ax104_homogeneous_weighted_derivative (L U W : ℝ → ℝ) (m : ℕ) (y l u w s b : ℝ)
    (hL : HasDerivAt L l y) (hU : HasDerivAt U u y) (hW : HasDerivAt W w y)
    (hnL : L y≠0) (hnU : U y≠0) (hs : s≠0)
    (hc : s*l=L y) (ht : 2*s*u+(b-4)*U y=0)
    (hw : 2*s*w+(b-4+2*(m:ℝ))*W y=0) :
    HasDerivAt (fun z => inverseWeight (L z) (U z) m*W z) 0 y := by
  let R := ((m:ℝ)*L y^(m-1)*l*U y-L y^m*u)/(U y)^2
  let I := inverseWeight (L y) (U y) m
  have hr : 2*s*R=(b-4+2*(m:ℝ))*I := ax104_inverse_weight_rate _ _ _ _ _ _ _ hnL hnU hc ht
  have H := (ax104_inverse_weight_derivative L U m y l u hL hU hnU).mul hW
  apply H.congr_deriv
  change R*W y+I*w=0
  have hz : 2*s*(R*W y+I*w)=0 := by
    linear_combination W y*hr+I*hw
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hs)

theorem ax104_transport_difference (s b v w dv dw P : ℝ) (m : ℕ)
    (hv : 2*s*dv+(b-4+2*(m:ℝ))*v=P)
    (hw : 2*s*dw+(b-4+2*(m:ℝ))*w=P) :
    2*s*(dv-dw)+(b-4+2*(m:ℝ))*(v-w)=0 := by
  linear_combination hv-hw

theorem ax104_inverse_weight_ne (L U : ℝ) (m : ℕ) (hL : L≠0) (hU : U≠0) :
    inverseWeight L U m≠0 := div_ne_zero (pow_ne_zero m hL) hU

theorem ax104_weighted_unique (L U W : ℝ → ℝ) (m : ℕ) (D : Set ℝ)
    (ho : IsOpen D) (hc : IsPreconnected D) (x y : ℝ) (hx : x∈D) (hy : y∈D)
    (hL : L y≠0) (hU : U y≠0) (h0 : W x=0)
    (hd : ∀ t∈D, HasDerivAt (fun z => inverseWeight (L z) (U z) m*W z) 0 t) : W y=0 := by
  have he := ho.is_const_of_deriv_eq_zero hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hy hx
  change inverseWeight (L y) (U y) m*W y=inverseWeight (L x) (U x) m*W x at he
  rw [h0,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (ax104_inverse_weight_ne _ _ _ hL hU)

-- Distributional subtraction: a genuinely established smooth remainder is
-- unique as a density (not merely as a formal jet).

theorem ax104_remainder_unique (W H : TemperedDistribution avPairSpace ℂ)
    (K J : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K) (hJ : Function.HasTemperateGrowth J)
    (hk : SmoothDifference W H K) (hj : SmoothDifference W H J) : K=J := by
  have hz : (fun x => K x-J x) = 0 := by
    apply ax88_continuous_test_unique _ (hK.1.continuous.sub hJ.1.continuous)
    intro g hg hc
    let G := realTest g hg hc
    have hG : ∀ y, G y = (g y : ℂ) := fun _ => rfl
    have hcG : HasCompactSupport (G : avPairSpace → ℂ) := by
      apply HasCompactSupport.of_support_subset_isCompact hc
      intro y hy
      apply subset_closure
      intro hz
      exact hy (by rw [hG,hz]; simp)
    have he := (hk G hcG).symm.trans (hj G hcG)
    have h1 := (G.continuous.mul hK.1.continuous).integrable_of_hasCompactSupport hcG.mul_right (μ:=volume)
    have h2 := (G.continuous.mul hJ.1.continuous).integrable_of_hasCompactSupport hcG.mul_right (μ:=volume)
    calc
      _ = ∫ x, (G x*K x-G x*J x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by change (g x:ℂ)*(K x-J x)=G x*K x-G x*J x; rw [hG]; ring)
      _ = 0 := by
        change (∫ x, (⇑G * K) x - (⇑G * J) x) = 0
        exact (MeasureTheory.integral_sub h1 h2).trans (sub_eq_zero.mpr he)
  funext x
  exact sub_eq_zero.mp (congrFun hz x)

theorem ax104_unique_split (W H : TemperedDistribution avPairSpace ℂ)
    (K J : avPairSpace → ℂ) (hK : Function.HasTemperateGrowth K) (hJ : Function.HasTemperateGrowth J)
    (hk : SmoothDifference W H K) (hj : SmoothDifference W H J)
    (N : ℕ) (c : ℕ → avSpaceTime → ℂ) (vs : ℕ → List avPairSpace) (x : avSpaceTime) :
    ax79LocalSplit N c vs K x=ax79LocalSplit N c vs J x := by
  rw [ax104_remainder_unique W H K J hK hJ hk hj]

-- A smooth multiplier identity gives the exact distributional difference;
-- the identity is stronger than equality away from the null cone.

theorem ax104_geometric_multiplier_identification (g : avSpaceTime → ℂ) (K M : avPairSpace → ℂ)
    (h : ∀ q, M q=avPairWeight g q-pairDenominator q*K q) :
    TemperedDistribution.smulLeftCLM ℂ M (avPairVacuum 0)=geometricSubtraction (avPairWeight g) K := by
  unfold geometricSubtraction
  rw [show M=(fun q => avPairWeight g q-pairDenominator q*K q) from funext h]

-- Exact factorization on the actual shooting tube.  The divided difference
-- comes from the proved integral identity, not a Taylor approximation.

def radiusSlope (a : ℝ → ℝ) (x y e : ℝ) : ℝ := momentSlope a (fun _ => 1) 1 x y 0 e

theorem ax104_radius_difference (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    radialEndpoint a x y e-(y-x)=e*radiusSlope a x y e := by
  have hz : |(0:ℝ)|<energyRadius M := by simpa using ax97_energyRadius_pos M
  have H := ax97_moment_difference a (fun _ => 1) ha continuous_const 1 x y 0 e M hm hz he
  change radialEndpoint a x y e-radialEndpoint a x y 0=(e-0)*radiusSlope a x y e at H
  simpa only [ax97_radialEndpoint_null,sub_zero] using H

theorem ax104_radiusSlope_continuous (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) :
    Continuous (radiusSlope a x y) := ax97_momentSlope_continuous a _ ha continuous_const 1 x y 0

theorem ax104_radiusSlope_zero (a : ℝ → ℝ) (x y : ℝ) : radiusSlope a x y 0=affineLength a x y 0/2 := by
  unfold radiusSlope
  rw [ax97_momentSlope_diag a (fun _ => 1) 0 x y 0]
  have hf : (fun t : ℝ => (1:ℝ)*(a t)^2)=(fun t => (a t)^2) := by funext t; simp
  rw [hf]
  have H := ax97_radialJac_null a x y
  unfold radialJac at H
  norm_num only [Nat.zero_add, Nat.cast_one]
  linarith only [H]

-- Second divided difference has an everywhere continuous integral kernel.

def secondRadiusKernel (a : ℝ → ℝ) (e t : ℝ) : ℝ :=
  (a t)^4*(safeQ a e t+2)/(2*safeQ a e t*(1+safeQ a e t)^2)

def secondRadiusSlope (a : ℝ → ℝ) (x y e : ℝ) : ℝ := ∫ t in x..y, secondRadiusKernel a e t

theorem ax104_second_kernel_joint (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun z : ℝ × ℝ => secondRadiusKernel a z.1 z.2) := by
  have hq := ax97_safeQ_joint a ha
  unfold secondRadiusKernel
  exact (((ha.comp continuous_snd).pow 4).mul (hq.add continuous_const)).div
    ((continuous_const.mul hq).mul ((continuous_const.add hq).pow 2))
    (fun z => ne_of_gt (mul_pos (mul_pos (by norm_num) (ax97_safeQ_pos a z.1 z.2))
      (sq_pos_of_pos (add_pos (by norm_num) (ax97_safeQ_pos a z.1 z.2)))))

theorem ax104_second_kernel_continuous (a : ℝ → ℝ) (ha : Continuous a) (e : ℝ) :
    Continuous (secondRadiusKernel a e) :=
  (ax104_second_kernel_joint a ha).comp (continuous_const.prodMk continuous_id)

theorem ax104_secondSlope_continuous (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) :
    Continuous (secondRadiusSlope a x y) := by
  unfold secondRadiusSlope
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ x y
  exact ax104_second_kernel_joint a ha

theorem ax104_second_point (A q e : ℝ) (hq : 0<q) (h : q^2=1-e*A^2) :
    A^2/(q*(q+1))-A^2/2=e*(A^4*(q+2)/(2*q*(1+q)^2)) := by
  have hq1 : q+1≠0 := by linarith
  have h1q : 1+q≠0 := by linarith
  calc
    _ = A^2*(1-q^2)*(q+2)/(2*q*(1+q)^2) := by
      field_simp [ne_of_gt hq,hq1,h1q]
      ring
    _ = _ := by rw [show 1-q^2=e*A^2 by linarith]; ring

theorem ax104_second_moment_point (a : ℝ → ℝ) (e t M : ℝ) (hb : |a t|≤M)
    (he : |e|<energyRadius M) :
    momentDiff a (fun _ => 1) 1 0 e t-momentDiff a (fun _ => 1) 1 0 0 t = e*secondRadiusKernel a e t := by
  unfold momentDiff secondRadiusKernel
  simp only [ax97_safeQ_zero_energy,powerDiff,pow_zero,mul_zero,add_zero,one_mul,mul_one,inv_one]
  have H := ax104_second_point (a t) (safeQ a e t) e (ax97_safeQ_pos a e t) (ax97_safeQ_exact_sq a e t M hb he)
  convert H using 1
  ring

theorem ax104_second_radius_difference (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    radiusSlope a x y e-radiusSlope a x y 0=e*secondRadiusSlope a x y e := by
  unfold radiusSlope momentSlope secondRadiusSlope
  rw [← intervalIntegral.integral_sub
    ((ax97_momentDiff_continuous a _ ha continuous_const 1 0 e).intervalIntegrable x y)
    ((ax97_momentDiff_continuous a _ ha continuous_const 1 0 0).intervalIntegrable x y),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact ax104_second_moment_point a e t M (hm t ht) he

theorem ax104_radiusSlope_derivative_zero (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) :
    HasDerivAt (radiusSlope a x y) (secondRadiusSlope a x y 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (secondRadiusSlope a x y) (𝓝[≠] (0:ℝ)) (𝓝 (secondRadiusSlope a x y 0)) :=
    (ax104_secondSlope_continuous a ha x y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hnear : ∀ᶠ e in 𝓝 (0:ℝ), |e|<energyRadius M :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using ax97_energyRadius_pos M)
  filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with e hne he
  have hn : e≠0 := hne
  rw [slope_fun_def_field]
  change secondRadiusSlope a x y e = (radiusSlope a x y e-radiusSlope a x y 0)/(e-0)
  rw [ax104_second_radius_difference a ha x y e M hm he,sub_zero]
  field_simp [hn]

theorem ax104_secondSlope_zero (a : ℝ → ℝ) (x y : ℝ) :
    secondRadiusSlope a x y 0=3/8*primitive (fun t => (a t)^4) x y := by
  unfold secondRadiusSlope primitive
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold secondRadiusKernel
  rw [ax97_safeQ_zero_energy]
  ring

def flatFactor (a : ℝ → ℝ) (x y e : ℝ) : ℝ := radiusSlope a x y e*(radialEndpoint a x y e+(y-x))

theorem ax104_flat_factorization (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M) :
    (radialEndpoint a x y e)^2-(y-x)^2=e*flatFactor a x y e := by
  unfold flatFactor
  rw [← mul_assoc,← ax104_radius_difference a ha x y e M hm he]
  ring

theorem ax104_flatFactor_zero (a : ℝ → ℝ) (x y : ℝ) :
    flatFactor a x y 0=affineLength a x y 0*(y-x) := by
  unfold flatFactor
  rw [ax104_radiusSlope_zero,ax97_radialEndpoint_null]
  ring

theorem ax104_flatFactor_derivative_zero (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) :
    HasDerivAt (flatFactor a x y)
      (secondRadiusSlope a x y 0*(radialEndpoint a x y 0+(y-x))+radiusSlope a x y 0*radialJac a x y 0) 0 := by
  have hz : |(0:ℝ)|<energyRadius M := by simpa using ax97_energyRadius_pos M
  exact (ax104_radiusSlope_derivative_zero a ha x y M hm).mul
    ((ax97_radialEndpoint_derivative a ha x y 0 M hm hz).add_const (y-x))

-- Actual ray amplitude at the null energy; positivity fixes the square-root sign.

theorem ax104_rayU_zero (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) (hxy : x<y)
    (hp : ∀ t∈Icc x y, 0<a t) :
    rayU a 0 x y=affineLength a x y 0/(a x*a y*(y-x)) := by
  have hn : ∀ t∈Icc x y, a t≠0 := fun t ht => ne_of_gt (hp t ht)
  have hx := hn x ⟨le_rfl,hxy.le⟩
  have hy := hn y ⟨hxy.le,le_rfl⟩
  have hL := ax97_affineLength_pos a ha x y 0 hxy hn
  have hdt := sub_pos.mpr hxy
  unfold rayU rayDelta
  rw [ax97_radialJac_null,ax97_safeQ_zero_energy,ax97_safeQ_zero_energy,ax97_radialEndpoint_null,
    ax97_vanVleck_null _ _ _ _ (ne_of_gt hL) hx hy (ne_of_gt hdt)]
  exact Real.sqrt_sq (div_nonneg hL.le (mul_nonneg (mul_nonneg (hp x ⟨le_rfl,hxy.le⟩).le (hp y ⟨hxy.le,le_rfl⟩).le) hdt.le))

def poleNumerator (a : ℝ → ℝ) (x y e : ℝ) : ℝ :=
  (affineLength a x y e)^2-a x*a y*rayU a e x y*flatFactor a x y e

def poleDenominator (a : ℝ → ℝ) (x y e : ℝ) : ℝ :=
  a x*a y*flatFactor a x y e*(affineLength a x y e)^2

theorem ax104_poleNumerator_zero (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) (hxy : x<y)
    (hp : ∀ t∈Icc x y, 0<a t) : poleNumerator a x y 0=0 := by
  unfold poleNumerator
  rw [ax104_rayU_zero a ha x y hxy hp,ax104_flatFactor_zero]
  field_simp [ne_of_gt (hp x ⟨le_rfl,hxy.le⟩),ne_of_gt (hp y ⟨hxy.le,le_rfl⟩),ne_of_gt (sub_pos.mpr hxy)]
  ring

theorem ax104_poleDenominator_zero_energy_ne (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ) (hxy : x<y)
    (hp : ∀ t∈Icc x y, 0<a t) : poleDenominator a x y 0≠0 := by
  have hL := ax97_affineLength_pos a ha x y 0 hxy (fun t ht => ne_of_gt (hp t ht))
  unfold poleDenominator
  rw [ax104_flatFactor_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (hp x ⟨le_rfl,hxy.le⟩)) (ne_of_gt (hp y ⟨hxy.le,le_rfl⟩)))
    (mul_ne_zero (ne_of_gt hL) (ne_of_gt (sub_pos.mpr hxy)))) (pow_ne_zero 2 (ne_of_gt hL))

-- The exact conformal pole minus the actual geometric pole, on the punctured ray.

def rayPoleDifference (a : ℝ → ℝ) (x y e : ℝ) : ℝ :=
  1/(a x*a y*((radialEndpoint a x y e)^2-(y-x)^2))-rayU a e x y/(2*shootingSigma a x y e)

theorem ax104_rayPole_factor (a : ℝ → ℝ) (ha : Continuous a) (x y e M : ℝ)
    (hm : ∀ t∈uIcc x y, |a t|≤M) (he : |e|<energyRadius M)
    (he0 : e≠0) (hx : a x≠0) (hy : a y≠0) (hf : flatFactor a x y e≠0)
    (hL : affineLength a x y e≠0) :
    rayPoleDifference a x y e=(poleNumerator a x y e/e)/poleDenominator a x y e := by
  unfold rayPoleDifference poleNumerator poleDenominator shootingSigma
  rw [ax104_flat_factorization a ha x y e M hm he]
  field_simp [he0,hx,hy,hf,hL]

-- Finite limit on each fixed pair of distinct time endpoints.  Regularity of
-- the quotient jointly in all pair variables at coincidence is a separate goal.

theorem ax104_rayPole_limit_of_derivative (a : ℝ → ℝ) (ha : Continuous a) (x y M d : ℝ)
    (hxy : x<y) (hp : ∀ t∈Icc x y, 0<a t) (hm : ∀ t∈uIcc x y, |a t|≤M)
    (hN : HasDerivAt (poleNumerator a x y) d 0) :
    Tendsto (rayPoleDifference a x y) (𝓝[≠] (0:ℝ)) (𝓝 (d/poleDenominator a x y 0)) := by
  have hz : |(0:ℝ)|<energyRadius M := by simpa using ax97_energyRadius_pos M
  have hL := ax97_affineLength_derivative a ha x y 0 M hm hz
  have hF := ax104_flatFactor_derivative_zero a ha x y M hm
  have hL0 : affineLength a x y 0≠0 := ne_of_gt (ax97_affineLength_pos a ha x y 0 hxy (fun t ht => ne_of_gt (hp t ht)))
  have hF0 : flatFactor a x y 0≠0 := by rw [ax104_flatFactor_zero]; exact mul_ne_zero hL0 (ne_of_gt (sub_pos.mpr hxy))
  have hD : ContinuousAt (poleDenominator a x y) 0 := by
    unfold poleDenominator
    exact (continuousAt_const.mul hF.continuousAt).mul (hL.continuousAt.pow 2)
  have hS := hasDerivAt_iff_tendsto_slope.mp hN
  have hT := hS.div (hD.tendsto.mono_left nhdsWithin_le_nhds) (ax104_poleDenominator_zero_energy_ne a ha x y hxy hp)
  apply hT.congr'
  have hnear : ∀ᶠ e in 𝓝 (0:ℝ), |e|<energyRadius M := continuous_abs.continuousAt.eventually_lt continuousAt_const hz
  filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds,
    (hL.continuousAt.eventually_ne hL0).filter_mono nhdsWithin_le_nhds,
    (hF.continuousAt.eventually_ne hF0).filter_mono nhdsWithin_le_nhds] with e he0 he hLe hFe
  have hn : e≠0 := he0
  rw [ax104_rayPole_factor a ha x y e M hm he hn (ne_of_gt (hp x ⟨le_rfl,hxy.le⟩)) (ne_of_gt (hp y ⟨hxy.le,le_rfl⟩)) hFe hLe,
    slope_fun_def_field,ax104_poleNumerator_zero a ha x y hxy hp]
  simp only [sub_zero]
  rfl

theorem ax104_rayDelta_energy_differentiable (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hp : ∀ t∈Icc x y, 0<a t) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    DifferentiableAt ℝ (fun e => rayDelta a e x y) 0 := by
  have hz : |(0:ℝ)|<energyRadius M := by simpa using ax97_energyRadius_pos M
  have hx : x∈uIcc x y := by rw [uIcc_of_le hxy.le]; exact ⟨le_rfl,hxy.le⟩
  have hy : y∈uIcc x y := by rw [uIcc_of_le hxy.le]; exact ⟨hxy.le,le_rfl⟩
  have hL := (ax97_affineLength_derivative a ha x y 0 M hm hz).differentiableAt
  have hR := (ax97_radialEndpoint_derivative a ha x y 0 M hm hz).differentiableAt
  have hJ : DifferentiableAt ℝ (radialJac a x y) 0 := by
    unfold radialJac
    exact ((ax97_moment_derivative a (fun t => (a t)^2) ha (ha.pow 2) 2 x y 0 M hm hz).div_const 2).differentiableAt
  have hqx := (ax100_root_moving_energy a (fun t => t) x 0 1 M (hm x hx) hz (hasDerivAt_id 0)).differentiableAt
  have hqy := (ax100_root_moving_energy a (fun t => t) y 0 1 M (hm y hy) hz (hasDerivAt_id 0)).differentiableAt
  have hj := ne_of_gt (ax97_radialJac_pos a ha x y 0 hxy (fun t ht => ne_of_gt (hp t ht)))
  have hr : radialEndpoint a x y 0≠0 := by rw [ax97_radialEndpoint_null]; exact ne_of_gt (sub_pos.mpr hxy)
  have ha0 := ne_of_gt (hp x ⟨le_rfl,hxy.le⟩)
  have hb0 := ne_of_gt (hp y ⟨hxy.le,le_rfl⟩)
  unfold rayDelta vanVleckCandidate
  have hc : DifferentiableAt ℝ (fun _ : ℝ => (2:ℝ)) 0 := (hasDerivAt_const (0:ℝ) (2:ℝ)).differentiableAt
  have hden := (((((hc.mul hqx).mul hqy).mul hJ).mul_const ((a x)^2)).mul_const ((a y)^2)).mul (hR.pow 2)
  apply (hL.pow 3).div hden
  simp [ax97_safeQ_zero_energy,hj,hr,ha0,hb0]

theorem ax104_rayU_energy_differentiable (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hp : ∀ t∈Icc x y, 0<a t) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    DifferentiableAt ℝ (fun e => rayU a e x y) 0 := by
  unfold rayU
  exact ((ax104_rayDelta_energy_differentiable a ha x y M hxy hp hm).hasDerivAt.sqrt
    (ne_of_gt (ax102_ray_delta_positive a ha 0 x y hxy (fun t ht => ne_of_gt (hp t ht))))).differentiableAt

theorem ax104_poleNumerator_differentiable (a : ℝ → ℝ) (ha : Continuous a) (x y M : ℝ)
    (hxy : x<y) (hp : ∀ t∈Icc x y, 0<a t) (hm : ∀ t∈uIcc x y, |a t|≤M) :
    DifferentiableAt ℝ (poleNumerator a x y) 0 := by
  have hz : |(0:ℝ)|<energyRadius M := by simpa using ax97_energyRadius_pos M
  have hL := (ax97_affineLength_derivative a ha x y 0 M hm hz).differentiableAt
  have hU := ax104_rayU_energy_differentiable a ha x y M hxy hp hm
  have hF := (ax104_flatFactor_derivative_zero a ha x y M hm).differentiableAt
  unfold poleNumerator
  exact (hL.pow 2).sub ((hU.const_mul (a x*a y)).mul hF)

theorem ax104_actual_rayPole_limit (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ)
    (hxy : x<y) (hp : ∀ t∈Icc x y, 0<a t) :
    Tendsto (rayPoleDifference a x y) (𝓝[≠] (0:ℝ))
      (𝓝 (deriv (poleNumerator a x y) 0/poleDenominator a x y 0)) := by
  obtain ⟨M,_hM,hm⟩ := ax97_scale_compact_bound a ha x y
  exact ax104_rayPole_limit_of_derivative a ha x y M _ hxy hp hm
    (ax104_poleNumerator_differentiable a ha x y M hxy hp hm).hasDerivAt

-- Transfer the punctured limit to the actual mixed coordinate Hessian.

theorem ax104_actual_geometry_pole_factor {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hn : ∀ u∈Icc lo hi, a u≠0)
    (e x y : ℝ) (he : |e|<energyRadius M) (hz : (x,y,radialEndpoint a x y e)∈shotTube a lo hi M) :
    1/(a x*a y*((radialEndpoint a x y e)^2-(y-x)^2))-
      Real.sqrt (-actualMixedBlock S x y (radialEndpoint a x y e)/((a x)^4*(a y)^4))/
      (2*familySigma S (x,y,radialEndpoint a x y e))=rayPoleDifference a x y e := by
  rw [ax102_ray_U_actual S ha hm hn e x y he hz,ax102_actual_ray_sigma S ha hm hn e x y he hz]
  rfl

theorem ax104_actual_geometry_pole_limit {a : ℝ → ℝ} {lo hi M : ℝ} (S : ShotFamily a lo hi M)
    (ha : Continuous a) (hm : ∀ u∈Icc lo hi, |a u|≤M) (hp : ∀ u∈Icc lo hi, 0<a u)
    (x y : ℝ) (hz : (x,y,y-x)∈shotTube a lo hi M) :
    Tendsto (fun e => 1/(a x*a y*((radialEndpoint a x y e)^2-(y-x)^2))-
      Real.sqrt (-actualMixedBlock S x y (radialEndpoint a x y e)/((a x)^4*(a y)^4))/
      (2*familySigma S (x,y,radialEndpoint a x y e))) (𝓝[≠] (0:ℝ))
      (𝓝 (deriv (poleNumerator a x y) 0/poleDenominator a x y 0)) := by
  have hxy : x<y := hz.2.1
  have hpos : ∀ t∈Icc x y, 0<a t := fun t ht => hp t ⟨hz.1.le.trans ht.1,ht.2.trans hz.2.2.1.le⟩
  have hn : ∀ t∈Icc lo hi, a t≠0 := fun t ht => ne_of_gt (hp t ht)
  apply (ax104_actual_rayPole_limit a ha x y hxy hpos).congr'
  have hz0 : (x,y,radialEndpoint a x y 0)∈shotTube a lo hi M := by
    rw [ax97_radialEndpoint_null]
    exact hz
  have hc : ContinuousAt (fun e : ℝ => (x,y,radialEndpoint a x y e)) 0 :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => x) 0).prodMk
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => y) 0).prodMk (ax97_radialEndpoint_continuous a ha x y).continuousAt)
  have hnear : ∀ᶠ e in 𝓝 (0:ℝ), (x,y,radialEndpoint a x y e)∈shotTube a lo hi M :=
    hc.tendsto.eventually ((ax97_shotTube_open a ha lo hi M).mem_nhds hz0)
  have he : ∀ᶠ e in 𝓝 (0:ℝ), |e|<energyRadius M :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using ax97_energyRadius_pos M)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with e h1 h2
  exact (ax104_actual_geometry_pole_factor S ha hm hn e x y h2 h1).symm

end
end EBPTransportA12

/-! A12: nonnegative Riccati remainder. This includes sub-conformal
massless scalar coupling and does not assume periodicity of the state. -/
section SubconformalA12
open Set Filter
open scoped Topology
set_option maxHeartbeats 4000000

noncomputable def qarA12FluxDensity (b r : ℝ → ℝ) (u v : ℝ → ℂ) (E t : ℝ) : ℝ :=
  qarA8FluxDensity b u v E t+r t*((u t).re^2+(u t).im^2)

theorem qar_a12_flux_derivative (q b r : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2-r t) t)
    (hu : SAP.HillComplexSolution q E u v) (t : ℝ) :
    HasDerivAt (qarA8Flux b u v) (qarA12FluxDensity b r u v E t) t := by
  have hr := hu.1.1 t
  have hi := hu.2.1 t
  have hvr := hu.1.2 t
  have hvi := hu.2.2 t
  have h := ((hr.mul hvr).add (hi.mul hvi)).sub ((hb t).mul ((hr.pow 2).add (hi.pow 2)))
  apply h.congr_deriv
  unfold qarA12FluxDensity qarA8FluxDensity
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem qar_a12_flux_continuous (q b r : ℝ → ℝ) (u v : ℝ → ℂ) (E : ℝ)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2-r t) t) (hc : Continuous r)
    (hu : SAP.HillComplexSolution q E u v) : Continuous (qarA12FluxDensity b r u v E) := by
  have hbc : Continuous b := continuous_iff_continuousAt.mpr (fun t => (hb t).continuousAt)
  have hr : Continuous (fun t => (u t).re) := continuous_iff_continuousAt.mpr (fun t => (hu.1.1 t).continuousAt)
  have hi : Continuous (fun t => (u t).im) := continuous_iff_continuousAt.mpr (fun t => (hu.2.1 t).continuousAt)
  have hvr : Continuous (fun t => (v t).re) := continuous_iff_continuousAt.mpr (fun t => (hu.1.2 t).continuousAt)
  have hvi : Continuous (fun t => (v t).im) := continuous_iff_continuousAt.mpr (fun t => (hu.2.2 t).continuousAt)
  exact ((((hvr.sub (hbc.mul hr)).pow 2).add ((hvi.sub (hbc.mul hi)).pow 2)).sub
    (continuous_const.mul ((hr.pow 2).add (hi.pow 2)))).add (hc.mul ((hr.pow 2).add (hi.pow 2)))

theorem qar_a12_flux_lower (b r : ℝ → ℝ) (u v : ℝ → ℂ) (E t : ℝ) (hr : 0≤r t) :
    qarA8FluxDensity b u v E t≤qarA12FluxDensity b r u v E t := by
  unfold qarA12FluxDensity
  exact le_add_of_nonneg_right (mul_nonneg hr (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem qar_a12_no_negative_bloch (q b r : ℝ → ℝ) (L E : ℝ) (hL : 0<L) (hE : E<0)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2-r t) t) (hp : Function.Periodic b L)
    (hc : Continuous r) (hr : ∀ t, 0≤r t) : ¬ SAP.HillBlochBand q L E := by
  rintro ⟨m,hm,u,v,hu,hn,hper⟩
  have hz := qar_ebp_n_periodic_primitive_nonnegative (qarA8Flux b u v) (qarA12FluxDensity b r u v E) L hL
    (qar_a8_flux_periodic b u v L m hp hm hper) (qar_a12_flux_continuous q b r u v E hb hc hu)
    (qar_a12_flux_derivative q b r u v E hb hu)
    (fun t => (qar_a8_flux_density_nonnegative b u v E hE.le t).trans (qar_a12_flux_lower b r u v E t (hr t)))
  have hzero : qarA8FluxDensity b u v E 0=0 := by
    apply le_antisymm _ (qar_a8_flux_density_nonnegative b u v E hE.le 0)
    calc
      qarA8FluxDensity b u v E 0 ≤ qarA12FluxDensity b r u v E 0 := qar_a12_flux_lower b r u v E 0 (hr 0)
      _ = 0 := hz 0
  have he := qar_a8_flux_zero_forces_zero b u v E hE 0 hzero
  exact hn.elim (fun h => h he.1) (fun h => h he.2)

theorem qar_a12_spectrum_nonnegative (q b r : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hpq : Function.Periodic q L)
    (hb : ∀ t, HasDerivAt b (-(q t)-b t^2-r t) t) (hpb : Function.Periodic b L)
    (hc : Continuous r) (hr : ∀ t, 0≤r t) : SAP.hillRealSpectrum hq⊆Set.Ici (0:ℝ) := by
  intro E hE
  by_contra hn
  have h := (SAP.hill_real_spectrum_iff_band (SAP.hillEnergyFrame q L hL hq hpq E) hq hpq hL).mp hE
  have hneg : E < 0 := lt_of_not_ge (fun he => hn (Set.mem_Ici.mpr he))
  exact qar_a12_no_negative_bloch q b r L E hL hneg hb hpb hc hr h

noncomputable def qarA12Coupled (a dda : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  fun t => c*qarA8Minimal a dda t
noncomputable def qarA12Remainder (a da : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  fun t => c*(1-c)*(qarA8Riccati a da t)^2

theorem qar_a12_coupled_riccati (a da dda : ℝ → ℝ) (c : ℝ) (ha : ∀ t, 0<a t)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t) (t : ℝ) :
    HasDerivAt (fun x => c*qarA8Riccati a da x)
      (-(qarA12Coupled a dda c t)-(c*qarA8Riccati a da t)^2-qarA12Remainder a da c t) t := by
  apply ((qar_a8_riccati_derivative a da dda ha hd hdd t).const_mul c).congr_deriv
  unfold qarA12Coupled qarA12Remainder
  ring

theorem qar_a12_coupled_spectrum (a da dda : ℝ → ℝ) (c L : ℝ) (hL : 0<L)
    (hc : 0≤c) (hc' : c≤1) (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA12Coupled a dda c)) (hpq : Function.Periodic (qarA12Coupled a dda c) L) :
    SAP.hillRealSpectrum hq⊆Set.Ici (0:ℝ) := by
  have hb : Function.Periodic (fun t => c*qarA8Riccati a da t) L := by
    intro t
    change c*qarA8Riccati a da (t+L)=c*qarA8Riccati a da t
    rw [qar_a8_riccati_periodic a da L hp hd t]
  have hbc : Continuous (qarA8Riccati a da) := continuous_iff_continuousAt.mpr
    (fun t => (qar_a8_riccati_derivative a da dda ha hd hdd t).continuousAt)
  have hr : Continuous (qarA12Remainder a da c) := continuous_const.mul (hbc.pow 2)
  exact qar_a12_spectrum_nonnegative _ _ _ L hL hq hpq
    (qar_a12_coupled_riccati a da dda c ha hd hdd) hb hr
    (fun t => mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc')) (sq_nonneg _))

theorem qar_a12_coupled_gapless_rigidity (a da dda : ℝ → ℝ) (c L : ℝ) (hL : 0<L)
    (hc : 0<c) (hc' : c≤1) (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA12Coupled a dda c)) (hpq : Function.Periodic (qarA12Coupled a dda c) L)
    (hs : Set.Ici (0:ℝ)⊆SAP.hillRealSpectrum hq) : ∀ t, a t=a 0 := by
  have hconst := qar_a8_zero_genus_constant _ L hL hq hpq hs
    (qar_a12_coupled_spectrum a da dda c L hL hc.le hc' ha hp hd hdd hq hpq)
  let k : ℝ := dda 0/a 0
  have he (t : ℝ) : dda t=k*a t := by
    have hh := hconst t
    unfold qarA12Coupled qarA8Minimal at hh
    have heq : -(dda t/a t)=-(dda 0/a 0) := mul_left_cancel₀ hc.ne' hh
    exact (div_eq_iff (ha t).ne').mp (neg_injective heq)
  have hdd' (t : ℝ) : HasDerivAt da (k*a t) t := by rw [← he t]; exact hdd t
  exact (qar_a6_periodic_positive_eigenprofile a da L k hL hp ha hd hdd').2

theorem qar_a12_subconformal_sap (a da dda : ℝ → ℝ) (xi L : ℝ) (hL : 0<L)
    (hx : 0≤xi) (hx' : xi<1/6) (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA12Coupled a dda (1-6*xi)))
    (hpq : Function.Periodic (qarA12Coupled a dda (1-6*xi)) L)
    (hs : SAP.HillSAPCanonicalPure hL hq hpq) : ∀ t, a t=a 0 :=
  qar_a12_coupled_gapless_rigidity a da dda (1-6*xi) L hL (by linarith) (by linarith)
    ha hp hd hdd hq hpq ((SAP.hill_sap_canonical_iff hL hq hpq).mp hs)

theorem qar_a12_coupled_positive_gap (a da dda : ℝ → ℝ) (c L : ℝ) (hL : 0<L)
    (hc : 0<c) (hc' : c≤1) (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA12Coupled a dda c)) (hpq : Function.Periodic (qarA12Coupled a dda c) L)
    (hn : ∃ t, a t≠a 0) : ∃ E : ℝ, 0<E ∧ 4<(SAP.hillEnergyTrace _ L hL hq hpq E)^2 := by
  by_contra! h
  obtain ⟨t,ht⟩ := hn
  apply ht
  exact qar_a12_coupled_gapless_rigidity a da dda c L hL hc hc' ha hp hd hdd hq hpq
    (qar_a8_positive_trace_halfline _ L hL hq hpq h) t

theorem qar_a12_coupled_instability_band (a da dda : ℝ → ℝ) (c L : ℝ) (hL : 0<L)
    (hc : 0<c) (hc' : c≤1) (ha : ∀ t, 0<a t) (hp : Function.Periodic a L)
    (hd : ∀ t, HasDerivAt a (da t) t) (hdd : ∀ t, HasDerivAt da (dda t) t)
    (hq : Continuous (qarA12Coupled a dda c)) (hpq : Function.Periodic (qarA12Coupled a dda c) L)
    (hn : ∃ t, a t≠a 0) : ∃ l E r : ℝ, 0<l ∧ l<E ∧ E<r ∧
      ∀ x∈Set.Ioo l r, 4<(SAP.hillEnergyTrace _ L hL hq hpq x)^2 := by
  obtain ⟨E,hE,hg⟩ := qar_a12_coupled_positive_gap a da dda c L hL hc hc' ha hp hd hdd hq hpq hn
  obtain ⟨l,r,hl,hlE,hEr,hband⟩ := qar_a8_open_positive_gap _ L hL hq hpq E hE hg
  exact ⟨l,E,r,hl,hlE,hEr,hband⟩

end SubconformalA12

/-! A12: explicit sufficient ultraviolet conditions in reference-adapted
coordinates. The physical asymptotics of the sampled mode observable are
not asserted by the following analytic implications. -/
section UVMajorantA12
open MeasureTheory Set Filter
open scoped Topology

noncomputable def qarA12Majorant (n : ℕ) (B h : ℝ) (p : avSpatial) : ℝ :=
  (2*B^2/h)*avDecay n p

theorem qar_a12_anisotropy_bound (K : ℝ × ℝ × ℝ) (B d : ℝ) (hB : 0≤B)
    (hd : 0≤d) (hd' : d≤1)
    (h1 : |(K.1-K.2.2)/2|≤B*d) (h2 : |K.2.1|≤B*d) :
    qarA11OffDiagonalSq K≤2*B^2*d := by
  have h1' := mul_le_mul h1 h1 (abs_nonneg _) (mul_nonneg hB hd)
  have h2' := mul_le_mul h2 h2 (abs_nonneg _) (mul_nonneg hB hd)
  have he1 : ((K.1-K.2.2)/2)^2≤(B*d)^2 := by
    calc
      _ = |(K.1-K.2.2)/2| * |(K.1-K.2.2)/2| := by
        calc
          _ = |(K.1-K.2.2)/2|^2 := (sq_abs _).symm
          _ = _ := by ring
      _ ≤ (B*d)*(B*d) := h1'
      _ = _ := by ring
  have he2 : K.2.1^2≤(B*d)^2 := by
    calc
      _ = |K.2.1| * |K.2.1| := by
        calc
          _ = |K.2.1|^2 := (sq_abs _).symm
          _ = _ := by ring
      _ ≤ (B*d)*(B*d) := h2'
      _ = _ := by ring
  have he3 : d^2≤d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')]
  have he4 := mul_le_mul_of_nonneg_left he3 (sq_nonneg B)
  unfold qarA11OffDiagonalSq
  nlinarith

theorem qar_a12_majorant_bound (K : avSpatial → ℝ × ℝ × ℝ) (n : ℕ) (B h : ℝ)
    (hB : 0≤B) (hh : 0<h) (p : avSpatial)
    (hH : h≤qarA11HalfTrace (K p))
    (h1 : |((K p).1-(K p).2.2)/2|≤B*avDecay n p)
    (h2 : |(K p).2.1|≤B*avDecay n p) :
    qarA11OffDiagonalSq (K p)/qarA11HalfTrace (K p)≤qarA12Majorant n B h p := by
  have hD := qar_a12_anisotropy_bound (K p) B (avDecay n p) hB (av_decay_positive n p).le (av_decay_le_one n p) h1 h2
  calc
    _ ≤ qarA11OffDiagonalSq (K p)/h := div_le_div_of_nonneg_left (qar_a11_offdiag_nonnegative _) hh hH
    _ ≤ (2*B^2*avDecay n p)/h := div_le_div_of_nonneg_right hD hh.le
    _ = _ := by unfold qarA12Majorant; ring

theorem qar_a12_majorant_integrable (n : ℕ) (B h : ℝ)
    (hi : Integrable (avDecay (E:=avSpatial) n) volume) :
    Integrable (qarA12Majorant n B h) volume := hi.const_mul _

theorem qar_a12_majorant_exists (B h : ℝ) : ∃ n : ℕ, Integrable (qarA12Majorant n B h) volume := by
  obtain ⟨n,hn⟩ := av_volume_decay_integrable
  exact ⟨n,qar_a12_majorant_integrable n B h hn⟩

theorem qar_a12_relative_integrable_decay_bound (S : Set avSpatial) (hS : MeasurableSet S)
    (K C : avSpatial → ℝ × ℝ × ℝ) (n : ℕ) (B h : ℝ) (hB : 0≤B) (hh : 0<h)
    (hK : ∀ p∈S, qarA8Positive (K p)) (hC : ∀ p∈S, qarA8Positive (C p))
    (hu : ∀ p∈S, 1/4≤qarA8Det (C p))
    (hi : Integrable (avDecay (E:=avSpatial) n) volume)
    (hF : IntegrableOn (fun p => qarA9Pair (K p) (C p)-qarA11HalfTrace (K p)) S volume)
    (hH : ∀ p∈S, h≤qarA11HalfTrace (K p))
    (h1 : ∀ p∈S, |((K p).1-(K p).2.2)/2|≤B*avDecay n p)
    (h2 : ∀ p∈S, |(K p).2.1|≤B*avDecay n p) :
    -(∫ p in S, qarA12Majorant n B h p)≤∫ p in S, qarA9Pair (K p) (C p)-qarA11HalfTrace (K p) := by
  exact qar_a11_reference_majorant_integral volume S hS K C _ hK hC hu
    (qar_a12_majorant_integrable n B h hi).integrableOn hF
    (fun p hp => qar_a12_majorant_bound K n B h hB hh p (hH p hp) (h1 p hp) (h2 p hp))

end UVMajorantA12

/-! Mixed positive and negative powers at a single pole: the coefficient
at exponent zero may vary in time, while every nonzero Laurent exponent
is rigid on an uncountable admissible parameter family. -/
section LaurentRigidityA12
open Set Polynomial
set_option maxHeartbeats 4000000

theorem qar_a12_profile_head (a : ℕ → ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    qarA6RealProfile a (n+1) x t=a 0 t+x*qarA6RealProfile (fun k => a (k+1)) n x t := by
  induction n with
  | zero => simp only [qarA6RealProfile, Nat.zero_add, pow_one]
  | succ n ih =>
    change qarA6RealProfile a (n+1) x t+x^(n+1+1)*a (n+1+1) t =
      a 0 t+x*(qarA6RealProfile (fun k => a (k+1)) n x t+x^(n+1)*a (n+1+1) t)
    rw [ih, pow_succ x (n+1)]
    ring

theorem qar_a12_reverse_profile (a : ℕ → ℝ → ℝ) (m : ℕ) (x t : ℝ) (hx : x≠0) :
    qarA6RealProfile a m x t=x^m*qarA6RealProfile (fun k => a (m-k)) m x⁻¹ t := by
  induction m with
  | zero => simp [qarA6RealProfile]
  | succ m ih =>
    change qarA6RealProfile a m x t+x^(m+1)*a (m+1) t =
      x^(m+1)*qarA6RealProfile (fun k => a (m+1-k)) (m+1) x⁻¹ t
    rw [qar_a12_profile_head, ih]
    have he : (fun k : ℕ => a (m+1-(k+1)))=(fun k : ℕ => a (m-k)) := by
      funext k
      congr 1
      omega
    rw [he, Nat.sub_zero, pow_succ x m]
    field_simp [hx]
    ring

theorem qar_a12_rational_reduce (a : ℕ → ℝ → ℝ) (d m : ℕ) (Q : Polynomial ℝ) (x : ℝ)
    (hm : m≤d) (hc : ∀ k, m<k → k≤d → ∀ t, a k t=a k 0)
    (h : qarA6Tail (qarA9RealRational a d Q x)) : qarA6Tail (qarA9RealRational a m Q x) := by
  induction d with
  | zero => have he : m=0 := by omega
            subst m
            exact h
  | succ d ih =>
    by_cases he : m=d+1
    · subst m; exact h
    · exact ih (by omega) (fun k hk hkd => hc k hk (by omega))
        (qar_a10_rational_truncate_tail a d Q x (hc (d+1) (by omega) (by omega)) h)

theorem qar_a12_laurent_rigidity (a : ℕ → ℝ → ℝ) (d m : ℕ) (hm : m≤d)
    (S : Set ℝ) (hS : ¬ S.Countable) (hn : ∀ x∈S, x≠0)
    (h : ∀ x∈S, qarA6Tail (qarA9RealRational a d (Polynomial.X^m) x)) :
    ∀ k, k≤d → k≠m → ∀ t, a k t=a k 0 := by
  let Q : Polynomial ℝ := Polynomial.X^m
  have hQ : Q.natDegree=m := by simp [Q,Polynomial.natDegree_pow]
  have hQc : (Q.map Complex.ofRealHom).natDegree=m := by simp [Q,Polynomial.natDegree_pow]
  have htop : ∀ k, m<k → k≤d → ∀ t, a k t=a k 0 := by
    intro k hk hkd
    apply qar_a10_rational_high_coefficients a d Q S hS _ k (by omega) (by omega) hkd
    intro x hx
    refine ⟨?_,h x hx⟩
    simpa [Q] using pow_ne_zero m (hn x hx)
  have hlow (x : ℝ) (hx : x∈S) : qarA6Tail (qarA9RealRational a m Q x) :=
    qar_a12_rational_reduce a d m Q x hm htop (h x hx)
  have hrev : ∀ x∈S, qarA6Tail (fun t => qarA6RealProfile (fun k => a (m-k)) m x⁻¹ t+0) := by
    intro x hx
    have he : qarA9RealRational a m Q x=(fun t => qarA6RealProfile (fun k => a (m-k)) m x⁻¹ t+0) := by
      funext t
      unfold qarA9RealRational Q
      rw [Polynomial.eval_pow,Polynomial.eval_X,qar_a12_reverse_profile a m x t (hn x hx),
        ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero m (hn x hx)),one_mul,add_zero]
    rw [← he]
    exact hlow x hx
  have hf : ∀ y : ℝ, {x : ℝ | x⁻¹=y}.Countable := by
    intro y
    simpa only [sub_zero] using qar_a11_reciprocal_fibers 0 y
  have hb := qar_a6_poly_reparam_rigidity (fun k => a (m-k)) m (fun x => x⁻¹) (fun _ => 0) hf S hS hrev
  intro k hkd hk t
  by_cases hg : m<k
  · exact htop k hg hkd t
  · have he := hb (m-k) (by omega) (by omega) t
    have hk' : m-(m-k)=k := by omega
    simpa only [hk'] using he

end LaurentRigidityA12

/-! ## QAR literature and research boundary (2026-12-13)

This note records external results for future formalization, not imported axioms.

* H. Olbermann, States of Low Energy on Robertson-Walker Spacetimes,
  Class. Quantum Grav. 24 (2007), 5011-5030, arXiv:0704.2986.
  States minimizing smeared energy density in the stated setting are Hadamard.
  Research route: identify the actual mode observable with the smeared stress
  tensor, construct the minimizing modes and prove the ultraviolet estimates.
  Do not infer a single minimizing state for all sampling windows, nor a
  uniform bound across cycles, merely from this existence theorem.
* R. Banerjee and M. Niedermaier, Bonus Properties of States of Low Energy,
  J. Math. Phys. 61 (2020), 103511, arXiv:2006.08685. Investigate their mode construction and
  ultraviolet expansion as a route to the A12 majorant hypotheses.
* C. J. Fewster and L. W. Osterbrink, Quantum Energy Inequalities for the
  Non-Minimally Coupled Scalar Field, J. Phys. A 41 (2008), 025402,
  arXiv:0708.2450. State-dependent bounds require special care: the subconformal
  spectral rigidity result does not imply a state-independent energy bound.
* A. T. Mithani and A. Vilenkin, Instability of an Emergent Universe (2014),
  and T. Damour and A. Vilenkin, Quantum Instability of an Oscillating Universe
  (2019): compare precise geometry, mode spectra and instability assumptions.
* Borg (1946), Its and Matveev (1975): classical inverse spectral and finite-gap
  foundations. Priority candidates to check against the KdV literature are the
  uncountable-parameter polynomial and Laurent rigidity statements and the
  theta-free rank certificates, not Floquet resonance or smeared minimization
  in isolation. No priority claim is established by this note or by Lean.

Open proof obligations: actual Hadamard reference mode asymptotics implying
A12 anisotropy bounds; state extraction and renormalized stress tensor equality;
uniformity under repeated sampling; global meromorphic continuation from SAP.
-/

end QAR
