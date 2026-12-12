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
        convert h using 1 <;> omega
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
  rw [e1,e2,e3] <;> exact ⟨rfl,rfl,rfl⟩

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
  simp [qarA4AffineJet,Polynomial.coeff_add,Polynomial.coeff_C_mul]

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
      rw [ht,hm a List.mem_cons_self he,if_pos he]
      ring
    · have hd : (qarA4ParamMon f g t a.2).natDegree<n :=
        lt_of_le_of_lt (qar_a4_param_mon_degree f g t a.2)
          (lt_of_le_of_ne (h a List.mem_cons_self) he)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd,if_neg he]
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
    · rw [h,if_pos rfl]; ring
    · rw [if_neg h]; ring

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
  simpa [c] using he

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
    simp [Polynomial.coeff_X_pow, hne, Ne.symm hne, hji, Ne.symm hji]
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
    simp [qarA5Leading] <;> ring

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
  simpa [d] using hz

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
    congr 1 <;> ring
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
      field_simp [sub_ne_zero.mpr hne] <;> ring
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
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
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
      (hp : Function.Periodic (fun t => f t+x*g t) L),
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
      field_simp [sub_ne_zero.mpr hne] <;> ring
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
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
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
    ∃ (L : ℝ) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (c : ℝ),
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
      rw [hh,hm a List.mem_cons_self he,if_pos he]
      ring
    · have hh : a.2.length<n := lt_of_le_of_ne (h a List.mem_cons_self) he
      have hlt : d*a.2.length<d*n := Nat.mul_lt_mul_of_pos_left hh hd0
      have hz := lt_of_le_of_lt (qar_a6_jet_mon_degree J d hd t a.2) hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hz,if_neg he]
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
      simp [Polynomial.coeff_X_pow,he,Ne.symm he]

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
    simp [qarA6RealProfile] <;> ring

theorem qar_a6_tail_smooth (q : ℝ → ℝ) (h : qarA6Tail q) : SAP.HillSmooth q := by
  obtain ⟨c,hc⟩ := h
  have hs := qar_a6_any_smooth _ hc
  have hh := hs.sub (contDiff_const : SAP.HillSmooth (fun _ : ℝ => c))
  have he : (fun t => q t+c-c)=q := by funext t; ring
  rwa [he] at hh

theorem qar_a6_sample_nodes (S : Set ℝ) (hS : S.Infinite) (d : ℕ) :
    ∃ v : Fin (d+1) → ℝ, Function.Injective v ∧ ∀ i, v i∈S := by
  letI : Infinite ↥S := Set.infinite_coe_iff.mpr hS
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
    · simp only [b,if_neg hi]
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
      · simpa only [hz, if_true] using SAP.hill_smooth_add (h i hi) (SAP.hill_smooth_const (k:ℝ))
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
    simpa using hP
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
    rw [hconst t] <;> ring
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

end QAR
