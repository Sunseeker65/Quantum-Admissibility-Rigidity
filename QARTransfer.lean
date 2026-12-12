module

public import SAP
public import QAR

@[expose] public section

/-! SAP v1.0 transfer, pinned to the published source SHA-256
b40d1c77347c94e81606bbd6461eccd01678e9556baa089c93276a744da8e59b.
The analytic pole-model instantiation remains a separate obligation.
No changes to the SAP certificate. -/

namespace QAR

/-- Actual SAP admissibility, with continuity and periodicity witnesses. -/
def SAPAdmissible (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) : Prop :=
  ∃ (hc : Continuous q) (hp : Function.Periodic q L),
    SAP.HillSAPCanonicalPure hL hc hp

theorem sap_admissible_analytic {L : ℝ} {hL : 0 < L} {q : ℝ → ℝ}
    (h : SAPAdmissible L hL q) : ∀ t, AnalyticAt ℝ q t := by
  obtain ⟨hc, hp, hq⟩ := h
  exact (SAP.hill_sap_main_integrability hL hc hp hq).1

theorem sap_admissible_classification {L : ℝ} {hL : 0 < L} {q : ℝ → ℝ}
    (h : SAPAdmissible L hL q) :
    ∃! d : SAP.HillS300AdmissibleData L, SAP.hillS300DataPotential d = q := by
  obtain ⟨hc, hp, hq⟩ := h
  exact (SAP.hill_s300_spectral_full_classification hL hc hp).mp
    ((SAP.hill_sap_canonical_iff hL hc hp).mp hq)

/-- An interval of actual SAP potentials implies rigidity once the analytic
pole model has been instantiated. The bridge is an explicit hypothesis. -/
theorem sap_interval_rigidity {ι : Type*} {L : ℝ} (hL : 0 < L)
    (M : PoleModel (ℝ → ℝ) ι)
    (bridge : ∀ q, SAPAdmissible L hL q → M.admissible q)
    (hconst : ∀ v : ℝ → ℝ, v ∈ M.trivial → ∃ c : ℝ, ∀ t, v t = c)
    (f g : ℝ → ℝ) {lo hi : ℝ} (hlt : lo < hi)
    (h : ∀ x : ℝ, lo < x → x < hi → SAPAdmissible L hL (affine f g x)) :
    ∃ c : ℝ, ∀ t, g t = c := by
  apply hconst g
  exact interval_rigidity M hlt (fun x hx hy => bridge _ (h x hx hy))

theorem sap_three_parameter_rigidity {ι : Type*} {L : ℝ} (hL : 0 < L)
    (M : PoleModel (ℝ → ℝ) ι)
    (bridge : ∀ q, SAPAdmissible L hL q → M.admissible q)
    (hconst : ∀ v : ℝ → ℝ, v ∈ M.trivial → ∃ c : ℝ, ∀ t, v t = c)
    (f g : ℝ → ℝ) {x0 x1 x2 : ℝ} (h01 : x1 ≠ x0)
    (hr : NoIntRatio ((x2 - x0) / (x1 - x0)))
    (h0 : SAPAdmissible L hL (affine f g x0))
    (h1 : SAPAdmissible L hL (affine f g x1))
    (h2 : SAPAdmissible L hL (affine f g x2)) :
    ∃ c : ℝ, ∀ t, g t = c := by
  apply hconst g
  exact three_parameter_rigidity M h01 hr (bridge _ h0) (bridge _ h1) (bridge _ h2)

theorem sap_scalar_interval_rigidity {ι : Type*} {L : ℝ} (hL : 0 < L)
    (M : PoleModel (ℝ → ℝ) ι)
    (bridge : ∀ q, SAPAdmissible L hL q → M.admissible q)
    (hconst : ∀ v : ℝ → ℝ, v ∈ M.trivial → ∃ c : ℝ, ∀ t, v t = c)
    (a curv : ℝ → ℝ) (ha : ∀ t, 0 < a t) {lo hi : ℝ} (hlt : lo < hi)
    (h : ∀ x : ℝ, lo < x → x < hi → SAPAdmissible L hL (scalarMode a curv x)) :
    ∀ s t, a s = a t := by
  exact scalarMode_interval_rigidity M a curv ha hconst hlt
    (fun x hx hy => bridge _ (h x hx hy))

#print axioms QAR.sap_admissible_analytic
#print axioms QAR.sap_admissible_classification
#print axioms QAR.sap_interval_rigidity
#print axioms QAR.sap_three_parameter_rigidity
#print axioms QAR.sap_scalar_interval_rigidity

end QAR
