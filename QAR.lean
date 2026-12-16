0s
Run python3 -c "import pathlib,hashlib; assert hashlib.sha256(pathlib.Path('qar_report.py').read_text().encode()).hexdigest() == '22e7d30c6711508059f6b064ffe6d5a2b6c4c62c88bba4671354959b1f82b2ee', 'Incomplete or changed qar_report.py'"
QAR full dynamic axiom and diagnostics report

PREPARE: success

PYTHON_CHECKS: success

LEAN_SETUP: success

LEAN_CHECKS: failure

11f8e4e95050b008d23bcc871b6f5caf0cc6745a

Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

Registered: 7199

{
  "green": false,
  "error": "Lake build failed: 1"
}

Python: 26/26 checks; green=True

Lean diagnostic blocks (complete goals):

error: QAR.lean:78696:76: Application type mismatch: The argument
  hl
has type
  ‖p‖⁻¹ ≤ ↑j + 1
but is expected to have type
  ↑j + 1 ≤ ‖p‖⁻¹
in the application
  (inv_le_inv₀ (inv_pos.mpr hn)
        (have this := ?m.190;
        this)).mpr
    hl

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLE ↦ 4

error: QAR.lean:78697:2: Type mismatch: The rewritten hypothesis
  h
has type
  ‖p‖ ≤ (↑j + 1)⁻¹
but is expected to have type
  (↑j + 1)⁻¹ ≤ ‖p‖

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLE ↦ 4

error: QAR.lean:78933:71: Application type mismatch: The argument
  n
has type
  ℝ
but is expected to have type
  ℕ
in the application
  d n

error: QAR.lean:78973:8: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  qarA41RenormalizedDensity M a R t - qarA20PointSplitEnergy M (a t) t
in the target expression
  Tendsto (fun j => qarA42RefCut M (a t) t j - J j t) atTop
    (𝓝 ((fun t => qarA41RenormalizedDensity M a R t - qarA20PointSplitEnergy M (a t) t) t))

case mpr
M : QARModelA18
a R : ℝ → ℝ
J : ℕ → ℝ → ℝ
h : ∀ (t : ℝ), Tendsto (fun j => qarA42RawCut M (a t) t j - J j t) atTop (𝓝 (qarA41RenormalizedDensity M a R t))
t : ℝ
hr :
  Tendsto (fun j => qarA42RefCut M (a t) t j - J j t) atTop
    (𝓝 ((fun t => qarA41RenormalizedDensity M a R t - qarA20PointSplitEnergy M (a t) t) t))
he : qarA41RenormalizedDensity M a R t - qarA20PointSplitEnergy M (a t) t = R t
⊢ Tendsto (fun j => qarA42RefCut M (a t) t j - J j t) atTop (𝓝 (R t))

error: QAR.lean:79106:6: Tactic `rewrite` failed: motive is not type correct:
  fun _a => Ici 0 ⊆ SAP.hillRealSpectrum ⋯
Error: Application type mismatch: The argument
  M.hq
has type
  SmoothR M.q
but is expected to have type
  ContDiff ℝ (↑⊤) _a
in the application
  ContDiff.continuous M.hq

Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.

Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and 'Decidable' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well).

M : QARModelA18
hb : Function.Periodic M.b M.L
a da dda S : ℝ → ℝ
ha : ∀ (t : ℝ), 0 < a t
hap : Function.Periodic a M.L
hd : ∀ (t : ℝ), HasDerivAt a (da t) t
hdd : ∀ (t : ℝ), HasDerivAt da (dda t) t
hq : M.q = qarA8Minimal a dda
J : ℕ → ℝ → ℝ
hJ : ∀ (j : ℕ), Function.Periodic (J j) M.L
h : ∀ (t : ℝ), Tendsto (fun j => qarA42RawCut M (a t) t j - J j t) atTop (𝓝 (S t))
hS : Function.Periodic S M.L
hs : Ici 0 ⊆ SAP.hillRealSpectrum ⋯
hc : Continuous (qarA8Minimal a dda)
hp : Function.Periodic (qarA8Minimal a dda) M.L
⊢ ∀ (t : ℝ), a t = a 0

error: QAR.lean:79140:25: Unknown identifier `pow_eq_zero`

error: QAR.lean:79140:42: Unknown identifier `pow_eq_zero`

error: QAR.lean:79203:6: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  qarA18C (qarA41CycleModel M n) ‖p‖ = qarA18C M ‖p‖
in the target expression
  0 < qarA41SampleDensity M n p ↔ qarA18C (qarA41CycleModel M n) ‖p‖ ≠ qarA18C M ‖p‖

M : QARModelA18
n : ℕ
p : avSpatial
hp : p ≠ 0
⊢ 0 < qarA41SampleDensity M n p ↔ qarA18C (qarA41CycleModel M n) ‖p‖ ≠ qarA18C M ‖p‖

error: QAR.lean:79267:13: Type mismatch
  MeasureTheory.integral_zero
has type
  ∀ (α : Type ?u.30) (G : Type ?u.29) [inst : NormedAddCommGroup G] [inst_1 : NormedSpace ℝ G] {m : MeasurableSpace α}
    {μ : Measure α}, ∫ (x : α), 0 ∂μ = 0
but is expected to have type
  ∫ (_p : avSpatial), 0 = 0

error: QAR.lean:79294:6: Tactic `rewrite` failed: motive is not type correct:
  fun _a => Ici 0 ⊆ SAP.hillRealSpectrum ⋯
Error: Application type mismatch: The argument
  M.hq
has type
  SmoothR M.q
but is expected to have type
  ContDiff ℝ (↑⊤) _a
in the application
  ContDiff.continuous M.hq

Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.

Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and 'Decidable' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well).

M : QARModelA18
hb : Function.Periodic M.b M.L
a da dda : ℝ → ℝ
ha : ∀ (t : ℝ), 0 < a t
hap : Function.Periodic a M.L
hd : ∀ (t : ℝ), HasDerivAt a (da t) t
hdd : ∀ (t : ℝ), HasDerivAt da (dda t) t
hq : M.q = qarA8Minimal a dda
h : qarA41SampleEnergy M 1 = 0
hs : Ici 0 ⊆ SAP.hillRealSpectrum ⋯
hc : Continuous (qarA8Minimal a dda)
hp : Function.Periodic (qarA8Minimal a dda) M.L
⊢ ∀ (t : ℝ), a t = a 0

error: build failed

Result: FAILED

FAIL: LEAN_CHECKS: failure

FAIL: Lean certificate: Lean audit not green
Error: Process completed with exit code 1.
