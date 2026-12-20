module

public import StationaryHorizon.Coupling
public import StationaryHorizon.EnvironmentExit
public import StationaryHorizon.SheetTail

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.DL PathLaws.DL.Draft
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Properties of a sequence of finite environments coupled to a single sheet.
The formula is only required on ordered physical endpoints. -/
structure SheetApproximation (P : Measure Ω) (L : Ω → C(ℝ × ℝ, ℝ))
    (S : ℕ → Ω → C(ℝ × ℝ, ℝ)) (W : (k : ℕ) → Ω → RowProfiles k) (s : ℕ → ℝ) : Prop where
  scale : Tendsto s atTop atTop
  measurable : Measurable L
  rows_measurable : ∀ k, Measurable (W k)
  brownian : ∀ k i, IsTwoSidedBrownianReal (fun ω => W k ω i) P
  independent : ∀ k, iIndepFun (fun i ω => W k ω i) P
  formula : ∀ k ω x y (h : start (s k) x ≤ endpoint (s k) y),
    S k ω (x,y) = s k * (lastPassage (W k ω) ⟨(start (s k) x, endpoint (s k) y), h⟩ -
      2*(s k)^3 - 2*(y-x)*s k)
  error : AirySheetErrorsAsymptoticallySmall P (fun k ω => S k ω - L ω)
  tail : ∃ C a : ℝ, 0 < a ∧ ∀ x y u : ℝ, 0 < u →
    P.real {ω | u < |L ω (x,y) + (x-y)^2|} ≤ C * Real.exp (-a * u ^ ((3 : ℝ)/2))

namespace SheetApproximation

variable {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → C(ℝ × ℝ, ℝ)}
    {S : ℕ → Ω → C(ℝ × ℝ, ℝ)} {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}
    (h : SheetApproximation P L S W s)
include h

omit [IsProbabilityMeasure P] in
theorem passage_formula (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ x y, start (s k) x ≤ endpoint (s k) y →
      S k ω (x,y) = scaledPassage (s k) (drivers (W k ω)) k x y := by
  filter_upwards [rows_drivers (h.brownian k)] with ω he
  intro x y hxy
  let t : TimeInterval := ⟨(start (s k) x, endpoint (s k) y), hxy⟩
  rw [h.formula k ω x y hxy]
  have hp := passage_eq_lastPassage (drivers (W k ω)) k t
  rw [he] at hp
  unfold scaledPassage
  rw [← hp]

theorem increment_limit (z x y : ℝ) :
    TendstoInMeasure P (fun k ω =>
      scaledPassage (s k) (drivers (W k ω)) k z y - scaledPassage (s k) (drivers (W k ω)) k z x)
      atTop (fun ω => L ω (z,y) - L ω (z,x)) := by
  refine (coupled_sheet_increment h.error (z,x) (z,y)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventual_guard h.scale z x, eventual_guard h.scale z y] with k hx hy
  filter_upwards [h.passage_formula k] with ω he
  rw [he _ _ hx, he _ _ hy]

variable {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]

/-- Both tails of the exit from a variance-two horizon in scaled coordinates.
The window is chosen first and then the number of rows is taken large. -/
theorem exit_tight (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (i : Fin n) (x : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ k in atTop, (P.prod (profileLaw ν))
      {w | (m : ℝ) < |scaledExit (s k) (drivers (W k w.1)) (w.2 i) k x|} < ε := by
  obtain ⟨C, d, hd, ht⟩ := h.tail
  have hp := ENNReal.half_pos hε.ne'
  have side (q y : ℝ) (hq : 0 < q*(y-x)) :=
    environment_exit_tight ha hν h.scale h.rows_measurable h.brownian h.independent
      h.measurable hq (fun z => h.increment_limit z x y) (sheet_sublinear hd ht q) i hp
  filter_upwards [side 1 (x+1) (by linarith), side (-1) (x-1) (by linarith)] with m h₁ h₂
  filter_upwards [h₁, h₂] with k hr hl
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hr hl).trans_eq (ENNReal.add_halves ε)))
  intro w hw
  simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] at hw ⊢
  rcases hw with hw | hw
  · left
    linarith only [hw]
  · right
    linarith only [hw]

end SheetApproximation
end StationaryHorizon
