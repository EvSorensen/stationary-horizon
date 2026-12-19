import StationaryHorizon.MarkGrid

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.cell_factor (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {t : ℝ≥0} (ht : 0 < t)
    {A : Set WienerPath} (hA : MeasurableSet A) {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, cellMark (G ω) t A a b ∂P) =
      P {ω | G ω a t ≠ G ω b t} * restartLaw (2*(b-a)) A := by
  let Y := fun ω => rightIncrement (G ω a) (G ω b)
  have hr : RestartAtOnset P Y (2*(b-a)) := by
    have hr := h.increment_restart a (sub_pos.mpr hab)
    rw [show a+(b-a) = b by ring] at hr
    exact hr
  have he : ∀ᵐ ω ∂P, (G ω a t ≠ G ω b t ↔ onset (Y ω) ∈ Iio t) := by
    filter_upwards [hr.1,h.order hd] with ω hω ho
    exact (rightIncrement_change ho hab.le ht).trans (and_iff_right hω.1)
  have hf (s : ℝ) : Measurable (fun ω => G ω s t) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp (hm s))
  have hy : Measurable Y := rightIncrement_measurable.comp ((hm a).prodMk (hm b))
  have hs := (measurableSet_eq_fun (hf a) (hf b)).compl.inter
    ((onsetMark_measurable.comp hy) hA)
  refine (lintegral_indicator_one (μ := P) hs).trans ?_
  refine Eq.trans (measure_congr ?_) ((hr.2 (B := Iio t) measurableSet_Iio hA).trans
    (congrArg (· * restartLaw (2*(b-a)) A) (measure_congr ?_)))
  · filter_upwards [he] with ω hω
    exact propext (and_congr_left fun _ => hω)
  · filter_upwards [he] with ω hω
    exact propext hω.symm

theorem HorizonLaws.grid_factor (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {t : ℝ≥0} (ht : 0 < t)
    {A : Set WienerPath} (hA : MeasurableSet A) (n : ℕ) {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, markGrid (G ω) t A n a b ∂P) =
      (∫⁻ ω, (gridChanges (fun ξ => G ω ξ t) n a b : ℝ≥0∞) ∂P) *
        restartLaw (2*((b-a)/2^n)) A := by
  have hf (s : ℝ) : Measurable (fun ω => G ω s t) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp (hm s))
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,div_one,gridChanges_zero (fun ω ξ => G ω ξ t)]
    have hs : MeasurableSet {ω | G ω a t ≠ G ω b t} := (measurableSet_eq_fun (hf a) (hf b)).compl
    rw [lintegral_indicator_one hs]
    exact h.cell_factor hm hd ht hA hab
  | succ n ih =>
    simp only [markGrid,gridChanges,Nat.cast_add]
    rw [lintegral_add_left (measurable_markGrid hm t hA n a _) _,
      lintegral_add_left (measurable_gridChanges (X := fun ω ξ => G ω ξ t) hf n a _) _,
      ih (show a < (a+b)/2 by linarith),ih (show (a+b)/2 < b by linarith),
      show ((a+b)/2-a)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,
      show (b-(a+b)/2)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,add_mul]

end StationaryHorizon
