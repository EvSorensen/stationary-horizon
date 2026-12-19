import StationaryHorizon.DyadicRestart
import StationaryHorizon.JumpOnset
import StationaryHorizon.MeanOn

open MeasureTheory PathLaws PathLaws.Queues Set
open scoped ENNReal NNReal

namespace StationaryHorizon

noncomputable section

/-- Each occupied cell gets weight one if the restarted increment
belongs to the prescribed mark event, and zero otherwise. -/
def cellMark (g : ℝ → PinnedPath) (t : ℝ≥0) (A : Set WienerPath) (a b : ℝ) : ℝ≥0∞ :=
  {f : ℝ → PinnedPath | f a t ≠ f b t ∧ onsetMark (rightIncrement (f a) (f b)) ∈ A}.indicator
    (fun _ => 1) g

def markGrid (g : ℝ → PinnedPath) (t : ℝ≥0) (A : Set WienerPath) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0, a, b => cellMark g t A a b
  | n+1, a, b => markGrid g t A n a ((a+b)/2) + markGrid g t A n ((a+b)/2) b

theorem markGrid_le (g : ℝ → PinnedPath) (t : ℝ≥0) (A : Set WienerPath) (n : ℕ)
    (a b : ℝ) : markGrid g t A n a b ≤ (gridChanges (fun ξ => g ξ t) n a b : ℝ≥0∞) := by
  induction n generalizing a b with
  | zero =>
    by_cases he : g a t = g b t
    · simp [markGrid,gridChanges,cellMark,indicator,he]
    · simp [markGrid,gridChanges,cellMark,indicator,he]
      split <;> simp
  | succ n ih =>
    rw [markGrid,gridChanges,Nat.cast_add]
    exact add_le_add (ih _ _) (ih _ _)

theorem rightIncrement_mono {g : ℝ → PinnedPath} (ho : OrderedProfiles g) {a b : ℝ}
    (hab : a ≤ b) : Monotone (rightIncrement (g a) (g b)) := by
  intro s t hst
  change g b s - g a s ≤ g b t - g a t
  linarith only [ho a b hab s t (NNReal.coe_le_coe.mpr hst)]

theorem rightIncrement_change {g : ℝ → PinnedPath} (ho : OrderedProfiles g) {a b : ℝ}
    (hab : a ≤ b) {t : ℝ≥0} (ht : 0 < t) :
    g a t ≠ g b t ↔ (PositiveTimes (rightIncrement (g a) (g b))).Nonempty ∧
      onset (rightIncrement (g a) (g b)) < t := by
  rw [onset_lt (rightIncrement_mono ho hab) ht]
  change g a t ≠ g b t ↔ 0 < g b t - g a t
  have hh := ho a b hab 0 t t.2
  rw [(g a).2,(g b).2,sub_zero,sub_zero] at hh
  exact ⟨fun h => sub_pos.mpr (hh.lt_of_ne h),fun h => (sub_pos.mp h).ne⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem measurable_markGrid (hm : ∀ t, Measurable (fun ω => G ω t)) (t : ℝ≥0)
    {A : Set WienerPath} (hA : MeasurableSet A) (n : ℕ) (a b : ℝ) :
    Measurable (fun ω => markGrid (G ω) t A n a b) := by
  induction n generalizing a b with
  | zero =>
    have hf (s : ℝ) : Measurable (fun ω => G ω s t) :=
      (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp (hm s))
    have hy := onsetMark_measurable.comp
      (rightIncrement_measurable.comp ((hm a).prodMk (hm b)))
    exact measurable_const.indicator ((measurableSet_eq_fun (hf a) (hf b)).compl.inter (hy hA))
  | succ n ih => exact (ih _ _).add (ih _ _)

end
end StationaryHorizon
