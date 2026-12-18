import StationaryHorizon.FamilyOrder

open PathLaws.Queues MeasureTheory ProbabilityTheory Set

namespace StationaryHorizon

/-- Absolute increments of the difference on the square of the window. -/
def gapRange (p q : PinnedPath) (x : ℝ) : Set ℝ :=
  {z | ∃ a ∈ Icc (-x) x, ∃ b ∈ Icc (-x) x,
    z = |(q b - q a) - (p b - p a)|}

theorem gapRange_sup {p q : PinnedPath} {x : ℝ} (hx : 0 ≤ x)
    (ho : ∀ a b : ℝ, a ≤ b → p b - p a ≤ q b - q a) :
    sSup (gapRange p q x) = (q x - q (-x)) - (p x - p (-x)) := by
  have hl : -x ≤ x := by linarith
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨-x, ⟨le_rfl, hl⟩, x, ⟨hl,le_rfl⟩, (abs_of_nonneg (sub_nonneg.mpr (ho _ _ hl))).symm⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact abs_le.mpr ⟨by linarith only [ho _ _ hb.1, ho _ _ ha.2],
      by linarith only [ho _ _ ha.1, ho _ _ hb.2]⟩

/-- The first equality of Theorem D.5(iv). -/
theorem HorizonLaws.gap_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G) {x ξ : ℝ}
    (hx : 0 < x) (hξ : 0 < ξ) (ξ₀ z : ℝ) :
    P {ω | sSup (gapRange (G ω ξ₀) (G ω (ξ₀+ξ)) x) ≤ z} =
    P {ω | (G ω (ξ₀+ξ) x - G ω (ξ₀+ξ) (-x)) - (G ω ξ₀ x - G ω ξ₀ (-x)) ≤ z} := by
  apply measure_congr
  filter_upwards [h.pair_order (show ξ₀ < ξ₀+ξ by linarith)] with ω hω
  simp only [gapRange_sup hx.le hω]

end StationaryHorizon
