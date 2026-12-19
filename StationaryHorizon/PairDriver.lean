import StationaryHorizon.PastIncrement
import StationaryHorizon.PastRestart

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def gapPair (p q : PinnedPath) : WienerPair :=
  (leftIncrement p q,rightIncrement p q)

def splitDriver (ξ : ℝ) (p : WienerPair) : WienerPair :=
  (pastIncrement ξ p.1,independentGap ξ p)

theorem measurable_splitDriver (ξ : ℝ) : Measurable (splitDriver ξ) :=
  ((pastIncrement_measurable ξ).comp measurable_fst).prodMk (measurable_independentGap ξ)

/-- Both halves must be realized from the same input pair to preserve
their dependence through the barrier. -/
theorem HorizonLaws.gapPair_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (a : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasLaw (fun ω => gapPair (G ω a) (G ω (a+ξ)))
      (doubleWiener.map (splitDriver ξ)) P := by
  let b : Fin 2 → ℝ := ![a,a+ξ]
  have hb : StrictMono b := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    rw [hi,hj]
    exact lt_add_of_pos_right _ hξ
  obtain ⟨ν,hν,hw,hl⟩ := h 2 b hb
  let R := fun p : Fin 2 → PinnedPath => gapPair (p 0) (p 1)
  have hpair : Measurable (fun p : Fin 2 → PinnedPath => (p 0,p 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm : Measurable R := (leftIncrement_measurable.comp hpair).prodMk
    (rightIncrement_measurable.comp hpair)
  have he := (show HasLaw R ((profileLaw ν).map R) (profileLaw ν) from
    ⟨hm.aemeasurable,rfl⟩).comp hl
  have hp := inputHalves_law (a := a) (ξ := ξ) (hw 0) (hw 1)
  refine ⟨he.aemeasurable,he.map_eq.trans ?_⟩
  change ((Measure.pi ν).map (horizon 2)).map R =
    (wiener.prod wiener).map (splitDriver ξ)
  rw [← hp.map_eq,Measure.map_map hm (measurable_horizon 2),
    Measure.map_map (measurable_splitDriver ξ) hp.measurable]
  apply Measure.map_congr
  have hs (i : Fin 2) := (measurePreserving_eval ν i).quasiMeasurePreserving.ae
    (brownian_slope (hw i))
  filter_upwards [hs 0,hs 1] with p h₁ h₂
  have hq := (queue_slopes h₁ h₂
    (mul_lt_mul_of_pos_left (hb (show 0 < (1:Fin 2) by decide)) two_pos)).1
  exact Prod.ext (left_driver_eq a ξ (p := p) hq) (gap_driver_eq a ξ (p := p) hq)

end
end StationaryHorizon
