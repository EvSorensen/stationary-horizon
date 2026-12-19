import StationaryHorizon.WedgeMass
import StationaryHorizon.RowArray
import StationaryHorizon.Halves
import PathLaws.Brownian.DriftedLaws

open MeasureTheory ProbabilityTheory PathLaws
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def wienerLine (a b : ℝ) (p : WienerPair) : WienerPath := a • p.1 + b • p.2

theorem wienerLine_measurable (a b : ℝ) : Measurable (wienerLine a b) := by
  unfold wienerLine
  fun_prop

private def positivePath (w : C(ℝ,ℝ)) : WienerPath :=
  ⟨fun t => w t, w.continuous.comp NNReal.continuous_coe⟩

private theorem positive_meas : Measurable positivePath :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t:ℝ)

/-- Orthogonal transforms of independent Wiener paths preserve their product law. -/
theorem wiener_rotation {a b c d : ℝ} (h : a^2 + b^2 = 1) (k : c^2 + d^2 = 1)
    (e : a*c + b*d = 0) :
    MeasurePreserving (fun p => (wienerLine a b p,wienerLine c d p)) doubleWiener doubleWiener := by
  obtain ⟨μ,hμ,hb⟩ := standard_row_exists
  have hx : IsTwoSidedBrownianReal Prod.fst (μ.prod μ) := hb.of_identDistrib
    ⟨aemeasurable_id,measurable_fst.aemeasurable,Measure.map_id.trans measurePreserving_fst.map_eq.symm⟩
  have hy : IsTwoSidedBrownianReal Prod.snd (μ.prod μ) := hb.of_identDistrib
    ⟨aemeasurable_id,measurable_snd.aemeasurable,Measure.map_id.trans measurePreserving_snd.map_eq.symm⟩
  have hi : IndepFun Prod.fst Prod.snd (μ.prod μ) := indepFun_prod measurable_id measurable_id
  have h₁ := (isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mp hx
  have h₂ := (isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mp hy
  have hl : MeasurePreserving positivePath μ wiener := wiener_of_brownian positive_meas hb.1
  let L := fun (u v : ℝ) (p : C(ℝ,ℝ) × C(ℝ,ℝ)) => positivePath (u • p.1 + v • p.2)
  have law (u v : ℝ) (hu : u^2 + v^2 = 1) : MeasurePreserving (L u v) (μ.prod μ) wiener := by
    have hh := brownian_linear_combination h₁ h₂ hi u v (by simpa only [mul_one,hu] using zero_lt_one)
    simp only [mul_one,hu,mul_zero,add_zero] at hh
    apply wiener_of_brownian _ ((isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mpr hh).1
    exact positive_meas.comp (by fun_prop : Measurable (fun p : C(ℝ,ℝ) × C(ℝ,ℝ) => u • p.1 + v • p.2))
  have hi' : IndepFun (L a b) (L c d) (μ.prod μ) :=
    (brownian_orthogonal_combinations_independent h₁ h₂ hi a b c d e).comp positive_meas positive_meas
  have hp := law a b h
  have hq := law c d k
  have hm := (wienerLine_measurable a b).prodMk (wienerLine_measurable c d)
  refine ⟨hm,?_⟩
  rw [show doubleWiener = (μ.prod μ).map (Prod.map positivePath positivePath) from
    (hl.prod hl).map_eq.symm, Measure.map_map hm (hl.prod hl).measurable, (hl.prod hl).map_eq]
  exact (hi'.map_prod_eq_prod_map_map hp.measurable.aemeasurable hq.measurable.aemeasurable).trans
    (congrArg₂ Measure.prod hp.map_eq hq.map_eq)

theorem wienerLine_law {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (wienerLine a b) doubleWiener wiener :=
  (measurePreserving_fst (μ := wiener) (ν := wiener)).comp
    (wiener_rotation (c := -b) (d := a) h (by rw [neg_sq,add_comm,h]) (by ring))

end
end StationaryHorizon
