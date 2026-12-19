import StationaryHorizon.ExponentialPast
import StationaryHorizon.ExponentialGap

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)

def maximumFuture (t ξ : ℝ) (w : Paths) :=
  sSup ((fun u => w u + ξ/2*(u:ℝ)) '' Icc 0 (2*t).toNNReal)

theorem maximumFuture_le (t ξ z : ℝ) (w : Paths) :
    maximumFuture t ξ w ≤ z ↔ ∀ u ≤ (2*t).toNNReal, w u + ξ/2*(u:ℝ) ≤ z := by
  have hc : Continuous (fun u : ℝ≥0 => w u + ξ/2*(u:ℝ)) :=
    w.continuous.add (continuous_const.mul NNReal.continuous_coe)
  rw [maximumFuture, csSup_le_iff (isCompact_Icc.bddAbove_image hc.continuousOn)
    ((nonempty_Icc.mpr zero_le).image _)]
  constructor
  · exact fun h u hu => h _ ⟨u,⟨zero_le,hu⟩,rfl⟩
  · rintro h _ ⟨u,hu,rfl⟩
    exact h u hu.2

theorem measurable_maximumFuture (t ξ : ℝ) : Measurable (maximumFuture t ξ) := by
  apply measurable_of_Iic
  intro z
  have h (u : ℝ≥0) : IsClosed {w : Paths | w u + ξ/2*(u:ℝ) ≤ z} :=
    isClosed_le ((continuous_eval_const u).add continuous_const) continuous_const
  change MeasurableSet {w | maximumFuture t ξ w ≤ z}
  simp only [maximumFuture_le, ofPred_forall]
  exact (isClosed_iInter fun u => isClosed_iInter fun _ => h u).measurableSet

/-- The gap between the two independent Brownian maxima. The first
coordinate runs backward from the cut, the second forward. -/
theorem brownian_gap_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → Paths}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P)
    (hx : HasLaw X wiener P) (hy : HasLaw Y wiener P)
    {t ξ z : ℝ} (ht : 0 < t) (hξ : 0 < ξ) (hz : 0 ≤ z) :
    P.real {ω | max (maximumFuture t ξ (Y ω) - maximumPast ξ (X ω)) 0 ≤ z} =
      incrementFormula t ξ z := by
  have he := measurable_maximumPast ξ
  have hm := measurable_maximumFuture t ξ
  refine independent_gap_cdf ht hξ hz (hm.comp hY) (he.comp hX) (hi.comp he hm)
    ((maximumPast_law hξ).comp hx) ?_
  intro b hb
  have hs : MeasurableSet {w | maximumFuture t ξ w ≤ b} := hm measurableSet_Iic
  change P.real (Y ⁻¹' {w | maximumFuture t ξ w ≤ b}) = _
  rw [measureReal_def, ← Measure.map_apply hY hs, hy.map_eq,
    ← varianceTwo_maximum ht ξ hb, measureReal_def]
  simp only [maximumFuture_le]

/-- In the paper's normalization the window [-x,x] has effective time 4x. -/
theorem brownian_gap_corrected {x ξ z : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (hz : 0 ≤ z) :
    (wiener.prod wiener).real {p |
      max (maximumFuture (4*x) ξ p.2 - maximumPast ξ p.1) 0 ≤ z} =
      correctedIncrementCDF x ξ z := by
  rw [correctedIncrementCDF_eq]
  have hi : IndepFun Prod.fst Prod.snd (wiener.prod wiener) :=
    indepFun_prod measurable_id measurable_id
  exact brownian_gap_cdf measurable_fst measurable_snd hi
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw (by positivity) hξ hz

end
end StationaryHorizon
