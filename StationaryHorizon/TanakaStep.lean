import StationaryHorizon.TanakaTransform
import PathLaws.StochasticIntegral.ItoLocality
import PathLaws.StochasticIntegral.Ito.DeterministicLimits
import PathLaws.Brownian.VectorFiltration

open MeasureTheory ProbabilityTheory PathLaws Set Filter
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

noncomputable section

def pathFiltration :=
  Filtration.natural (fun t (w : WienerPath) => w t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

def pathVector (T : ℝ≥0) (u : Iic T) (w : WienerPath) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => w u.val)

theorem pathVector_brownian (T : ℝ≥0) :
    IsBrownianVectorOn pathFiltration (1 : Matrix (Fin 1) (Fin 1) ℝ) T (pathVector T) wiener :=
  (isBrownianReal_iff_forall_isBrownianVectorOn_provider
    (fun t (w : WienerPath) => w t) wiener (fun t => ContinuousMap.measurable_eval t)).mp
    DL.standardWienerPathLaw_isBrownian T

theorem reverseSign_abs (x : ℝ) : |reverseSign x| = 1 := by
  unfold reverseSign
  split <;> simp

theorem reverseSign_adapted (t : ℝ≥0) :
    Measurable[pathFiltration t] (fun w : WienerPath => reverseSign (w t)) := by
  have he : Measurable[pathFiltration t] (fun w : WienerPath => w t) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (fun w : WienerPath => w t) _ ≤
      ⨆ j ≤ t, MeasurableSpace.comap (fun w : WienerPath => w j) _
    exact le_iSup₂_of_le t le_rfl le_rfl
  exact reverseSign_measurable.comp he

variable {T : ℝ≥0}

def tanakaStep (p : TimePartition T) : PredictableElementary pathFiltration T wiener where
  count := p.count
  left k := p.point k.castSucc
  right k := p.point k.succ
  left_le_right k := p.monotone_point (Fin.castSucc_le_succ k)
  coeff k w := reverseSign (w (p.point k.castSucc))
  measurable_coeff _ := reverseSign_adapted _
  memLp_coeff k := MemLp.of_bound
    (reverseSign_measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable 1
    (.of_forall fun _ => by rw [Real.norm_eq_abs,reverseSign_abs])

theorem tanakaStep_cell (p : TimePartition T) (w : WienerPath) (u : Iic T) (k : Fin p.count)
    (hu : p.point k.castSucc < u ∧ u ≤ p.point k.succ) :
    (tanakaStep p).process u.val w = reverseSign (w (p.point k.castSucc)) := by
  have hh := p.cellSum_eq (fun i => reverseSign (w (p.point i.castSucc))) u k hu
  simp only [indicator_apply,mem_Ioc] at hh
  exact hh

theorem tanakaStep_sum (p : TimePartition T) (w : WienerPath) (hw : w 0 = 0) (u : Iic T) :
    (tanakaStep p).brownianSum (pathVector T) 0 u w =
      tanakaTransform p Finset.univ w u := by
  let f (i : Fin (p.count+1)) := w (min u.val (p.point i).val)
  have he : (∑ k : Fin p.count, (f k.succ - f k.castSucc)) = w u := by
    rw [Finset.sum_sub_distrib]
    have ha : f 0 = 0 := by simp [f,p.first,hw]
    have hb : f (Fin.last p.count) = w u := by simp [f,p.last,min_eq_left (show u.val ≤ T from u.property)]
    linarith only [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f,ha,hb]
  rw [tanakaTransform_apply,← he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change reverseSign (w (p.point k.castSucc)) *
    (w (min (p.point k.succ).val u.val) - w (min (p.point k.castSucc).val u.val)) = _
  dsimp [f]
  rw [min_comm _ u.val,min_comm (p.point k.castSucc).val u.val]
  ring!

end
end StationaryHorizon
