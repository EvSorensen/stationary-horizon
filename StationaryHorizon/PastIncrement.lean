import StationaryHorizon.DyadicRestart
import StationaryHorizon.HorizonReflection

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.Queues Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- Forward time on the left half-line, with the sign chosen to give
an increasing profile. -/
def leftIncrement (p q : PinnedPath) := rightIncrement (reversePath q) (reversePath p)

theorem leftIncrement_measurable : Measurable (Function.uncurry leftIncrement) :=
  rightIncrement_measurable.comp ((measurable_reversePath.comp measurable_snd).prodMk
    (measurable_reversePath.comp measurable_fst))

def pastInputLine (ξ : ℝ) (w : WienerPath) : PinnedPath :=
  pinPath ⟨fun y => w (-4*y).toNNReal + 2*ξ*y,by fun_prop⟩

def flatInput : PinnedPath := ⟨0,rfl⟩

/-- A measurable reconstruction from the past alone. Values of the
extension on the positive half-line do not enter the running maximum. -/
def pastIncrement (ξ : ℝ) (w : WienerPath) :=
  leftIncrement flatInput (queue (flatInput,pastInputLine ξ w)).2

theorem pastIncrement_measurable (ξ : ℝ) : Measurable (pastIncrement ξ) := by
  have hm : Measurable (pastInputLine ξ) := by
    apply measurable_pinPath.comp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    exact (ContinuousMap.measurable_eval _).add measurable_const
  have hp : Measurable (fun w : WienerPath => (flatInput,(queue (flatInput,pastInputLine ξ w)).2)) :=
    measurable_const.prodMk (measurable_queue.comp (measurable_const.prodMk hm)).snd
  exact leftIncrement_measurable.comp hp

theorem pastInputLine_half (a ξ : ℝ) (p : Fin 2 → PinnedPath) {y : ℝ} (hy : y ≤ 0) :
    pastInputLine ξ (inputHalves a ξ p).1 y = inputDiff p y := by
  have he (t : ℝ≥0) : (inputHalves a ξ p).1 t + -ξ/2*(t:ℝ) =
      inputDiff p (-(t:ℝ)/4) := by
    rw [show -ξ/2*(t:ℝ) = ξ/2*(-(t:ℝ)) by ring]
    simp only [inputHalves,pathDiff,brownianDifferencePath_apply]
    exact quarter_diff a ξ p (-(t:ℝ))
  have h₀ := he 0
  simp [inputDiff,(p 1).2,(p 0).2] at h₀
  have hi := he (-4*y).toNNReal
  rw [Real.coe_toNNReal _ (by linarith),show -(-4*y)/4 = y by ring] at hi
  change (inputHalves a ξ p).1 (-4*y).toNNReal + 2*ξ*y -
    ((inputHalves a ξ p).1 (-4*0:ℝ).toNNReal + 2*ξ*0) = _
  rw [mul_zero,show (0:ℝ).toNNReal = 0 by simp,h₀]
  linarith only [hi]

theorem left_driver_eq (a ξ : ℝ) {p : Fin 2 → PinnedPath} (hq : queue_domain (p 0) (p 1)) :
    leftIncrement (horizon 2 p 0) (horizon 2 p 1) =
      pastIncrement ξ (inputHalves a ξ p).1 := by
  let q := pastInputLine ξ (inputHalves a ξ p).1
  have he (y : ℝ) (hy : y ≤ 0) : q y - flatInput y = p 1 y - p 0 y :=
    (sub_zero _).trans (pastInputLine_half a ξ p hy)
  have hd : queue_domain flatInput q := by
    unfold queue_domain at *
    refine hq.trans_eq (liminf_congr ?_)
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    rw [he y hy]
  have hp (y : ℝ) (hy : y ≤ 0) :
      pastMax ((q : ℝ → ℝ) - flatInput) y = pastMax ((p 1 : ℝ → ℝ) - p 0) y := by
    unfold pastMax
    congr 1
    exact Set.EqOn.image_eq (fun z hz => he z (le_trans hz hy))
  ext t
  change p 0 (-(t:ℝ)) - (queue (p 0,p 1)).2 (-(t:ℝ)) =
    flatInput (-(t:ℝ)) - (queue (flatInput,q)).2 (-(t:ℝ))
  rw [queue_phi hq,queue_phi hd,hp 0 le_rfl,hp (-(t:ℝ)) (neg_nonpos.mpr t.2)]
  ring

end
end StationaryHorizon
