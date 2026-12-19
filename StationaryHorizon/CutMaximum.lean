import StationaryHorizon.Maximizers
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Real Set

namespace StationaryHorizon

noncomputable section

/-- A measurable supremum on the evaluation sigma algebra. It agrees
with the true maximum whenever the profile is continuous and attains one. -/
def rationalMax (f : ℝ → ℝ) := (⨆ q : ℚ, (f q : EReal)).toReal

theorem measurable_rationalMax : Measurable rationalMax :=
  measurable_ereal_toReal.comp (Measurable.iSup fun q : ℚ =>
    continuous_coe_real_ereal.measurable.comp (measurable_pi_apply (q:ℝ)))

theorem rationalMax_eq {f : ℝ → ℝ} {x : ℝ} (hc : Continuous f) (hx : x ∈ maximizers f) :
    rationalMax f = f x := by
  have he : (⨆ q : ℚ, (f q : EReal)) = (f x : EReal) := by
    refine le_antisymm (iSup_le fun q => EReal.coe_le_coe_iff.mpr (hx q)) ?_
    exact Rat.denseRange_cast.induction_on
      (p := fun y => (f y : EReal) ≤ ⨆ q : ℚ, (f q : EReal)) x
      (isClosed_le (continuous_coe_real_ereal.comp hc) continuous_const)
      (fun q => le_iSup (fun r : ℚ => (f r : EReal)) q)
  rw [rationalMax,he,EReal.toReal_coe]

def cutMaximum (r : ℝ → ℝ) (m : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :=
  rationalMax (fun y => p.1 (r y) + √2*p.2 (r y) + m*r y)

theorem measurable_cutMaximum (r : ℝ → ℝ) (m : ℝ) : Measurable (cutMaximum r m) := by
  apply measurable_rationalMax.comp
  apply Measurable.of_eval
  intro y
  exact (((measurable_pi_apply _).comp measurable_fst).add
    (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))).add measurable_const

theorem cutMaximum_eq {r w L B F : ℝ → ℝ} {x c m : ℝ}
    (hr : Continuous r) (hc : Continuous F) (hF : ∀ y, F y = L y + √2*B y + m*y)
    (hw : ∀ y, w (r y) = B (r y) - c) (hx : x ∈ maximizers F) (he : r x = x) :
    cutMaximum r m (L,w) = F x - √2*c := by
  have hq : (fun y => L (r y) + √2*w (r y) + m*r y) =
      (fun y => F (r y) - √2*c) := by
    funext y
    rw [hF,hw]
    ring
  unfold cutMaximum
  dsimp only
  rw [hq,rationalMax_eq (x := x) (f := fun y => F (r y) - √2*c) (by fun_prop) ?_,he]
  intro z
  dsimp only [Function.comp_apply]
  rw [he]
  linarith only [hx (r z)]

end
end StationaryHorizon
