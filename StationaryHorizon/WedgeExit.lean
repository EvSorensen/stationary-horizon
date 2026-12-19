import StationaryHorizon.ExitBlock
import StationaryHorizon.RelaxedWedge

open MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- The part of the surviving mass whose distance from the barrier
lies in a fixed interval on the diffusive scale. -/
def middleBand (a c ε C : ℝ) (t : ℝ≥0) : Set WienerPair :=
  wedge a c t ∩ {p | remaining a t p ∈ Icc (ε * √(t:ℝ)) (C * √(t:ℝ))}

theorem measurable_remaining (a : ℝ) (t : ℝ≥0) : Measurable (remaining a t) :=
  measurable_const.sub ((ContinuousMap.measurable_eval t).comp measurable_fst)

theorem measurable_middleBand (a c ε C : ℝ) (t : ℝ≥0) :
    MeasurableSet (middleBand a c ε C t) :=
  (wedge_measurable a c t).inter ((measurable_remaining a t) measurableSet_Icc)

variable {t : ℝ≥0} {a c C ε : ℝ} {p q : WienerPair}

theorem unitScale_survives (ht : 0 < t) {w : WienerPath} (hw : unitScale t w ∈ survives 1 a) :
    w ∈ survives t (a * √(t:ℝ)) := by
  intro u hu
  have hv := hw (u/t) ((div_le_one ht).mpr hu)
  change (√(t:ℝ))⁻¹ * w (t * (u/t)) < a at hv
  rw [mul_div_cancel₀ _ ht.ne',← div_eq_inv_mul] at hv
  exact (div_lt_iff₀ (by positivity : 0 < √(t:ℝ))).mp hv

theorem exitBlock_endpoint (ht : 0 < t)
    (hq : (unitScale t q.1,unitScale t q.2) ∈ exitBlock ε c C) :
    c * (2*C * √(t:ℝ) - q.1 t) < q.2 t := by
  have h₂ : c * (2*C - (√(t:ℝ))⁻¹ * q.1 (t*1)) < (√(t:ℝ))⁻¹ * q.2 (t*1) := hq.2
  have hx : 0 < √(t:ℝ) := by positivity
  rw [mul_one] at h₂
  field_simp at h₂
  linarith only [h₂]

def lostBand (a c ε : ℝ) (t : ℝ≥0) : Set WienerPair :=
  (relaxed a c t (t+t) \ wedge a c (t+t)) ∩
    {w | ε/2 * √(t:ℝ) ≤ remaining a (t+t) w}

theorem measurable_lostBand (a c ε : ℝ) (t : ℝ≥0) : MeasurableSet (lostBand a c ε t) :=
  ((measurable_relaxed _ _ _ _).diff (wedge_measurable _ _ _)).inter
    (measurableSet_le measurable_const (measurable_remaining _ _))

theorem exitBlock_forces_loss (ht : 0 < t) (he : 0 < ε) (hc : 0 ≤ c)
    (hp : p ∈ middleBand a c ε C t)
    (hq : (unitScale t q.1,unitScale t q.2) ∈ exitBlock ε c C)
    (h₁ : q.1 0 = 0) (h₂ : q.2 0 = 0) :
    pairRestart t p q ∈ lostBand a c ε t := by
  have hs := unitScale_survives ht hq.1
  have hl : ε * √(t:ℝ) ≤ a - p.1 t := hp.2.1
  have hu : a - p.1 t ≤ C * √(t:ℝ) := hp.2.2
  have hq' : q.1 ∈ survives t (a - p.1 t) := fun u h =>
    (hs u h).trans_le ((mul_le_mul_of_nonneg_right (half_le_self he.le) (sqrt_nonneg _)).trans hl)
  refine ⟨⟨⟨(wedge_restart le_rfl a c p q).mpr hp.1,(restart_survives hp.1.1 h₁).mpr hq'⟩,?_⟩,?_⟩
  · intro hw
    have hv := (le_abs_self _).trans (hw.2 (t+t) le_rfl)
    simp only [pairRestart,restart_above _ _ _ h₁,restart_above _ _ _ h₂] at hv
    have hb := (neg_le_abs _).trans (hp.1.2 t le_rfl)
    linarith only [hv,hb,mul_le_mul_of_nonneg_left hu hc,exitBlock_endpoint ht hq]
  · change ε/2 * √(t:ℝ) ≤ a - restartAt t (p.1,q.1) (t+t)
    rw [restart_above _ _ _ h₁]
    linarith only [hl,hs t le_rfl]

end
end StationaryHorizon
