import StationaryHorizon.ShortTime
import StationaryHorizon.ExcursionCost

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

/-- The extra time on both sides keeps both comparison legs away from
zero duration, including when the excursion is near one endpoint. -/
def WindowBarrier (L : ℝ → ℝ → ℝ → ℝ → ℝ) (c ε : ℝ) : Prop :=
  ∀ x s y t : ℝ, |x-c| ≤ 1/4 → |y-c| ≤ 1/4 → 0 ≤ s → s < t → t ≤ ε →
    let d := t-s
    ∀ z r : ℝ, 3/8 ≤ |z-c| → |z-c| ≤ 1/2 → s-d/32 ≤ r → r ≤ t+d/32 →
      L x (s-d/16) z r + L z r y (t+d/16) + 1/(80*d) ≤
        L x (s-d/16) x s + L x s y t + L y t y (t+d/16)

theorem GlobalParabolicBound.window_barrier (h : GlobalParabolicBound L C) (c : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ WindowBarrier L c ε := by
  obtain ⟨δ,hδ,hh⟩ := h.short_time (|c|+2) (show (0:ℝ) < 1/12800 by norm_num)
  refine ⟨min 1 (δ/2),by positivity,?_⟩
  intro x s y t hx hy hs ht hT d z r hz hZ hr hR
  have hd : 0 < d := sub_pos.mpr ht
  have he : d = t-s := rfl
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hT
  have spatial (w : ℝ) (hw : |w-c| ≤ 1/2) : |w| ≤ |c|+2 := by
    have hw' := abs_add_le (w-c) c
    rw [sub_add_cancel] at hw'
    linarith only [hw,hw']
  have err (a u b v : ℝ) (ha : |a-c| ≤ 1/2) (hb : |b-c| ≤ 1/2)
      (hu : s-d/16 ≤ u) (hv : v ≤ t+d/16) (huv : d/32 ≤ v-u) :
      |L a u b v + (a-b)^2/(v-u)| ≤ 1/(400*d) := by
    have ht' := abs_nonneg c
    have h₃ : 0 < v-u := by linarith only [hd,huv]
    have h₄ : |u| ≤ |c|+2 := by
      rw [abs_le]
      constructor <;> linarith only [hs,ht,h₀,ht',he,hu,hv,h₃]
    have h₅ : |v| ≤ |c|+2 := by
      rw [abs_le]
      constructor <;> linarith only [hs,ht,h₀,ht',he,hu,hv,h₃]
    refine (hh a u b v (spatial _ ha) (spatial _ hb) h₄ h₅ (sub_pos.mp h₃)
      (by linarith only [hu,hv,he,h₁,hs,hδ])).trans ?_
    rw [div_le_div_iff₀ h₃ (by positivity : 0 < 400*d)]
    linarith only [huv]
  have hx' : |x-c| ≤ 1/2 := by linarith
  have hy' : |y-c| ≤ 1/2 := by linarith
  have h₂ := (abs_le.mp (err x (s-d/16) z r hx' hZ le_rfl
    (by linarith) (by linarith))).2
  have h₃ := (abs_le.mp (err z r y (t+d/16) hZ hy'
    (by linarith) le_rfl (by linarith))).2
  have h₄ := (abs_le.mp (err x (s-d/16) x s hx' hx' le_rfl
    (by linarith) (by linarith))).1
  have h₅ := (abs_le.mp (err x s y t hx' hy'
    (by linarith) (by linarith) (by linarith))).1
  have h₆ := (abs_le.mp (err y t y (t+d/16) hy' hy'
    (by linarith) le_rfl (by linarith))).1
  have hcost := excursion_cost hx hy hz hd
    (show 0 < r-(s-d/16) by linarith) (show 0 < t+d/16-r by linarith) (by linarith)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h₄ h₆
  rw [← he] at h₅
  have hsimp : 1/(40*d) = 1/(80*d)+5*(1/(400*d)) := by field_simp; ring
  linarith only [h₂,h₃,h₄,h₅,h₆,hcost,hsimp]

end StationaryHorizon
