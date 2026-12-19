import StationaryHorizon.MetricCrossing

open Set

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The point reached with speed w at elapsed time T maximizes the
composition for an endpoint of speed v at elapsed time u. -/
def Along (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x s T w u v : ℝ) : Prop :=
  L x s (x+T*w) (s+T) + L (x+T*w) (s+T) (x+u*v) (s+u) = L x s (x+u*v) (s+u)

theorem MetricComposition.triangle (h : MetricComposition L) {s r t : ℝ}
    (hsr : s < r) (hrt : r < t) (x z y : ℝ) :
    L x s z r + L z r y t ≤ L x s y t :=
  (h x y s r t hsr hrt).2 (mem_range_self z)

theorem MetricComposition.along (h : MetricComposition L) {T u : ℝ}
    (hT : 0 < T) (hu : T < u) (x s v : ℝ) :
    ∃ w, Along L x s T w u v := by
  obtain ⟨z,hz⟩ := (h x (x+u*v) s (s+T) (s+u) (by linarith) (by linarith)).1
  refine ⟨(z-x)/T,?_⟩
  rw [Along,mul_div_cancel₀ _ hT.ne',show x+(z-x) = z by ring]
  exact hz

theorem Along.split {x s T w u v R : ℝ} (he : Along L x s T w u v)
    (h : MetricComposition L) (hT : 0 < T) (hr : T < R) (hu : R < u) :
    ∃ z, Along L x s T w R z ∧ Along L x s R z u v := by
  have hr' := hT.trans hr
  obtain ⟨y,hy⟩ := (h (x+T*w) (x+u*v) (s+T) (s+R) (s+u) (by linarith) (by linarith)).1
  dsimp only at hy
  have h₁ := h.triangle (show s < s+T by linarith) (show s+T < s+R by linarith) x (x+T*w) y
  have h₂ := h.triangle (show s < s+R by linarith) (show s+R < s+u by linarith) x y (x+u*v)
  refine ⟨(y-x)/R,?_⟩
  simp only [Along,mul_div_cancel₀ _ hr'.ne',show x+(y-x) = y by ring] at he ⊢
  constructor <;> linarith only [he,hy,h₁,h₂]

end
end StationaryHorizon
