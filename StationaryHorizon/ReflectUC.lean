import StationaryHorizon.Hypograph

open Filter Set

namespace StationaryHorizon

noncomputable section

variable {f : ℝ → EReal} {d : ℝ}

theorem IsUC.reflect (h : IsUC f) : IsUC (fun x => f (-x)) := by
  obtain ⟨A,B,ha,hb,hu⟩ := h.upper
  obtain ⟨x,hx⟩ := h.nontrivial
  refine ⟨h.usc.comp continuous_neg,⟨A,B,ha,hb,fun y => ?_⟩,⟨-x,?_⟩⟩
  · simpa only [abs_neg] using hu (-y)
  · simpa only [neg_neg] using hx

theorem Basin.reflect (h : Basin f d) : Basin (fun x => f (-x)) (-d) := by
  refine ⟨fun hd => ?_,fun hd => ?_,fun hd => ?_⟩
  · obtain ⟨hl,hr⟩ := h.1 (neg_eq_zero.mp hd)
    constructor
    · intro ε he
      filter_upwards [tendsto_neg_atTop_atBot.eventually (hr ε he)] with x hx
      simpa only [neg_mul_neg] using hx
    · intro ε he
      filter_upwards [tendsto_neg_atBot_atTop.eventually (hl ε he)] with x hx
      simpa only [mul_neg,neg_mul] using hx
  · obtain ⟨hl,c,hc,hr⟩ := h.2.2 (by linarith)
    refine ⟨?_,⟨-c,by linarith,?_⟩⟩
    · intro ε he
      filter_upwards [tendsto_neg_atTop_atBot.eventually (hl ε he)] with x hx
      rw [show (2*(-d)-ε)*x = (2*d+ε)*(-x) by ring,
        show (2*(-d)+ε)*x = (2*d-ε)*(-x) by ring]
      exact hx
    · filter_upwards [tendsto_neg_atBot_atTop.eventually hr] with x hx
      simpa only [mul_neg,neg_mul] using hx
  · obtain ⟨hl,c,hc,hr⟩ := h.2.1 (by linarith)
    refine ⟨?_,⟨-c,by linarith,?_⟩⟩
    · intro ε he
      filter_upwards [tendsto_neg_atBot_atTop.eventually (hl ε he)] with x hx
      rw [show (2*(-d)+ε)*x = (2*d-ε)*(-x) by ring,
        show (2*(-d)-ε)*x = (2*d+ε)*(-x) by ring]
      exact hx
    · filter_upwards [tendsto_neg_atTop_atBot.eventually hr] with x hx
      simpa only [mul_neg,neg_mul] using hx

theorem kpzValue_reflect (f : ℝ → EReal) (K : ℝ → ℝ) :
    kpzValue (fun x => f (-x)) (fun x => K (-x)) = kpzValue f K := by
  unfold kpzValue
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    exact ⟨(-x,y),hx,rfl⟩
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    refine ⟨(-x,y),?_,?_⟩
    · change (y : EReal) ≤ f (- -x)
      rwa [neg_neg]
    · change y + K (- -x) = y + K x
      rw [neg_neg]

end
end StationaryHorizon
