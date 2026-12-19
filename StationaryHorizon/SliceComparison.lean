import StationaryHorizon.BracketDirection
import StationaryHorizon.RayOrder

open Set Filter

namespace StationaryHorizon

noncomputable section

def futureLine (g : LandscapeField) (t d z : ℝ) :=
  busemann (landscapeValue g) d .right (z,t) (0,t)

def pastLine (g : LandscapeField) (t d z : ℝ) :=
  futureLine (flipField g) (-t) (-d) (-z)

def BoundsIncrements (R : ℝ) (lo f hi : ℝ → ℝ) :=
  ∀ x y : ℝ, -R ≤ x → x ≤ y → y ≤ R →
    lo y - lo x ≤ f y - f x ∧ f y - f x ≤ hi y - hi x

variable {g : LandscapeField} {s t u R : ℝ}

/-- Eventually two deterministic directions bracket the increments of
every kernel with a target in a given box. -/
theorem EscapeEvent.future_bounds (h : EscapeEvent g) (htu : t < u) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ R →
      BoundsIncrements R (futureLine g t (-n)) (fun x => landscapeValue g x t z u)
        (futureLine g t n) := by
  have hr := (h.limits (-R,t) u htu .right .left).1.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (h.limits (R,t) u htu .right .left).2.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hl.eventually (eventually_le_atBot (-R)),hr.eventually (eventually_ge_atTop R)]
    with n hn hn'
  intro z hz x y hx hxy hy
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  let lo := signedRay g (-(n:ℝ)) .right .left (y,t) u
  let hi := signedRay g (n:ℝ) .right .left (x,t) u
  have hlo : lo ≤ z := ((h.start_order (-(n:ℝ)) .right .left htu hy).trans hn).trans hz₁
  have hhi : z ≤ hi := hz₂.trans (hn'.trans (h.start_order (n:ℝ) .right .left htu hx))
  have aux (d w v : ℝ) :
      landscapeValue g w t v u + busemann (landscapeValue g) d .right (v,u) (0,t) ≤
        futureLine g t d w := h.dominates d .right (p := (w,t)) htu _ v
  have eq (d w : ℝ) (v : ℝ) (hv : v = signedRay g d .right .left (w,t) u) :
      landscapeValue g w t v u + busemann (landscapeValue g) d .right (v,u) (0,t) =
        futureLine g t d w := by
    rw [hv,h.ray_weight d .right .left (p := (w,t)) htu]
    exact h.add d .right _ _ _
  constructor
  · linarith only [eq (-(n:ℝ)) y lo rfl,aux (-(n:ℝ)) x lo,
      h.regular.ordered t u htu x y lo z hxy hlo]
  · linarith only [eq (n:ℝ) x hi rfl,aux (n:ℝ) y hi,
      h.regular.ordered t u htu x y z hi hxy hhi]

theorem EscapeEvent.past_bounds (h : EscapeEvent (flipField g)) (hst : s < t) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ R →
      BoundsIncrements R (pastLine g t (-n)) (fun x => landscapeValue g z s x t)
        (pastLine g t n) := by
  filter_upwards [h.future_bounds (neg_lt_neg hst) R] with n hn
  intro z hz x y hx hxy hy
  have hw := hn (-z) (by rwa [abs_neg]) (-y) (-x) (neg_le_neg hy)
    (neg_le_neg hxy) (neg_le.mp hx)
  simp only [pastLine,flip_value g (neg_lt_neg hst),neg_neg] at hw ⊢
  constructor <;> linarith only [hw.1,hw.2]

end
end StationaryHorizon
