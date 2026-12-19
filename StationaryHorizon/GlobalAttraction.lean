import StationaryHorizon.RegularDirections
import StationaryHorizon.ReflectUC

open Filter Set PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d a : ℝ} {p : ℝ → EReal}

/-- Theorem 5.1(viii). For every admissible profile the threshold may
depend on the profile, starting time, direction, and spatial window. -/
theorem BusemannEvent.attraction (h : BusemannEvent g)
    (he : ¬ Exceptional (landscapeValue g) d) (hp : IsUC p) (hb : Basin p d)
    (s : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ Icc (-a) a,
      kpzValue p (fun z => landscapeValue g x s z t) -
        kpzValue p (fun z => landscapeValue g 0 s z t) =
          busemann (landscapeValue g) d .right (x,s) (0,s) := by
  filter_upwards [(h.line he s).attraction h.flipped hp.reflect hb.reflect ha,
    eventually_gt_atTop s] with t ht hs
  have hv (x : ℝ) :
      evolve (landscapeValue (flipField g)) (fun z => p (-z)) (-t) (-s) (-x) =
        kpzValue p (fun z => landscapeValue g x s z t) := by
    unfold evolve
    simp only [flip_value g (neg_lt_neg hs),neg_neg]
    exact kpzValue_reflect p (fun z => landscapeValue g x s z t)
  intro x hx
  have h₀ := hv 0
  rw [neg_zero] at h₀
  have hx' := ht (-x) ⟨neg_le_neg hx.2,by linarith [hx.1]⟩
  rw [hv x,h₀,neg_neg] at hx'
  exact hx'

end
end StationaryHorizon
