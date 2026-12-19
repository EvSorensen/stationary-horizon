import StationaryHorizon.ConeLimit
import StationaryHorizon.Flip
import StationaryHorizon.Semigroup

open Filter Set

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {s t a b p q z : ℝ}
    {f g : ℝ → EReal}

theorem Quadrangle.point_increment (h : Quadrangle L) (hst : s < t) (hab : a ≤ b)
    (hf : HasExits L f s t) (hg : HasExits L g s t)
    (hp : IsExitPoint f (fun u => L u s b t) p)
    (hq : IsExitPoint g (fun u => L u s a t) q)
    (hpz : p ≤ z) (hzq : z ≤ q)
    (he : evolve L f s t b - evolve L f s t a = evolve L g s t b - evolve L g s t a) :
    L z s b t - L z s a t = evolve L f s t b - evolve L f s t a := by
  obtain ⟨x,hx⟩ := hf a
  obtain ⟨y,hy⟩ := hg b
  obtain ⟨u,hu,h₁,_⟩ := value_at_exit hp
  obtain ⟨v,hv,h₂,_⟩ := value_at_exit hq
  obtain ⟨_,_,_,h₃⟩ := value_at_exit hx
  obtain ⟨_,_,_,h₄⟩ := value_at_exit hy
  unfold evolve at he ⊢
  linarith only [h₁,h₂,h₃ p u hu.ge,h₄ q v hv.ge,he,
    h s t hst p z a b hpz hab,h s t hst z q a b hzq hab]

/-- In reversed coordinates two stationary boundary profiles trap
every point source between their exits. -/
theorem eventual_matching {G : LandscapeField} (hr : RegularLandscape (flipField G))
    {d ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hf : IsUC f) (hf' : Basin f (-d-ε)) (hg : IsUC g) (hg' : Basin g (-d+ε)) :
    let K := landscapeValue (flipField G)
    ∀ᶠ T : ℝ in atTop, evolve K f (-T) 0 a - evolve K f (-T) 0 (-a) =
      evolve K g (-T) 0 a - evolve K g (-T) 0 (-a) →
      MatchingSlab (landscapeValue G) a d (ε/2) T := by
  intro K
  obtain ⟨C,hC⟩ := hr.bound
  filter_upwards [eventually_gt_atTop 0,
    tendsto_neg_atTop_atBot.eventually (hC.backward_exit hf hf' ha (half_pos he) 0),
    tendsto_neg_atTop_atBot.eventually (hC.backward_exit hg hg' ha (half_pos he) 0)]
    with T hT hl hu
  intro heq
  have ht := neg_lt_zero.mpr hT
  have hf₁ : HasExits K f (-T) 0 := fun y => (hC.evolve_continuous hf
    (landscape_slice_continuous _ _)).2 _ y ht
  have hg₁ : HasExits K g (-T) 0 := fun y => (hC.evolve_continuous hg
    (landscape_slice_continuous _ _)).2 _ y ht
  obtain ⟨p,hp⟩ := hf₁ a
  obtain ⟨q,hq⟩ := hg₁ (-a)
  have hp' := (hl (show p ∈ ExitWindow K f a (-T) 0 from
    ⟨a,(abs_of_pos ha).le,hp⟩)).2
  have hq' := (hu (show q ∈ ExitWindow K g a (-T) 0 from
    ⟨-a,by rw [abs_neg,abs_of_pos ha],hq⟩)).1
  have H (z : ℝ) (hz : d-ε/2 ≤ z) (hz' : z ≤ d+ε/2) :
      landscapeValue G a 0 (z*T) T - landscapeValue G (-a) 0 (z*T) T =
        -(evolve K f (-T) 0 a - evolve K f (-T) 0 (-a)) := by
    have h₁ : p ≤ -(z*T) := by linarith only [hp',mul_le_mul_of_nonneg_right hz' hT.le]
    have h₂ : -(z*T) ≤ q := by linarith only [hq',mul_le_mul_of_nonneg_right hz hT.le]
    have h := hr.ordered.point_increment ht (neg_le_self ha.le) hf₁ hg₁ hp hq h₁ h₂ heq
    simp only [flip_value G ht,neg_neg,neg_zero] at h
    linarith only [h]
  have hd : d-ε/2 ≤ d+ε/2 := by linarith
  exact (H _ le_rfl hd).trans (H _ hd le_rfl).symm

end
end StationaryHorizon
