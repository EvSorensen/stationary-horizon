import StationaryHorizon.ExtremeRay

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d t u x y a b : ℝ} {p : SpaceTimePoint} {σ S : BusemannSide}

/-- Crossing maximizers can exchange endpoints. -/
theorem Calibrated.exchange (ha : Calibrated g d σ (x,t) (a,u))
    (hb : Calibrated g d σ (y,t) (b,u)) (h : BusemannEvent g) (htu : t < u)
    (hxy : Farther S x y) (hba : Farther S b a) :
    Calibrated g d σ (x,t) (b,u) := by
  have he : landscapeValue g x t a u + landscapeValue g y t b u ≤
      landscapeValue g x t b u + landscapeValue g y t a u := by
    cases S with
    | left => exact h.regular.ordered t u htu x y b a hxy hba
    | right =>
      rw [add_comm,add_comm (landscapeValue g x t b u)]
      exact h.regular.ordered t u htu y x a b hxy hba
  have h₁ := h.weight_le d σ (p := (x,t)) (q := (b,u)) htu
  have h₂ := h.weight_le d σ (p := (y,t)) (q := (a,u)) htu
  unfold Calibrated at *
  dsimp only at ha hb h₁ h₂ ⊢
  linarith only [ha,hb,he,h₁,h₂,h.add d σ (x,t) (y,t) (a,u),h.add d σ (x,t) (y,t) (b,u)]

def seamSet (g : LandscapeField) (p q : SpaceTimePoint) (t : ℝ) :=
  {z | landscapeValue g p.1 p.2 z t + landscapeValue g z t q.1 q.2 =
    landscapeValue g p.1 p.2 q.1 q.2}

/-- Lemma 5.15, simultaneously for the leftmost and rightmost choices.
Only metric composition, the quadrangle inequality and the cocycle are needed. -/
theorem BusemannEvent.consistent (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hpt : p.2 < t) (htu : t < u) :
    let f := signedRay g d σ S p
    Extreme S (seamSet g p (f u,u) t) (f t) ∧
      Extreme S (signedMaxes g d σ (f t,t) u) (f u) := by
  intro f
  have ht : Extreme S (signedMaxes g d σ p t) (f t) := h.extreme d σ S hpt
  have hu : Extreme S (signedMaxes g d σ p u) (f u) := h.extreme d σ S (hpt.trans htu)
  have h₁ := (h.maxes_iff hpt).mp ht.1
  have h₂ := (h.maxes_iff (hpt.trans htu)).mp hu.1
  have hs (w : ℝ) (hw : w ∈ seamSet g p (f u,u) t) :=
    h₂.split (q := (w,t)) h hpt htu hw
  have hfirst (w : ℝ) (hw : w ∈ seamSet g p (f u,u) t) : Farther S (f t) w :=
    ht.2 w ((h.maxes_iff hpt).mpr (hs w hw).1)
  have hlast (z : ℝ) (hz : z ∈ signedMaxes g d σ (f t,t) u) : Farther S (f u) z :=
    hu.2 z ((h.maxes_iff (hpt.trans htu)).mpr
      (h₁.join ((h.maxes_iff (p := (f t,t)) htu).mp hz) h hpt htu))
  obtain ⟨w,hw⟩ := (h.regular.metric p.1 (f u) p.2 t u hpt htu).1
  obtain ⟨z,hz⟩ := h.maxes_nonempty d σ (p := (f t,t)) htu
  have he := ((h.maxes_iff (p := (f t,t)) htu).mp hz).exchange
    (hs w hw).2 h htu (hfirst w hw) (hlast z hz)
  refine ⟨⟨?_,hfirst⟩,⟨(h.maxes_iff (p := (f t,t)) htu).mpr he,hlast⟩⟩
  exact ((congrArg₂ (· + ·) h₁ he).trans (h.add d σ p (f t,t) (f u,u))).trans h₂.symm

theorem BusemannEvent.ray_restart (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hpt : p.2 ≤ t) (htu : t < u) :
    signedRay g d σ S p u = signedRay g d σ S (signedRay g d σ S p t,t) u := by
  rcases hpt.eq_or_lt with rfl|hp
  · rw [signedRay_start,Prod.eta]
  exact (h.consistent d σ S hp htu).2.unique (h.extreme d σ S htu)

end
end StationaryHorizon
