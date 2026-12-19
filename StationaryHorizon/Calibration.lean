import StationaryHorizon.SignedEvolution
import StationaryHorizon.Maximizers
import StationaryHorizon.Along

open Set PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

/-- A segment has full Busemann weight. -/
def Calibrated (g : LandscapeField) (d : ℝ) (σ : BusemannSide) (p q : SpaceTimePoint) :=
  landscapeValue g p.1 p.2 q.1 q.2 = busemann (landscapeValue g) d σ p q

def signedMaxes (g : LandscapeField) (d : ℝ) (σ : BusemannSide) (p : SpaceTimePoint) (t : ℝ) :=
  maximizers (fun z => landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) (0,t))

variable {g : LandscapeField} {d : ℝ} {σ : BusemannSide} {p q r : SpaceTimePoint} {t z : ℝ}

theorem BusemannEvent.weight_le (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (hp : p.2 < q.2) :
    landscapeValue g p.1 p.2 q.1 q.2 ≤ busemann (landscapeValue g) d σ p q := by
  have hu := h.dominates d σ hp q q.1
  rw [Prod.eta] at hu
  linarith only [hu,h.add d σ q q q]

theorem BusemannEvent.maxes_iff (h : BusemannEvent g) (hp : p.2 < t) :
    z ∈ signedMaxes g d σ p t ↔ Calibrated g d σ p (z,t) := by
  have ha := h.add d σ p (z,t) (0,t)
  unfold Calibrated
  dsimp only
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := (h.backward d σ hp (0,t)).1
    have hb := h.dominates d σ hp (0,t) z
    have hm := hz w
    dsimp only at hw hm
    linarith only [ha,hw,hb,hm]
  · intro he y
    dsimp only
    linarith only [ha,he,h.dominates d σ hp (0,t) y]

theorem BusemannEvent.maxes_nonempty (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (hp : p.2 < t) : (signedMaxes g d σ p t).Nonempty := by
  obtain ⟨z,hz⟩ := (h.backward d σ hp (0,t)).1
  exact ⟨z,fun y => (h.dominates d σ hp (0,t) y).trans_eq hz.symm⟩

theorem Calibrated.join (hp : Calibrated g d σ p q) (hq : Calibrated g d σ q r)
    (h : BusemannEvent g) (hpq : p.2 < q.2) (hqr : q.2 < r.2) :
    Calibrated g d σ p r := by
  unfold Calibrated at *
  apply le_antisymm (h.weight_le d σ (hpq.trans hqr))
  rw [← h.add d σ p q r,← hp,← hq]
  exact h.regular.metric.triangle hpq hqr _ _ _

theorem Calibrated.split (hp : Calibrated g d σ p r) (h : BusemannEvent g)
    (hpq : p.2 < q.2) (hqr : q.2 < r.2)
    (he : landscapeValue g p.1 p.2 q.1 q.2 + landscapeValue g q.1 q.2 r.1 r.2 =
      landscapeValue g p.1 p.2 r.1 r.2) :
    Calibrated g d σ p q ∧ Calibrated g d σ q r := by
  unfold Calibrated at *
  constructor <;> linarith only [h.weight_le d σ hpq,h.weight_le d σ hqr,h.add d σ p q r,hp,he]

end
end StationaryHorizon
