import StationaryHorizon.CompactCoalescence
import StationaryHorizon.RegularGeodesic

open Set Filter

namespace StationaryHorizon

def TailAt (f k : ℝ → ℝ) (s : ℝ) :=
  {t | s ≤ t ∧ EqOn f k (Ici t)}

variable {g : LandscapeField} {p q : SpaceTimePoint} {d s t : ℝ} {f k : ℝ → ℝ}

theorem tailAt_closed (hf : ContinuousOn f (Ici s)) (hk : ContinuousOn k (Ici s)) :
    IsClosed (TailAt f k s) := by
  have hc (w : ℝ → ℝ) (hw : ContinuousOn w (Ici s)) (u : ℝ) :
      Continuous (fun t => w (max s (max t u))) :=
    hw.comp_continuous (by fun_prop) (fun t => le_max_left s (max t u))
  have he : TailAt f k s =
      Ici s ∩ ⋂ u : ℝ, {t | f (max s (max t u)) = k (max s (max t u))} := by
    ext t
    simp only [TailAt,mem_ofPred_eq,mem_inter_iff,mem_Ici,mem_iInter]
    constructor
    · rintro ⟨ht,ha⟩
      exact ⟨ht,fun u => ha ((le_max_left t u).trans (le_max_right s (max t u)))⟩
    · rintro ⟨ht,ha⟩
      refine ⟨ht,?_⟩
      intro u hu
      simpa only [max_eq_right (show t ≤ u from hu),max_eq_right (ht.trans hu)] using ha u
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter fun u => isClosed_eq (hc f hf u) (hc k hk u))

theorem OrderedEvent.coalescence_time (h : OrderedEvent g)
    (hd : ¬ Exceptional (landscapeValue g) d) (hf : DirectedRay g p d f)
    (hk : DirectedRay g q d k) :
    IsLeast (TailAt f k (max p.2 q.2)) (sInf (TailAt f k (max p.2 q.2))) := by
  obtain ⟨T,hp,hq,he⟩ := h.coalescence (hf.calibrated h.toBusemannEvent hd .right)
    (hk.calibrated h.toBusemannEvent hd .right)
  have hc := tailAt_closed
    (hf.1.2.1.mono (Ici_subset_Ici.mpr (le_max_left p.2 q.2)))
    (hk.1.2.1.mono (Ici_subset_Ici.mpr (le_max_right p.2 q.2)))
  have hn : (TailAt f k (max p.2 q.2)).Nonempty := ⟨T,(max_lt hp hq).le,he⟩
  have hb : BddBelow (TailAt f k (max p.2 q.2)) := ⟨_,fun _ ht => ht.1⟩
  exact ⟨hc.csInf_mem hn hb,fun _ ht => csInf_le hb ht⟩

theorem CalibratedRay.inclusive_weight {σ : BusemannSide} (hf : CalibratedRay g d σ p f)
    (h : BusemannEvent g) (ht : p.2 ≤ t) : Calibrated g d σ p (f t,t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [hf.1,Prod.eta]
    unfold Calibrated
    rw [landscapeValue,dite_eq_right (lt_irrefl p.2)]
    linarith only [h.add d σ p p p]
  exact hf.from_start ht

theorem OrderedEvent.original_difference (h : OrderedEvent g)
    (hd : ¬ Exceptional (landscapeValue g) d) (hf : DirectedRay g p d f)
    (hk : DirectedRay g q d k) (σ : BusemannSide) :
    let T := sInf (TailAt f k (max p.2 q.2))
    busemann (landscapeValue g) d σ p q =
      landscapeValue g p.1 p.2 (f T) T - landscapeValue g q.1 q.2 (f T) T := by
  intro T
  have ht : T ∈ TailAt f k (max p.2 q.2) := (h.coalescence_time hd hf hk).1
  obtain ⟨hp,hq⟩ := max_le_iff.mp ht.1
  have he : f T = k T := ht.2 (le_refl T)
  have ha := (hf.calibrated h.toBusemannEvent hd σ).inclusive_weight h.toBusemannEvent hp
  have hb := (hk.calibrated h.toBusemannEvent hd σ).inclusive_weight h.toBusemannEvent hq
  rw [← he] at hb
  exact ha.meeting_value hb h.toBusemannEvent

end StationaryHorizon
