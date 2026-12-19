import StationaryHorizon.CountableForks
import StationaryHorizon.MaxesLimit

open MeasureTheory Set

namespace StationaryHorizon

variable {g : LandscapeField}

/-- The existence of two distinct maximizers is Borel as a projection
of a closed subset of a locally compact, second countable open domain. -/
theorem BusemannEvent.measurable_fork (h : BusemannEvent g) (d t : ℝ) (σ : BusemannSide) :
    MeasurableSet {p : SpaceTimePoint | p.2 < t ∧ HasFork g p d σ t} := by
  let U := {v : SpaceTimePoint × ℝ × ℝ | v.1.2 < t ∧ v.2.1 < v.2.2}
  have ho : IsOpen U := (isOpen_lt continuous_fst.snd continuous_const).inter
    (isOpen_lt continuous_snd.fst continuous_snd.snd)
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  let P : U → SpaceTimePoint := fun v => v.val.1
  let X : U → ℝ := fun v => v.val.2.1
  let Y : U → ℝ := fun v => v.val.2.2
  have hp : Continuous P := continuous_subtype_val.fst
  have ht (v : U) : (P v).2 < t := v.property.1
  have hc (Z : U → ℝ) (hz : Continuous Z) :
      IsClosed {v : U | Calibrated g d σ (P v) (Z v,t)} := by
    have hw : Continuous (fun v => busemann (landscapeValue g) d σ (P v) (Z v,t)) := by
      simpa only [Function.comp_def] using (h.continuous d σ).comp
        (hp.prodMk (hz.prodMk (continuous_const (y := t))))
    have hl : Continuous (fun v => landscapeValue g (P v).1 (P v).2 (Z v) t) :=
      continuous_iff_continuousAt.mpr fun v =>
        (landscape_start_continuousAt g (ht v) (Z v)).comp (f := fun v => (P v,Z v))
          (hp.prodMk hz).continuousAt
    exact isClosed_eq hl hw
  let A := {v : U | Calibrated g d σ (P v) (X v,t)} ∩
      {v : U | Calibrated g d σ (P v) (Y v,t)}
  have ha : IsClosed A := (hc X continuous_subtype_val.snd.fst).inter
    (hc Y continuous_subtype_val.snd.snd)
  have he : {p : SpaceTimePoint | p.2 < t ∧ HasFork g p d σ t} = P '' A := by
    ext p
    constructor
    · rintro ⟨hu,hf⟩
      exact ⟨⟨(p,signedRay g d σ .left p t,signedRay g d σ .right p t),hu,hf⟩,
        ⟨h.ray_weight d σ .left hu,h.ray_weight d σ .right hu⟩,rfl⟩
    · rintro ⟨v,⟨hx,hy⟩,rfl⟩
      have hl : signedRay g d σ .left (P v) t ≤ X v :=
        (h.extreme d σ .left (ht v)).2 _ ((h.maxes_iff (ht v)).mpr hx)
      have hr : Y v ≤ signedRay g d σ .right (P v) t :=
        (h.extreme d σ .right (ht v)).2 _ ((h.maxes_iff (ht v)).mpr hy)
      exact ⟨ht v,(hl.trans_lt v.property.2).trans_le hr⟩
  obtain ⟨K,hK,hke⟩ := (isSigmaCompact_univ.of_isClosed_subset ha (subset_univ A)).image hp
  rw [he,← hke]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

theorem OrderedEvent.planar_null (h : OrderedEvent g) :
    volume {p : SpaceTimePoint | ∃ d σ, Nonunique g p d σ} = 0 := by
  let A := {p : SpaceTimePoint | ∃ d σ, Nonunique g p d σ}
  have he : A = ⋃ q : ℚ, ⋃ r : ℚ, {p : SpaceTimePoint | p.2 < r ∧ HasFork g p q .right r} := by
    ext p
    simp only [A,mem_iUnion,mem_ofPred_eq]
    rw [(h.rational_forks p).1]
    exact ⟨fun ⟨q,hq⟩ => ⟨q,hq.rational_time h.toBusemannEvent⟩,
      fun ⟨q,r,hr,hf⟩ => ⟨q,r,hr,hf⟩⟩
  have hm : MeasurableSet A := by
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => h.measurable_fork q r .right
  change (volume : Measure (ℝ × ℝ)) A = 0
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  have hz (s : ℝ) : volume ((fun x : ℝ => (x,s)) ⁻¹' A) = 0 :=
    (h.countable_all_forks s).measure_zero _
  simp only [hz,lintegral_zero]

end StationaryHorizon
