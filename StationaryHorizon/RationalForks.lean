import StationaryHorizon.RayStick
import StationaryHorizon.SignedGeodesics

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {d t : ℝ} {σ : BusemannSide}

def HasFork (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) (σ : BusemannSide) (t : ℝ) :=
  signedRay g d σ .left p t < signedRay g d σ .right p t

def Nonunique (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) (σ : BusemannSide) : Prop :=
  ∃ t > p.2, HasFork g p d σ t

def ImmediateSplit (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) (σ : BusemannSide) : Prop :=
  ∃ T > p.2, ∀ t ∈ Ioo p.2 T, HasFork g p d σ t

theorem ImmediateSplit.nonunique (hf : ImmediateSplit g p d σ) : Nonunique g p d σ := by
  obtain ⟨T,hT,ht⟩ := hf
  obtain ⟨t,h₁,h₂⟩ := exists_between hT
  exact ⟨t,h₁,ht t ⟨h₁,h₂⟩⟩

theorem BusemannEvent.rational_match (h : BusemannEvent g)
    (p : SpaceTimePoint) (d : ℝ) (σ : BusemannSide) (T : ℝ) :
    ∃ q : ℚ, ∀ t ∈ Icc p.2 T, ∀ S, signedRay g q .right S p t = signedRay g d σ S p t := by
  obtain ⟨ε,he,hw⟩ := h.ray_stick d (show 0 ≤ ‖p‖+|T| by positivity)
  obtain ⟨q,hq⟩ := (σ.eventually_mem d he).exists
  have hp : inBox (‖p‖+|T|) p := inBox_iff.mpr (le_add_of_nonneg_right (abs_nonneg T))
  refine ⟨σ.seq d q,fun t ht S => hw σ (σ.seq d q) hq .right S p t hp ?_⟩
  exact abs_le.mpr ⟨(abs_le.mp hp.2).1.trans ht.1,
    ht.2.trans ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg p)))⟩

/-- The rational unions in Theorem 6.1. -/
theorem BusemannEvent.rational_forks (h : BusemannEvent g) (p : SpaceTimePoint) :
    ((∃ d σ, Nonunique g p d σ) ↔ ∃ q : ℚ, Nonunique g p q .right) ∧
    ((∃ d σ, ImmediateSplit g p d σ) ↔ ∃ q : ℚ, ImmediateSplit g p q .right) := by
  constructor
  · refine ⟨?_,fun ⟨q,hq⟩ => ⟨q,.right,hq⟩⟩
    rintro ⟨d,σ,t,ht,hf⟩
    obtain ⟨q,hq⟩ := h.rational_match p d σ t
    refine ⟨q,t,ht,?_⟩
    simpa only [HasFork,hq t ⟨ht.le,le_rfl⟩] using
      (show signedRay g d σ .left p t < signedRay g d σ .right p t from hf)
  · refine ⟨?_,fun ⟨q,hq⟩ => ⟨q,.right,hq⟩⟩
    rintro ⟨d,σ,T,hT,hf⟩
    obtain ⟨q,hq⟩ := h.rational_match p d σ T
    refine ⟨q,T,hT,fun t ht => ?_⟩
    unfold HasFork
    rw [hq t (Ioo_subset_Icc_self ht),hq t (Ioo_subset_Icc_self ht)]
    exact hf t ht

theorem Nonunique.rational_time (hf : Nonunique g p d σ) (h : BusemannEvent g) :
    ∃ t : ℚ, p.2 < (t:ℝ) ∧ HasFork g p d σ t := by
  obtain ⟨t,ht,hf⟩ := hf
  have hc (S : BusemannSide) := ((h.signed_calibrated d σ S p).continuous h).continuousAt
    (Ici_mem_nhds ht)
  have he := (hc .left).eventually_lt (hc .right) (show
    signedRay g d σ .left p t < signedRay g d σ .right p t from hf)
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {u | p.2 < u ∧ HasFork g p d σ u} ∈ 𝓝 t from (eventually_gt_nhds ht).and he)
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (ha.trans hb)
  exact ⟨q,hs ⟨h₁,h₂⟩⟩

end StationaryHorizon
