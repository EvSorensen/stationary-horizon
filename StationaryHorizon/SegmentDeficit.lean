import StationaryHorizon.GeodesicPath
import StationaryHorizon.MaxesBound

open Filter Set PathLaws PathLaws.DL
open scoped Topology

namespace StationaryHorizon

noncomputable section

def travel (g : LandscapeField) (p q : SpaceTimePoint) :=
  landscapeValue g p.1 p.2 q.1 q.2

def deficit (g : LandscapeField) (p q : SpaceTimePoint) :=
  busemann (landscapeValue g) 0 .right p q - travel g p q

structure Segment (g : LandscapeField) (p q : SpaceTimePoint) (f : ℝ → ℝ) : Prop where
  lt : p.2 < q.2
  start : f p.2 = p.1
  finish : f q.2 = q.1
  path : GeodesicOn g f (Icc p.2 q.2)

variable {g : LandscapeField} {p q : SpaceTimePoint} {f : ℝ → ℝ} {t u : ℝ}

theorem travel_continuous (g : LandscapeField) :
    ContinuousOn (fun a : SpaceTimePoint × SpaceTimePoint => travel g a.1 a.2)
      {a | a.1.2 < a.2.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F := fun a : {a : SpaceTimePoint × SpaceTimePoint // a.1.2 < a.2.2} =>
    continuumMetricPoint a.val.1.1 a.val.2.1 a.val.1.2 a.val.2.2 a.property
  have hf : Continuous F := by
    unfold F continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact (g.continuous.comp hf).congr fun a => (landscapeValue_eq g a.property a.val.1.1 a.val.2.1).symm

theorem travel_continuousAt (g : LandscapeField) (hp : p.2 < q.2) :
    ContinuousAt (fun a : SpaceTimePoint × SpaceTimePoint => travel g a.1 a.2) (p,q) :=
  (travel_continuous g).continuousAt
    ((isOpen_lt continuous_fst.snd continuous_snd.snd).mem_nhds hp)

/-- Along a geodesic the deficit from the direction-zero cocycle is
additive and nonnegative, hence bounded by the endpoint deficit. -/
theorem Segment.deficit_le (hf : Segment g p q f) (h : BusemannEvent g)
    (ht : p.2 ≤ t) (htu : t < u) (hu : u ≤ q.2) :
    deficit g (f t,t) (f u,u) ≤ deficit g p q := by
  have aux {a b c : ℝ} (ha : p.2 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ q.2) :
      deficit g (f a,a) (f b,b) + deficit g (f b,b) (f c,c) = deficit g (f a,a) (f c,c) := by
    have he := hf.path.2 ⟨ha,((hab.trans hbc).le.trans hc)⟩
      ⟨ha.trans hab.le,hbc.le.trans hc⟩ ⟨ha.trans (hab.trans hbc).le,hc⟩ hab hbc
    simp only [deficit,travel,leg] at he ⊢
    linarith only [he,h.add 0 .right (f a,a) (f b,b) (f c,c)]
  have nn {a b : ℝ} (hab : a < b) : 0 ≤ deficit g (f a,a) (f b,b) :=
    sub_nonneg.mpr (h.weight_le 0 .right (p := (f a,a)) (q := (f b,b)) hab)
  have hl : deficit g (f t,t) (f u,u) ≤ deficit g (f p.2,p.2) (f u,u) := by
    rcases ht.eq_or_lt with rfl|hs
    · exact le_rfl
    rw [← aux le_rfl hs htu hu]
    exact le_add_of_nonneg_left (nn hs)
  have hr : deficit g (f p.2,p.2) (f u,u) ≤ deficit g (f p.2,p.2) (f q.2,q.2) := by
    rcases hu.eq_or_lt with rfl|hu'
    · exact le_rfl
    rw [← aux le_rfl (ht.trans_lt htu) hu' le_rfl]
    exact le_add_of_nonneg_right (nn hu')
  have he := hl.trans hr
  rwa [hf.start,hf.finish,Prod.eta,Prod.eta] at he

end
end StationaryHorizon
