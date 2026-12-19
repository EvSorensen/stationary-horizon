import StationaryHorizon.SeamOrder
import StationaryHorizon.MaxesLimit

open Set Filter

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {p q : SpaceTimePoint} {s t u a b : ℝ}

def seamPoint (g : LandscapeField) (p q : SpaceTimePoint) (t : ℝ) :=
  sInf (seamSet g p q t)

theorem BusemannEvent.left_seam (h : BusemannEvent g) (hp : p.2 < t) (hq : t < q.2) :
    IsLeast (seamSet g p q t) (seamPoint g p q t) := by
  let F := fun z => landscapeValue g p.1 p.2 z t + landscapeValue g z t q.1 q.2
  have hl : Continuous (fun z => landscapeValue g p.1 p.2 z t) :=
    (landscape_slice_continuous g p.2).comp_continuous
      (show Continuous (fun z : ℝ => ((t,z),p.1)) by fun_prop) (fun _ => hp)
  have hr : Continuous (fun z => landscapeValue g z t q.1 q.2) :=
    (landscape_slice_continuous g t).comp_continuous
      (show Continuous (fun z : ℝ => ((q.2,q.1),z)) by fun_prop) (fun _ => hq)
  have ht : Tendsto F (cocompact ℝ) atBot := by
    apply tendsto_atBot_mono' _ _ (h.score_tails 0 .right hp q)
    exact .of_forall fun z => add_le_add le_rfl (h.weight_le 0 .right (p := (z,t)) hq)
  have he : maximizers F = seamSet g p q t := by
    ext z
    have hw (x : ℝ) : F x ≤ landscapeValue g p.1 p.2 q.1 q.2 :=
      h.regular.metric.triangle hp hq p.1 x q.1
    obtain ⟨y,hy⟩ := (h.regular.metric p.1 q.1 p.2 t q.2 hp hq).1
    exact ⟨fun hz => le_antisymm (hw z) (hy.ge.trans (hz y)),fun hz x => (hw x).trans_eq hz.symm⟩
  obtain ⟨z,hz⟩ := (extremal_maximizers (hl.add hr) ht).1
  change IsLeast (maximizers F) z at hz
  rw [he] at hz
  rwa [seamPoint,hz.csInf_eq]

/-- The leftmost intermediate values form a compatible connecting path. -/
theorem BusemannEvent.seam_inside (h : BusemannEvent g)
    (hp : p.2 < t) (ht : t < u) (hq : u < q.2) :
    seamPoint g p q t ∈ seamSet g p (seamPoint g p q u,u) t := by
  let x := seamPoint g p q t
  let y := seamPoint g p q u
  have hx := h.left_seam hp (ht.trans hq)
  have hy := h.left_seam (hp.trans ht) hq
  obtain ⟨z,hz⟩ := (h.regular.metric x q.1 t u q.2 ht hq).1
  have hx' : landscapeValue g p.1 p.2 x t + landscapeValue g x t q.1 q.2 =
      landscapeValue g p.1 p.2 q.1 q.2 := hx.1
  have hz' : x ∈ seamSet g p (z,u) t ∧ z ∈ seamSet g p q u := by
    simp only [seamSet,mem_ofPred_eq]
    constructor <;> linarith only [hx',hz,h.regular.metric.triangle hp ht p.1 x z,
      h.regular.metric.triangle (hp.trans ht) hq p.1 z q.1]
  have hyz : y ≤ z := hy.2 hz'.2
  have hb := h.left_seam (p := p) (q := (y,u)) hp ht
  let w := seamPoint g p (y,u) t
  have hw : w ≤ x :=
    h.regular.seam_order (S := .left) hp ht (show y ≤ z from hyz)
      ⟨hb.1,fun _ hv => hb.2 hv⟩ hz'.1
  have hw' : w ∈ seamSet g p q t := by
    have h₁ := hb.1
    have h₂ : y ∈ seamSet g p q u := hy.1
    change w ∈ seamSet g p (y,u) t at h₁
    simp only [seamSet,mem_ofPred_eq] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h.regular.metric.triangle hp (ht.trans hq) p.1 w q.1,
      h.regular.metric.triangle ht hq w y q.1]
  have he : x = w := le_antisymm (hx.2 hw') hw
  change x ∈ seamSet g p (y,u) t
  rw [he]
  exact hb.1

end
end StationaryHorizon
