import StationaryHorizon.RationalSteps
import StationaryHorizon.GapExits

open Set Filter PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d e a δ : ℝ} {σ τ : BusemannSide} {p q : SpaceTimePoint}

theorem BusemannEvent.realize (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ r : ℚ, (r : ℝ) ∈ σ.interval d δ ∧ ∀ p q : SpaceTimePoint, inBox a p → inBox a q →
      rayGap (landscapeValue g) r p q = busemann (landscapeValue g) d σ p q := by
  obtain ⟨ε,he,hw⟩ := h.steps a d σ ha
  obtain ⟨k,hk,hk'⟩ := ((σ.eventually_mem d hδ).and (σ.eventually_mem d he)).exists
  exact ⟨_,hk,hw _ hk'⟩

theorem BusemannEvent.add (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (p q r : SpaceTimePoint) :
    busemann (landscapeValue g) d σ p q + busemann (landscapeValue g) d σ q r =
      busemann (landscapeValue g) d σ p r := by
  let a := ‖p‖+‖q‖+‖r‖+1
  obtain ⟨v,_,hv⟩ := h.realize d σ (show 0 < a by unfold a; positivity) one_pos
  have hp : inBox a p := inBox_iff.mpr (by unfold a; linarith [norm_nonneg q,norm_nonneg r])
  have hq : inBox a q := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p,norm_nonneg r])
  have hr : inBox a r := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p,norm_nonneg q])
  rw [← hv p q hp hq,← hv q r hq hr,← hv p r hp hr]
  exact (h.stable v).add p q r

theorem BusemannEvent.continuous (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide) :
    Continuous (fun z : SpaceTimePoint × SpaceTimePoint => busemann (landscapeValue g) d σ z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨v,_,hv⟩ := h.realize d σ (show 0 < ‖z‖+1 by positivity) one_pos
  apply ((h.stable v).continuous.continuousAt (x := z)).congr
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with w hw
  have hb : inBox (‖z‖+1) w.1 ∧ inBox (‖z‖+1) w.2 := by
    rw [inBox_iff,inBox_iff,← max_le_iff,← Prod.norm_def]
    exact hw.le
  exact hv _ _ hb.1 hb.2

theorem BusemannEvent.compare (h : BusemannEvent g)
    (he : d < e ∨ (d = e ∧ σ = .left ∧ τ = .right)) {x y : ℝ} (hxy : x ≤ y) (s : ℝ) :
    busemann (landscapeValue g) d σ (y,s) (x,s) ≤ busemann (landscapeValue g) e τ (y,s) (x,s) := by
  let a := |x|+|y|+|s|+1
  have ha : 0 < a := by unfold a; positivity
  have hx : inBox a (x,s) := by
    unfold inBox a
    dsimp
    constructor <;> linarith [abs_nonneg x,abs_nonneg y,abs_nonneg s]
  have hy : inBox a (y,s) := by
    unfold inBox a
    dsimp
    constructor <;> linarith [abs_nonneg x,abs_nonneg y,abs_nonneg s]
  obtain ⟨δ,hδ,hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ σ.interval d δ, ∀ v ∈ τ.interval e δ, u ≤ v := by
    rcases he with hlt | ⟨rfl,rfl,rfl⟩
    · refine ⟨(e-d)/2,by linarith,?_⟩
      intro u hu v hv
      linarith only [(σ.bounds hu).2,(τ.bounds hv).1]
    · exact ⟨1,one_pos,fun _ hu _ hv => hu.2.le.trans hv.1.le⟩
  obtain ⟨u,hu,hu'⟩ := h.realize d σ ha hδ
  obtain ⟨v,hv,hv'⟩ := h.realize e τ ha hδ
  rw [← hu' _ _ hy hx,← hv' _ _ hy hx]
  exact (h.stable u).ordered (h.stable v) h.regular.ordered (hsep _ hu _ hv) hxy s

end
end StationaryHorizon
