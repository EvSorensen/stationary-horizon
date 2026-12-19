import StationaryHorizon.ExtremeRay

open Filter Set PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {d t z : ℝ} {σ : BusemannSide} {p : SpaceTimePoint}

theorem landscape_start_continuousAt (g : LandscapeField) (hp : p.2 < t) (z : ℝ) :
    ContinuousAt (fun v : SpaceTimePoint × ℝ => landscapeValue g v.1.1 v.1.2 v.2 t) (p,z) := by
  let F := fun v : SpaceTimePoint × ℝ => ((-v.1.2,-v.1.1),-v.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hn : ∀ᶠ v : SpaceTimePoint × ℝ in 𝓝 (p,z), v.1.2 < t :=
    continuous_fst.snd.continuousAt.eventually (gt_mem_nhds hp)
  have ht := (landscape_slice_continuous (flipField g) (-t)).continuousAt
    (show {r : (ℝ × ℝ) × ℝ | -t < r.1.1} ∈ 𝓝 (F (p,z)) from
      (continuous_fst.fst.continuousAt.eventually (lt_mem_nhds (neg_lt_neg hp))))
  apply (ht.comp hc.continuousAt).congr
  filter_upwards [hn] with v hv
  simp only [Function.comp_apply,F,flip_value g (neg_lt_neg hv),neg_neg]

variable {ι : Type*} {l : Filter ι} {P : ι → SpaceTimePoint} {Z : ι → ℝ}

theorem BusemannEvent.maxes_limit (h : BusemannEvent g) (hp : p.2 < t)
    (hP : Tendsto P l (𝓝 p)) (hz : MapClusterPt z l Z)
    (hm : ∀ᶠ i in l, Z i ∈ signedMaxes g d σ (P i) t) :
    z ∈ signedMaxes g d σ p t := by
  have hw : Continuous (fun v : SpaceTimePoint × ℝ =>
      busemann (landscapeValue g) d σ v.1 (v.2,t)) := by
    simpa only [Function.comp_def] using (h.continuous d σ).comp
      (show Continuous (fun v : SpaceTimePoint × ℝ => (v.1,(v.2,t))) by fun_prop)
  let l' := comap Z (𝓝 z) ⊓ l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hz
  have h₁ : Tendsto P l' (𝓝 p) := hP.mono_left inf_le_right
  have h₂ : Tendsto Z l' (𝓝 z) := tendsto_iff_comap.mpr inf_le_left
  have hv := h₁.prodMk_nhds h₂
  apply (h.maxes_iff hp).mpr
  apply tendsto_nhds_unique_of_eventuallyEq ((landscape_start_continuousAt g hp z).tendsto.comp hv)
    (hw.continuousAt.tendsto.comp hv)
  filter_upwards [hm.filter_mono (show l' ≤ l from inf_le_right),
    (continuous_snd.tendsto p |>.comp h₁).eventually (gt_mem_nhds hp)] with i hi hi'
  exact (h.maxes_iff (p := P i) hi').mp hi

/-- A closed side constraint isolates the desired limit of the maximizers. -/
theorem BusemannEvent.maxes_tendsto (h : BusemannEvent g) (hp : p.2 < t)
    (hP : Tendsto P l (𝓝 p)) (hm : ∀ᶠ i in l, Z i ∈ signedMaxes g d σ (P i) t)
    {K : Set ℝ} (hc : IsClosed K) (hK : ∀ᶠ i in l, Z i ∈ K)
    (hu : ∀ w ∈ signedMaxes g d σ p t, w ∈ K → w = z) : Tendsto Z l (𝓝 z) := by
  let a := ‖p‖ + |t| + 1
  obtain ⟨M,_,hM⟩ := h.maxes_bound d σ (show 0 ≤ a by unfold a; positivity)
  have ha : ‖p‖ < a := by unfold a; linarith [abs_nonneg t]
  have ht : |t| ≤ a := by unfold a; linarith [norm_nonneg p]
  refine (isCompact_Icc (a := -M) (b := M)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hm,hP.norm.eventually (gt_mem_nhds ha),
      (continuous_snd.tendsto p |>.comp hP).eventually (gt_mem_nhds hp)] with i hi hi' hi''
    exact abs_le.mp (hM (P i) t (Z i) (inBox_iff.mpr (le_of_lt hi')) ht hi'' hi)
  · intro w _ hw
    exact hu w (h.maxes_limit hp hP hw hm) (hc.mem_of_mapClusterPt hw hK)

end StationaryHorizon
