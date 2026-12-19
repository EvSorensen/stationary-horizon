import StationaryHorizon.RayGap

open Set Filter PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {a d e : ℝ} {p q : SpaceTimePoint}

theorem inBox_iff : inBox a p ↔ ‖p‖ ≤ a := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  rfl

theorem Stabilizes.pair (h : Stabilizes L d) (p q : SpaceTimePoint) :
    ∀ᶠ u : ℝ in atTop, targetValue L u d p - targetValue L u d q = rayGap L d p q := by
  obtain ⟨ε,he,hu⟩ := h (‖p‖+‖q‖+1) (by positivity)
  filter_upwards [hu] with u hw
  exact hw d (by simpa using he.le) p q
    (inBox_iff.mpr (by linarith [norm_nonneg q])) (inBox_iff.mpr (by linarith [norm_nonneg p]))

theorem Stabilizes.add (h : Stabilizes L d) (p q r : SpaceTimePoint) :
    rayGap L d p q + rayGap L d q r = rayGap L d p r := by
  obtain ⟨u,h₁,h₂,h₃⟩ := ((h.pair p q).and ((h.pair q r).and (h.pair p r))).exists
  linarith only [h₁,h₂,h₃]

theorem Stabilizes.ordered (h : Stabilizes L d) (h' : Stabilizes L e)
    (ho : Quadrangle L) (hde : d ≤ e) {x y : ℝ} (hxy : x ≤ y) (s : ℝ) :
    rayGap L d (y,s) (x,s) ≤ rayGap L e (y,s) (x,s) := by
  obtain ⟨u,h₁,h₂,hu,ht⟩ := ((h.pair (y,s) (x,s)).and ((h'.pair (y,s) (x,s)).and
    ((eventually_ge_atTop 0).and (eventually_gt_atTop s)))).exists
  rw [← h₁,← h₂]
  change L y s (u*d) u - L x s (u*d) u ≤ L y s (u*e) u - L x s (u*e) u
  linarith only [ho s u ht x y _ _ hxy (mul_le_mul_of_nonneg_left hde hu)]

theorem targetValue_continuousAt (g : LandscapeField) (u v : ℝ) (hp : p.2 < u) :
    ContinuousAt (targetValue (landscapeValue g) u v) p := by
  let F := fun q : SpaceTimePoint => ((-q.2,-q.1),-(u*v))
  have hc : Continuous F := by unfold F; fun_prop
  have hn : ∀ᶠ q in 𝓝 p, q.2 < u := continuous_snd.continuousAt.eventually (gt_mem_nhds hp)
  have ht := (landscape_slice_continuous (flipField g) (-u)).continuousAt
    (show {r : (ℝ × ℝ) × ℝ | -u < r.1.1} ∈ 𝓝 (F p) from
      (continuous_fst.fst.continuousAt.eventually (lt_mem_nhds (neg_lt_neg hp))))
  apply (ht.comp hc.continuousAt).congr
  filter_upwards [hn] with q hq
  simp only [Function.comp_apply,F,targetValue,flip_value g (neg_lt_neg hq),neg_neg]

theorem Stabilizes.continuous {g : LandscapeField} (h : Stabilizes (landscapeValue g) d) :
    Continuous (fun z : SpaceTimePoint × SpaceTimePoint => rayGap (landscapeValue g) d z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := ‖z‖+1
  have ha : ‖z‖ < a := lt_add_one _
  obtain ⟨ε,he,hu⟩ := h a (by unfold a; positivity)
  obtain ⟨u,hw,hU⟩ := (hu.and (eventually_gt_atTop a)).exists
  have hb (p : SpaceTimePoint × SpaceTimePoint) (hp : ‖p‖ < a) :
      inBox a p.1 ∧ inBox a p.2 := by
    rw [inBox_iff,inBox_iff,← max_le_iff,← Prod.norm_def]
    exact hp.le
  have hc (p : SpaceTimePoint) (hp : inBox a p) :=
    targetValue_continuousAt g u d (((le_abs_self p.2).trans hp.2).trans_lt hU)
  refine (((hc _ (hb z ha).1).comp continuous_fst.continuousAt).sub
    ((hc _ (hb z ha).2).comp continuous_snd.continuousAt)).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ha)] with w hw'
  exact hw d (by simpa using he.le) w.1 w.2 (hb w hw').1 (hb w hw').2

end
end StationaryHorizon
