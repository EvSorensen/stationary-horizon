import StationaryHorizon.TailLimits

open Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- The limits in the drift assumptions of Theorem 2.1.
Extended slopes retain infinite one-sided bounds. -/
def PrescribedDrift (f : ℝ → EReal) (ξ : ℝ) : Prop :=
  (ξ = 0 → limsup (slopeAt f) atTop ≤ 0 ∧ 0 ≤ liminf (slopeAt f) atBot) ∧
  (0 < ξ → Tendsto (slopeAt f) atTop (𝓝 ((2*ξ : ℝ) : EReal)) ∧
    ((-2*ξ : ℝ) : EReal) < liminf (slopeAt f) atBot) ∧
  (ξ < 0 → Tendsto (slopeAt f) atBot (𝓝 ((2*ξ : ℝ) : EReal)) ∧
    limsup (slopeAt f) atTop < ((-2*ξ : ℝ) : EReal))

variable {f : ℝ → EReal} {ξ : ℝ}

theorem PrescribedDrift.basin (h : PrescribedDrift f ξ) : Basin f ξ := by
  refine ⟨fun hz => ⟨fun ε hε => ?_,fun ε hε => ?_⟩,fun hp => ?_,fun hn => ?_⟩
  · have he : limsup (slopeAt f) atTop < ε :=
      (h.1 hz).1.trans_lt (EReal.coe_pos.mpr hε)
    filter_upwards [eventually_lt_of_limsup_lt he,eventually_gt_atTop 0] with x hx h0
    exact (slopeAt_pos f h0 ε).1.mp hx.le
  · have he : ((-ε : ℝ) : EReal) < liminf (slopeAt f) atBot :=
      (EReal.coe_neg'.mpr (neg_neg_of_pos hε)).trans_le (h.1 hz).2
    filter_upwards [eventually_lt_of_lt_liminf he,eventually_lt_atBot 0] with x hx h0
    exact (slopeAt_neg f h0 (-ε)).2.mp hx.le
  · obtain ⟨ht,hl⟩ := h.2.1 hp
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hl
    refine ⟨fun ε hε => ?_,c,EReal.coe_lt_coe_iff.mp hc,?_⟩
    · have hu := ht.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)))
      have hd := ht.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)))
      filter_upwards [hu,hd,eventually_gt_atTop 0] with x hx hy h0
      exact ⟨(slopeAt_pos f h0 _).2.mp (le_of_lt hy), (slopeAt_pos f h0 _).1.mp (le_of_lt hx)⟩
    · filter_upwards [eventually_lt_of_lt_liminf hc',eventually_lt_atBot 0] with x hx h0
      exact (slopeAt_neg f h0 c).2.mp hx.le
  · obtain ⟨ht,hu⟩ := h.2.2 hn
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hu
    refine ⟨fun ε hε => ?_,c,EReal.coe_lt_coe_iff.mp hc',?_⟩
    · have hu' := ht.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)))
      have hd := ht.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)))
      filter_upwards [hu',hd,eventually_lt_atBot 0] with x hx hy h0
      exact ⟨(slopeAt_neg f h0 _).1.mp (le_of_lt hx), (slopeAt_neg f h0 _).2.mp (le_of_lt hy)⟩
    · filter_upwards [eventually_lt_of_limsup_lt hc,eventually_gt_atTop 0] with x hx h0
      exact (slopeAt_pos f h0 c).1.mp hx.le

theorem ereal_limsup_le {u : ℝ → EReal} {l : Filter ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, u x ≤ ((a+ε : ℝ) : EReal)) :
    limsup u l ≤ (a : EReal) := by
  by_contra! hlt
  obtain ⟨b,hab,hb⟩ := EReal.exists_between_coe_real hlt
  have he := h (b-a) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab))
  rw [show a+(b-a) = b by ring] at he
  exact hb.not_ge (limsup_le_of_le (h := he))

theorem ereal_le_liminf {u : ℝ → EReal} {l : Filter ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ((a-ε : ℝ) : EReal) ≤ u x) :
    (a : EReal) ≤ liminf u l := by
  by_contra! hlt
  obtain ⟨b,hb,hab⟩ := EReal.exists_between_coe_real hlt
  have he := h (a-b) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab))
  rw [show a-(a-b) = b by ring] at he
  exact hb.not_ge (le_liminf_of_le (h := he))

theorem Basin.drift (h : Basin f ξ) : PrescribedDrift f ξ := by
  refine ⟨fun hz => ⟨?_,?_⟩,fun hp => ?_,fun hn => ?_⟩
  · rw [← EReal.coe_zero]
    refine ereal_limsup_le fun ε hε => ?_
    filter_upwards [(h.1 hz).1 ε hε,eventually_gt_atTop 0] with x hx h0
    rw [zero_add]
    exact (slopeAt_pos f h0 _).1.mpr hx
  · rw [← EReal.coe_zero]
    refine ereal_le_liminf fun ε hε => ?_
    filter_upwards [(h.1 hz).2 ε hε,eventually_lt_atBot 0] with x hx h0
    rw [zero_sub]
    exact (slopeAt_neg f h0 _).2.mpr hx
  · obtain ⟨ht,c,hc,hl⟩ := h.2.1 hp
    refine ⟨tendsto_of_le_liminf_of_limsup_le (ereal_le_liminf fun ε hε => ?_)
      (ereal_limsup_le fun ε hε => ?_), (EReal.coe_lt_coe_iff.mpr hc).trans_le
        (le_liminf_of_le (h := ?_))⟩
    · filter_upwards [ht ε hε,eventually_gt_atTop 0] with x hx h0
      exact (slopeAt_pos f h0 _).2.mpr hx.1
    · filter_upwards [ht ε hε,eventually_gt_atTop 0] with x hx h0
      exact (slopeAt_pos f h0 _).1.mpr hx.2
    · filter_upwards [hl,eventually_lt_atBot 0] with x hx h0
      exact (slopeAt_neg f h0 _).2.mpr hx
  · obtain ⟨ht,c,hc,hu⟩ := h.2.2 hn
    refine ⟨tendsto_of_le_liminf_of_limsup_le (ereal_le_liminf fun ε hε => ?_)
      (ereal_limsup_le fun ε hε => ?_), lt_of_le_of_lt (limsup_le_of_le (h := ?_))
        (EReal.coe_lt_coe_iff.mpr hc)⟩
    · filter_upwards [ht ε hε,eventually_lt_atBot 0] with x hx h0
      exact (slopeAt_neg f h0 _).2.mpr hx.2
    · filter_upwards [ht ε hε,eventually_lt_atBot 0] with x hx h0
      exact (slopeAt_neg f h0 _).1.mpr hx.1
    · filter_upwards [hu,eventually_gt_atTop 0] with x hx h0
      exact (slopeAt_pos f h0 _).1.mpr hx

theorem GlobalParabolicBound.prescribed_drift {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ}
    (h : GlobalParabolicBound L C) (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t)
    (hb : PrescribedDrift f ξ) :
    PrescribedDrift (fun y => (evolve L f s t y : EReal)) ξ := by
  have hp := h.right_comparison hf hl hst
  have hn := h.left_comparison hf hl hst
  exact ⟨fun hz => ⟨hp.limits.2.trans (hb.1 hz).1, (hb.1 hz).2.trans hn.limits.1⟩,
    fun hx => ⟨hp.tendsto (hb.2.1 hx).1, (hb.2.1 hx).2.trans_le hn.limits.1⟩,
    fun hx => ⟨hn.tendsto (hb.2.2 hx).1, hp.limits.2.trans_lt (hb.2.2 hx).2⟩⟩

end
end StationaryHorizon
