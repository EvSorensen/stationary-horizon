import StationaryHorizon.ForwardUnbounded
import StationaryHorizon.ReflectJumps
import StationaryHorizon.GapTails

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set Filter
open scoped NNReal Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.unbounded_from_unit (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (j : ℤ) :
    ∀ᵐ ω ∂P, ∀ d, jumpProfile (G ω) d j < jumpProfile (G ω) d ((j:ℝ)+1) →
      ∀ a : ℝ, ∃ x : ℝ, a < jumpProfile (G ω) d x := by
  obtain ⟨H,hH,hm',hd',he⟩ := h.shift_jumps hm hd j
  filter_upwards [hH.forward_unbounded hm' hd'] with ω hw
  intro d hj a
  have hp : (PositiveTimes (forwardJump (H ω) d)).Nonempty := by
    refine ⟨1,zero_lt_one,?_⟩
    change 0 < jumpProfile (H ω) d ((1:ℝ≥0):ℝ)
    rw [he,NNReal.coe_one,add_comm,sub_pos]
    exact hj
  obtain ⟨x,hx⟩ := hw d hp (a-jumpProfile (G ω) d j)
  rw [he] at hx
  exact ⟨x+j,by linarith only [hx]⟩

theorem HorizonLaws.jump_atTop (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, (∃ x, jumpProfile (G ω) d x ≠ 0) →
      Tendsto (jumpProfile (G ω) d) atTop atTop := by
  filter_upwards [h.order hd,ae_all_iff.mpr (h.unbounded_from_unit hm hd)] with ω ho hu
  intro d he
  have hf := jumpProfile_mono (hd ω) ho d
  obtain ⟨j,hj⟩ := unit_increase hf (by rwa [jumpProfile_zero (hd ω)])
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨x,hx⟩ := hu j d hj a
  exact (eventually_ge_atTop x).mono fun y hy => hx.le.trans (hf hy)

/-- Corollary 8.10. Every nonzero jump separates on the positive
half-line and diverges at both ends, simultaneously in direction. -/
theorem HorizonLaws.jump_tails (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, ((PositiveTimes (forwardJump (G ω) d)).Nonempty ↔
      ∃ x, jumpProfile (G ω) d x ≠ 0) ∧
      ((∃ x, jumpProfile (G ω) d x ≠ 0) →
        Tendsto (jumpProfile (G ω) d) atTop atTop ∧ Tendsto (jumpProfile (G ω) d) atBot atBot) := by
  obtain ⟨H,hH,hm',hd',he⟩ := h.reflect_jumps hm hd
  filter_upwards [h.jump_atTop hm hd,hH.jump_atTop hm' hd',he] with ω hr hl hv
  intro d
  constructor
  · constructor
    · rintro ⟨s,_,hs⟩
      exact ⟨s,hs.ne'⟩
    intro hn
    obtain ⟨x,hx,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((hr d hn).eventually (eventually_gt_atTop 0))).exists
    exact ⟨⟨x,hx.le⟩,hx,hp⟩
  intro hn
  refine ⟨hr d hn,?_⟩
  have hn' : ∃ x, jumpProfile (H ω) (-d) x ≠ 0 := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨-x,by rw [hv,neg_neg,neg_neg]; exact neg_ne_zero.mpr hx⟩
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [((hl (-d) hn').comp tendsto_neg_atBot_atTop).eventually
    (eventually_ge_atTop (-b))] with x hx
  change -b ≤ jumpProfile (H ω) (-d) (-x) at hx
  rwa [hv,neg_neg,neg_neg,neg_le_neg_iff] at hx

end StationaryHorizon
