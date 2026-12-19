import StationaryHorizon.StateDrift
import StationaryHorizon.UCVersion

open Set Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {p q : C(ℝ, ℝ)} {d : ℝ}

theorem StateDrift.admissible (h : StateDrift p d) :
    IsUC (fun x => (p x : EReal)) := by
  obtain ⟨w,_,hu⟩ := h.1.basin.two_slopes
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hu 1 one_pos).1
  obtain ⟨l,hl⟩ := eventually_atBot.mp (hu 1 one_pos).2
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc l r) p.continuous.continuousOn
  let B := |2*d|+|2*w|+1
  have hB : 0 < B := by unfold B; positivity
  refine continuous_path_uc (a := |A|+1) (by positivity) hB ?_
  intro x
  by_cases hm : x ∈ Icc l r
  · have ha := hA x hm
    rw [Real.norm_eq_abs] at ha
    linarith only [ha,le_abs_self (p x),le_abs_self A,mul_nonneg hB.le (abs_nonneg x)]
  have hv : p x ≤ max (2*d*x) (2*w*x) + 1*|x| := by
    apply EReal.coe_le_coe_iff.mp
    rcases le_total x l with hx|hx
    · exact hl x hx
    · exact hr x (le_of_not_ge fun h' => hm ⟨hx,h'⟩)
  have hd := le_abs_self (2*d*x)
  have hw := le_abs_self (2*w*x)
  rw [abs_mul] at hd hw
  unfold B
  rcases le_total (2*d*x) (2*w*x) with ht|ht
  · rw [max_eq_right ht] at hv
    linarith only [hv,hw,abs_nonneg A,mul_nonneg (abs_nonneg (2*d)) (abs_nonneg x)]
  · rw [max_eq_left ht] at hv
    linarith only [hv,hd,abs_nonneg A,mul_nonneg (abs_nonneg (2*w)) (abs_nonneg x)]

theorem shift_comparison (f : ℝ → ℝ) (c : ℝ) {l : Filter ℝ}
    (ht : Tendsto (fun x : ℝ => |x|) l atTop) :
    TailComparison (fun x => ((f x / x : ℝ) : EReal))
      (fun x => (((f x-c) / x : ℝ) : EReal)) l := by
  intro a b hab
  have hu : ∀ᶠ x in l, |c/x| ≤ b-a := by
    filter_upwards [ht.eventually (eventually_ge_atTop (|c|/(b-a))),
      ht.eventually (eventually_gt_atTop 0)] with x hx h₀
    rw [abs_div,div_le_iff₀ h₀,mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp hx
  simp only [EReal.coe_le_coe_iff,sub_div]
  constructor <;> intro he <;> filter_upwards [he,hu] with x hx hx' <;>
    linarith only [hx,(abs_le.mp hx').1,(abs_le.mp hx').2]

theorem StateDrift.transfer (hp : StateDrift p d)
    (hd : PrescribedDrift (fun x => (q x : EReal)) d)
    {m : ℝ} (hb : ∀ x, p x ≤ q x + m + |x|) : StateDrift q d := by
  refine ⟨hd,?_,?_⟩
  · obtain ⟨a,_,ha⟩ := EReal.exists_between_coe_real hp.2.1
    by_contra! hn
    have hu := eventually_lt_of_limsup_lt (hn.trans_lt (EReal.bot_lt_coe (a-2)))
    apply ha.not_ge
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hu,eventually_gt_atTop 0,eventually_ge_atTop m] with x hx hx₀ hxm
    rw [pathSlope,slopeAt_real,EReal.coe_lt_coe_iff,div_lt_iff₀ hx₀] at hx
    rw [pathSlope,slopeAt_real,EReal.coe_le_coe_iff,div_le_iff₀ hx₀]
    have he := hb x
    rw [abs_of_pos hx₀] at he
    linarith
  · obtain ⟨a,ha,_⟩ := EReal.exists_between_coe_real hp.2.2
    by_contra! hn
    have hu := eventually_lt_of_lt_liminf ((EReal.coe_lt_top (a+2)).trans_le hn)
    apply ha.not_ge
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hu,eventually_lt_atBot 0,eventually_le_atBot (-m)] with x hx hx₀ hxm
    rw [pathSlope,slopeAt_real,EReal.coe_lt_coe_iff,lt_div_iff_of_neg hx₀] at hx
    rw [pathSlope,slopeAt_real,EReal.coe_le_coe_iff,le_div_iff_of_neg hx₀]
    have he := hb x
    rw [abs_of_neg hx₀] at he
    linarith

theorem StateDrift.evolved (hp : StateDrift p d)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ} (h : GlobalParabolicBound L C)
    (hl : SliceContinuous L s) (ht : s < t)
    (he : ∀ y, q y = evolve L (fun x => (p x : EReal)) s t y -
      evolve L (fun x => (p x : EReal)) s t 0) : StateDrift q d := by
  let f := fun x => (p x : EReal)
  let v := evolve L f s t
  have hv := h.prescribed_drift hp.admissible hl ht hp.1
  have hc (l : Filter ℝ) (h₀ : Tendsto (fun x : ℝ => |x|) l atTop) :
      TailComparison (slopeAt (fun x => (v x : EReal))) (pathSlope q) l := by
    have h₁ := funext (slopeAt_real v)
    have h₂ : pathSlope q = (fun x => (((v x - v 0)/x : ℝ) : EReal)) := by
      funext x
      rw [pathSlope,slopeAt_real,he]
    rw [h₁,h₂]
    exact shift_comparison v _ h₀
  have hu := hc atTop (tendsto_atTop_mono le_abs_self tendsto_id)
  have hd := hc atBot (tendsto_atTop_mono neg_le_abs tendsto_neg_atBot_atTop)
  obtain ⟨A,_,ha⟩ := h.sublinear (s := s) (sub_pos.mpr ht) (sub_pos.mpr ht)
    (show (0:ℝ) < 1/2 by norm_num)
  refine hp.transfer ?_ (m := A + v 0) ?_
  · exact ⟨fun hz => ⟨hu.limits.2.trans (hv.1 hz).1,(hv.1 hz).2.trans hd.limits.1⟩,
      fun hx => ⟨hu.tendsto (hv.2.1 hx).1,(hv.2.1 hx).2.trans_le hd.limits.1⟩,
      fun hx => ⟨hd.tendsto (hv.2.2 hx).1,hu.limits.2.trans_lt (hv.2.2 hx).2⟩⟩
  intro x
  obtain ⟨z,hz⟩ := (h.evolve_continuous hp.admissible hl).2 t x ht
  obtain ⟨_,_,_,hm⟩ := value_at_exit hz
  have h₁ : p x + L x s x t ≤ v x := hm x (p x) le_rfl
  have h₂ := (abs_le.mp (ha x x t le_rfl le_rfl)).1
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h₂
  have h₃ : q x = v x - v 0 := he x
  linarith only [h₁,h₂,h₃]

end
end StationaryHorizon
