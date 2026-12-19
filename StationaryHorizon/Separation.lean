import StationaryHorizon.SomeScale
import StationaryHorizon.WindowSteps

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

def separated (g : ℝ → PinnedPath) (a b : ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (-r) r, g a x = g b x) ∧
  (∃ l : ℝ, l < 0 ∧ g b l < g a l) ∧ (∃ r : ℝ, 0 < r ∧ g a r < g b r)

theorem HorizonLaws.pair_separated (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, separated (G ω) a b := by
  let v (n : ℕ) := 1/(n+1:ℝ)
  have hv : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hvp (n : ℕ) : 0 < v n := by unfold v; positivity
  have hsmall : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, directionIncrement G (-1) 1 ω (v n) -
      directionIncrement G (-1) 1 ω 0 ∈ ({0} : Set ℝ) := by
    filter_upwards [h.all_window_steps hm hd] with ω hw
    obtain ⟨ε,hε,_,hr⟩ := hw 0 (Icc (-1) 1) isCompact_Icc
    filter_upwards [hv.eventually (gt_mem_nhds hε)] with n hn
    have ht : v n ∈ Ioo 0 (0+ε) := ⟨hvp n,by simpa only [zero_add] using hn⟩
    simp only [directionIncrement, mem_singleton_iff,
      hr _ ht 1 (right_mem_Icc.mpr (by norm_num)), hr _ ht (-1) (left_mem_Icc.mpr (by norm_num)),
      sub_self]
  have hs := h.some_scale hm hd hab (-1) 1 (measurableSet_singleton 0)
    (fun c z hc hz => (mul_eq_zero.mp hz).resolve_left hc.ne') hvp hsmall
  have hbig (x y : ℝ) (hxy : x < y) : ∀ᵐ ω ∂P, ∃ r : ℝ, 0 < r ∧
      directionIncrement G (r*x) (r*y) ω b - directionIncrement G (r*x) (r*y) ω a ∈ Ioi 0 := by
    refine h.some_scale hm hd hab x y measurableSet_Ioi
      (fun c z hc hz => pos_of_mul_pos_right hz hc.le)
      (v := fun n => (n:ℝ)+1) (fun n => by positivity) ?_
    filter_upwards [h.increment_limits hd hxy] with ω hw
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    filter_upwards [(hw.1.comp ht).eventually
      (eventually_gt_atTop (directionIncrement G x y ω 0))] with n hn
    exact sub_pos.mpr hn
  filter_upwards [hs,hbig (-1) 0 (by norm_num),hbig 0 1 (by norm_num),h.pair_order hab]
    with ω h₁ h₂ h₃ ho
  obtain ⟨u,hu,he⟩ := h₁
  obtain ⟨v,hv',hl⟩ := h₂
  obtain ⟨w,hw,hr⟩ := h₃
  simp only [directionIncrement, mem_singleton_iff, mul_neg_one, mul_one,
    sub_eq_zero] at he
  simp only [directionIncrement, mem_Ioi, mul_neg_one, mul_zero, mul_one,
    (G ω a).2, (G ω b).2] at hl hr
  have heq := (endpoint_eq_onWindow (G ω a).2 (G ω b).2 ho hu.le).mp he.symm
  exact ⟨⟨u,hu,fun x hx => DFunLike.congr_fun heq ⟨x,hx⟩⟩,
    ⟨-v,neg_neg_of_pos hv',by linarith⟩, ⟨w,hw,by linarith⟩⟩

theorem separated_of_rational {g : ℝ → PinnedPath}
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    (hq : ∀ s t : ℚ, (s:ℝ) < t → separated g s t) {a b : ℝ} (hab : a < b) :
    separated g a b := by
  obtain ⟨s,hs⟩ := exists_rat_lt a
  obtain ⟨t,ht⟩ := exists_rat_gt b
  obtain ⟨u,hu,hbu⟩ := exists_rat_btwn hab
  obtain ⟨v,huv,hv⟩ := exists_rat_btwn hbu
  obtain ⟨r,hr,he⟩ := (hq s t (hs.trans (hab.trans ht))).1
  obtain ⟨⟨x,hx,hl⟩,⟨y,hy,hg⟩⟩ := (hq u v huv).2
  have hpos (c d z : ℝ) (hcd : c ≤ d) (hz : 0 ≤ z) : g c z ≤ g d z := by
    simpa only [(g c).2,(g d).2,sub_zero] using ho c d hcd 0 z hz
  have hneg (c d z : ℝ) (hcd : c ≤ d) (hz : z ≤ 0) : g d z ≤ g c z := by
    simpa only [(g c).2,(g d).2,zero_sub,neg_le_neg_iff] using ho c d hcd z 0 hz
  refine ⟨⟨r,hr,fun z hz => ?_⟩,
    ⟨x,hx,(hneg _ _ x hv.le hx.le).trans_lt (hl.trans_le (hneg _ _ x hu.le hx.le))⟩,
    ⟨y,hy,(hpos _ _ y hu.le hy.le).trans_lt (hg.trans_le (hpos _ _ y hv.le hy.le))⟩⟩
  rcases le_total 0 z with h | h
  · exact le_antisymm (hpos _ _ z hab.le h)
      ((hpos _ _ z ht.le h).trans ((he z hz).symm.le.trans (hpos _ _ z hs.le h)))
  · exact le_antisymm ((hneg _ _ z hs.le h).trans ((he z hz).le.trans (hneg _ _ z ht.le h)))
      (hneg _ _ z hab.le h)

theorem equality_interval {g : ℝ → PinnedPath} {a b : ℝ} (hs : separated g a b)
    (ho : Monotone (fun x => g b x - g a x)) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ ∀ x, g a x = g b x ↔ x ∈ Icc l r := by
  obtain ⟨⟨u,hu,he⟩,⟨v,hv,hl⟩,⟨w,hw,hr⟩⟩ := hs
  let S := {x | g a x = g b x}
  have hc : IsClosed S := isClosed_eq (g a).1.continuous (g b).1.continuous
  have hn : S.Nonempty := ⟨0,(g a).2.trans (g b).2.symm⟩
  have hb : S ⊆ Icc v w := by
    intro x hx
    change g a x = g b x at hx
    constructor
    · by_contra! h
      linarith only [ho h.le,hx,hl]
    · by_contra! h
      linarith only [ho h.le,hx,hr]
  have hk := isCompact_Icc.of_isClosed_subset hc hb
  obtain ⟨l,hmin⟩ := hk.exists_isLeast hn
  obtain ⟨r,hmax⟩ := hk.exists_isGreatest hn
  have hu' : -u ≤ u := by linarith
  refine ⟨l,r,(hmin.2 (he _ (left_mem_Icc.mpr hu'))).trans_lt (neg_neg_of_pos hu),
    hu.trans_le (hmax.2 (he _ (right_mem_Icc.mpr hu'))), fun x => ?_⟩
  refine ⟨fun hx => ⟨hmin.2 hx,hmax.2 hx⟩, fun hx => ?_⟩
  have hl' : g a l = g b l := hmin.1
  have hr' : g a r = g b r := hmax.1
  linarith only [hl',hr',ho hx.1,ho hx.2]

/-- Theorem D.5(viii), including both finite endpoints and strict
separation outside the interval, simultaneously for all direction pairs. -/
theorem HorizonLaws.all_equality_intervals (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, a < b → Monotone (fun x => G ω b x - G ω a x) ∧
      ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ ∀ x, G ω a x = G ω b x ↔ x ∈ Icc l r := by
  have hq : ∀ᵐ ω ∂P, ∀ s t : ℚ, (s:ℝ) < t → separated (G ω) s t := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ?_
    by_cases hst : (s:ℝ) < t
    · exact (h.pair_separated hm hd hst).mono fun _ hw _ => hw
    · exact .of_forall fun _ hs => (hst hs).elim
  filter_upwards [h.order hd,hq] with ω ho hrat
  intro a b hab
  have hmono : Monotone (fun x => G ω b x - G ω a x) := by
    intro x y hxy
    dsimp
    linarith only [ho a b hab.le x y hxy]
  exact ⟨hmono,equality_interval (separated_of_rational ho hrat hab) hmono⟩

end
end StationaryHorizon
