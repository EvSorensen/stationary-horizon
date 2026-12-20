module

public import StationaryHorizon.Pinned

@[expose] public section

/-! Deterministic facts needed for iteration on ordered tuples of paths. -/

open PathLaws.Queues Filter Set
open scoped Topology

namespace StationaryHorizon

theorem pastMax_slope {u : ℝ → ℝ} {a : ℝ} (hc : Continuous u)
    (ht : Tendsto u atBot atBot) (ha : 0 < a) (hs : has_left_slope u a) :
    has_left_slope (pastMax u) a := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c, hbc, hca⟩ := exists_between (max_lt hb ha)
    have hpos := (le_max_right _ _).trans_lt hbc
    obtain ⟨l, hl⟩ := eventually_atBot.mp (hs.eventually (lt_mem_nhds hca))
    filter_upwards [eventually_le_atBot l, eventually_lt_atBot (0 : ℝ)] with x hx hx0
    apply lt_of_lt_of_le ((le_max_left _ _).trans_lt hbc)
    apply (le_div_iff_of_neg hx0).mpr
    refine csSup_le (nonempty_Iic.image u) ?_
    rintro _ ⟨t, htx, rfl⟩
    have ht0 : t < 0 := lt_of_le_of_lt htx hx0
    have hr : c < u t / t := hl t (le_trans htx hx)
    exact ((lt_div_iff_of_neg ht0).mp hr).le.trans (mul_le_mul_of_nonneg_left htx hpos.le)
  · intro b hb
    filter_upwards [hs.eventually (gt_mem_nhds hb), eventually_lt_atBot (0 : ℝ)] with x hx hx0
    exact lt_of_le_of_lt (div_le_div_of_nonpos_of_le hx0.le
      (le_csSup (past_bdd hc ht x) ⟨x, mem_Iic.mpr le_rfl, rfl⟩)) hx

/-- Running maxima preserve increment order. The maximizing points need not
be selected measurably, or even attained. -/
theorem pastMax_increment {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (tu : Tendsto u atBot atBot) (tv : Tendsto v atBot atBot) (h : increment_le u v) :
    increment_le (pastMax u) (pastMax v) := by
  intro x y hxy
  unfold increment
  apply sub_le_iff_le_add.mpr
  refine csSup_le (nonempty_Iic.image u) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t x with htx | hxt
  · have hu' : u t ≤ pastMax u x := le_csSup (past_bdd hu tu x) ⟨t, htx, rfl⟩
    linarith [pastMax_mono hv tv hxy.le]
  · have hv' : v t ≤ pastMax v y := le_csSup (past_bdd hv tv y) ⟨t, ht, rfl⟩
    have hprev : pastMax v x ≤ pastMax u x + v t - u t := by
      refine csSup_le (nonempty_Iic.image v) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hu' : u s ≤ pastMax u x := le_csSup (past_bdd hu tu x) ⟨s, hs, rfl⟩
      have hd : u t - u s ≤ v t - v s := h s t (lt_of_le_of_lt hs hxt)
      linarith
    linarith

variable {B Z W : PinnedPath} {a b : ℝ}

theorem queue_slopes (hB : has_left_slope B a) (hZ : has_left_slope Z b) (hab : a < b) :
    queue_domain B Z ∧ has_left_slope (queue (B,Z)).1 a ∧ has_left_slope (queue (B,Z)).2 b := by
  have hgap : has_left_slope ((Z : ℝ → ℝ) - (B : ℝ → ℝ)) (b - a) := by
    simpa only [has_left_slope, Pi.sub_apply, sub_div] using hZ.sub hB
  have hd := (queue_preserves_left_slopes_provider ⟨1, one_pos⟩ B Z a b hB hZ hab).1
  have hc : Continuous ((Z : ℝ → ℝ) - (B : ℝ → ℝ)) := Z.1.continuous.sub B.1.continuous
  have hm := pastMax_slope hc (queue_tail hd) (sub_pos.mpr hab) hgap
  have hq : has_left_slope (workload Z B) 0 := by
    have hlim := (hB.sub hZ).add hm
    rw [show a - b + (b - a) = 0 by ring] at hlim
    simpa only [has_left_slope, workload_eq hc (queue_tail hd), add_div, sub_div] using hlim
  have hconst := tendsto_id.const_div_atBot (workload Z B 0)
  have hr : (fun t => (queue (B,Z)).1 t) = residual Z B :=
    funext fun t => congrArg Prod.fst (queue_apply hd t)
  have hd' : (fun t => (queue (B,Z)).2 t) = departure Z B :=
    funext fun t => congrArg Prod.snd (queue_apply hd t)
  refine ⟨hd, ?_, ?_⟩
  · rw [show ((queue (B,Z)).1 : ℝ → ℝ) = residual Z B from hr]
    simpa only [has_left_slope, residual, add_div, sub_div, id_eq, add_zero, sub_zero]
      using (hB.add hconst).sub hq
  · rw [show ((queue (B,Z)).2 : ℝ → ℝ) = departure Z B from hd']
    simpa only [has_left_slope, departure, add_div, sub_div, id_eq, add_zero, sub_zero]
      using (hZ.add hq).sub hconst

theorem departure_order (hz : queue_domain B Z) (hw : queue_domain B W)
    (h : increment_le Z W) : increment_le (queue (B,Z)).2 (queue (B,W)).2 := by
  have cz : Continuous ((Z : ℝ → ℝ) - (B : ℝ → ℝ)) := Z.1.continuous.sub B.1.continuous
  have cw : Continuous ((W : ℝ → ℝ) - (B : ℝ → ℝ)) := W.1.continuous.sub B.1.continuous
  have hm := pastMax_increment cz cw (queue_tail hz) (queue_tail hw) (by
    intro x y hxy
    simp only [increment, Pi.sub_apply]
    have h' : Z y - Z x ≤ W y - W x := h x y hxy
    linarith)
  intro x y hxy
  have hp := hm x y hxy
  have ez (t : ℝ) : (queue (B,Z)).2 t = departure Z B t := congrArg Prod.snd (queue_apply hz t)
  have ew (t : ℝ) : (queue (B,W)).2 t = departure W B t := congrArg Prod.snd (queue_apply hw t)
  simp only [increment, ez, ew, departure, workload_eq cz (queue_tail hz),
    workload_eq cw (queue_tail hw)] at *
  linarith

end StationaryHorizon
