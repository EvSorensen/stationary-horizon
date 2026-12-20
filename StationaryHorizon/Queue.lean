module

public import StationaryHorizon.Laplace
public import PathLaws.Frozen.KH.Queues.IncrementLe
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! The zero-temperature queue. The argument order follows the dissertation,
with the higher drift first. -/

open MeasureTheory Filter Set PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

noncomputable section

def pastMax (u : ℝ → ℝ) (y : ℝ) := sSup (u '' Iic y)

variable {u : ℝ → ℝ}

theorem past_bdd (hc : Continuous u) (ht : Tendsto u atBot atBot) (y : ℝ) :
    BddAbove (u '' Iic y) := by
  obtain ⟨l, hl⟩ := eventually_atBot.1 (ht.eventually (eventually_le_atBot (u y)))
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := l) (b := y)).bddAbove_image hc.continuousOn
  refine ⟨max (u y) b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x l with h | h
  · exact (hl x h).trans (le_max_left _ _)
  · exact (hb ⟨x, ⟨h, hx⟩, rfl⟩).trans (le_max_right _ _)

theorem pastMax_mono (hc : Continuous u) (ht : Tendsto u atBot atBot) :
    Monotone (pastMax u) := by
  intro x y h
  exact csSup_le_csSup (past_bdd hc ht y) (nonempty_Iic.image u)
    (image_mono (Iic_subset_Iic.mpr h))

theorem pastMax_continuous (hc : Continuous u) (ht : Tendsto u atBot atBot) :
    Continuous (pastMax u) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨z, hz, rfl⟩, hza⟩ := exists_lt_of_lt_csSup (nonempty_Iic.image u) ha
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds hza)) (exists_lt z)
    obtain ⟨w, hw, hwz⟩ := exists_between hl
    filter_upwards [lt_mem_nhds (hwz.trans_le hz)] with t ht'
    exact lt_of_lt_of_le (show a < u w from hsub ⟨hw, hwz.le⟩)
      (le_csSup (past_bdd hc ht t) ⟨w, ht'.le, rfl⟩)
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have hy : u y < b := lt_of_le_of_lt
      (le_csSup (past_bdd hc ht y) ⟨y, mem_Iic.mpr le_rfl, rfl⟩) hb
    obtain ⟨r, hr, hsub⟩ := exists_Ico_subset_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hy)) (exists_gt y)
    filter_upwards [gt_mem_nhds hr] with t ht'
    refine lt_of_le_of_lt (csSup_le (nonempty_Iic.image u) ?_) hba
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x y with h | h
    · exact (le_csSup (past_bdd hc ht y) ⟨x, h, rfl⟩).trans hb.le
    · exact (show u x < b from hsub ⟨h, lt_of_le_of_lt hx ht'⟩).le

def workload (Z B : ℝ → ℝ) (y : ℝ) :=
  sSup ((fun x => increment B x y - increment Z x y) '' Iic y)

def departure (Z B : ℝ → ℝ) (y : ℝ) := Z y + workload Z B y - workload Z B 0

def residual (Z B : ℝ → ℝ) (y : ℝ) := B y + workload Z B 0 - workload Z B y

variable {Z B : ℝ → ℝ}

theorem workload_eq (hc : Continuous (Z - B)) (ht : Tendsto (Z - B) atBot atBot)
    (y : ℝ) : workload Z B y = B y - Z y + pastMax (Z - B) y := by
  have he : (fun x => increment B x y - increment Z x y) =
      (fun t => B y - Z y + t) ∘ (Z - B) := by
    ext x
    simp only [increment, Function.comp_apply, Pi.sub_apply]
    ring
  unfold workload pastMax
  rw [he, image_comp]
  exact ((OrderIso.addLeft (B y - Z y)).map_csSup' (nonempty_Iic.image (Z - B))
    (past_bdd hc ht y)).symm

theorem departure_increment (hc : Continuous (Z - B)) (ht : Tendsto (Z - B) atBot atBot) :
    increment_le B (departure Z B) := by
  intro x y h
  unfold increment departure
  rw [workload_eq hc ht y, workload_eq hc ht x]
  linarith [pastMax_mono hc ht h.le]

theorem workload_continuous (hc : Continuous (Z - B)) (ht : Tendsto (Z - B) atBot atBot) :
    Continuous (workload Z B) := by
  have he : workload Z B = fun y => -(Z - B) y + pastMax (Z - B) y := by
    ext y
    rw [workload_eq hc ht, Pi.sub_apply, neg_sub]
  rw [he]
  exact hc.neg.add (pastMax_continuous hc ht)

/-- Pass from the positive-temperature queue kernel to the workload in (2.2). -/
theorem workload_limit (hc : Continuous (Z - B)) (ht : Tendsto (Z - B) atBot atBot)
    (y : ℝ)
    (hi : ∀ b : ℝ, 0 < b →
      IntegrableOn (fun x => Real.exp (b * (increment B x y - increment Z x y))) (Iic y) ∧
      0 < ∫ x in Iic y, Real.exp (b * (increment B x y - increment Z x y))) :
    Tendsto (fun b : ℝ => b⁻¹ * Real.log
      (∫ x in Iic y, Real.exp (b * (increment B x y - increment Z x y))))
      atTop (𝓝 (workload Z B y)) := by
  refine laplace_Iic ?_ ?_ hi
  · have he : (fun x => increment B x y - increment Z x y) =
        (fun x => B y - Z y + (Z - B) x) := by
      ext x
      simp only [increment, Pi.sub_apply]
      ring
    rw [he]
    exact continuous_const.add hc
  · obtain ⟨m, hm⟩ := past_bdd hc ht y
    refine ⟨B y - Z y + m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : Z x - B x ≤ m := hm ⟨x, hx, rfl⟩
    unfold increment
    linarith

/-- Pointwise convergence suffices for the subsequent finite-dimensional laws. -/
theorem queue_output_limit {ι : Type*} {l : Filter ι} {Q : ι → ℝ → ℝ}
    (h : ∀ y, Tendsto (fun i => Q i y) l (𝓝 (workload Z B y))) :
    Tendsto (fun i => ((fun y => B y + Q i 0 - Q i y),
      (fun y => Z y + Q i y - Q i 0))) l (𝓝 (residual Z B, departure Z B)) := by
  exact Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun y => (tendsto_const_nhds.add (h 0)).sub (h y))
    (tendsto_pi_nhds.mpr fun y => (tendsto_const_nhds.add (h y)).sub (h 0))

end
end StationaryHorizon

