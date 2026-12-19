import StationaryHorizon.GridScan
import StationaryHorizon.GridReward

open Filter Set

namespace StationaryHorizon

/-- The finite queue is bounded by a precisely when the initial
carry and every candidate arrival give values bounded by a. -/
theorem grid_scan_le (p : GridState) (m : ℤ) (n : ℕ) (a : ℝ) :
    (gridScan p m n).2.1 ≤ a ↔
      p.2.1 + (backSum p.2.2 m n - backSum p.1 m n) ≤ a ∧
      ∀ i < n, gridReward p.2.2 p.1 m i ≤ a := by
  induction n generalizing m a with
  | zero => simp [gridScan,backSum]
  | succ n ih =>
    rw [grid_scan_rec,add_comm,← le_sub_iff_add_le,max_le_iff,sub_le_iff_le_add,ih,
      backSum_step p.2.2 m,backSum_step p.1 m]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨by linarith only [ha],?_⟩
      rintro (_|i) hi
      · rw [grid_reward_zero]
        linarith only [hc]
      · rw [grid_reward_step]
        linarith only [hb i (by omega)]
    · rintro ⟨ha,hb⟩
      refine ⟨⟨by linarith only [ha],?_⟩,?_⟩
      · intro i hi
        have hh := hb (i+1) (by omega)
        rw [grid_reward_step] at hh
        linarith only [hh]
      · have hh := hb 0 (by omega)
        rw [grid_reward_zero] at hh
        linarith only [hh]

theorem grid_scan_forget (p : GridState) (hs : GridStable p.2.2 p.1) (m : ℤ) :
    ∀ᶠ n in atTop, (gridScan p m n).2.1 = gridS p.2.2 p.1 m := by
  let w := p.2.2 m
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hs m).2.eventually (eventually_le_atBot w))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    (hs m).1.eventually (eventually_le_atBot (w-p.2.1))] with n hn hn₀ hc
  have hall := (grid_scan_le p m n _).mp le_rfl
  have hw := hall.2 0 hn₀
  rw [grid_reward_zero] at hw
  have hub : (gridScan p m n).2.1 ∈ upperBounds (sojournScores p.2.2 p.1 m) := by
    rw [← grid_reward_range]
    rintro _ ⟨i,rfl⟩
    exact if h : i < n then hall.2 i h else (hN i (by omega)).trans hw
  refine le_antisymm ?_ (csSup_le (sojourn_nonempty _ _ _) hub)
  have hl (i : ℕ) : gridReward p.2.2 p.1 m i ≤ gridS p.2.2 p.1 m := by
    apply le_csSup ⟨_,hub⟩
    rw [← grid_reward_range]
    exact mem_range_self _
  refine (grid_scan_le p m n _).mpr ⟨?_,fun i _ => hl i⟩
  have h₀ := hl 0
  rw [grid_reward_zero] at h₀
  change backSum p.2.2 m n - backSum p.1 m n ≤ p.2.2 m - p.2.1 at hc
  linarith only [hc,h₀]

end StationaryHorizon
