import StationaryHorizon.LatticeQueue

open Set Filter Topology

namespace StationaryHorizon

noncomputable section

def backSum (F : GridRow) (m : ℤ) (n : ℕ) := ∑ i ∈ Finset.range n, F (m-i)

theorem backSum_step (F : GridRow) (m : ℤ) (n : ℕ) :
    backSum F m (n+1) = backSum F (m-1) n + F m := by
  unfold backSum
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

theorem backSum_interval (F : GridRow) (m : ℤ) (n : ℕ) :
    backSum F m n = ∑ i ∈ Finset.Ioc (m-n) m, F i := by
  induction n generalizing m with
  | zero => simp [backSum]
  | succ n ih =>
    have he : Finset.Ioc (m - (↑(n+1 : ℕ) : ℤ)) m =
        insert m (Finset.Ioc (m-1-n) (m-1)) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_Ioc]
      omega
    rw [backSum_step,ih,he,Finset.sum_insert (by simp),add_comm]

def gridReward (ω I : GridRow) (m : ℤ) (n : ℕ) :=
  backSum ω m (n+1) - backSum I m n

theorem grid_reward_zero (ω I : GridRow) (m : ℤ) :
    gridReward ω I m 0 = ω m := by simp [gridReward,backSum]

theorem grid_reward_step (ω I : GridRow) (m : ℤ) (n : ℕ) :
    gridReward ω I m (n+1) = gridReward ω I (m-1) n + ω m - I m := by
  unfold gridReward
  rw [backSum_step ω m,backSum_step I m]
  ring

theorem grid_reward_range (ω I : GridRow) (m : ℤ) :
    Set.range (gridReward ω I m) = sojournScores ω I m := by
  have he (n : ℕ) : gridReward ω I m n =
      (∑ i ∈ Finset.Icc (m-n) m, ω i) - ∑ i ∈ Finset.Ioc (m-n) m, I i := by
    have hi : Finset.Ioc (m - (↑(n+1 : ℕ) : ℤ)) m = Finset.Icc (m-n) m := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_Ioc]
      omega
    rw [gridReward,backSum_interval,backSum_interval,hi]
  ext u
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨m-n,by omega,he n⟩
  · rintro ⟨k,hk,rfl⟩
    refine ⟨(m-k).toNat,?_⟩
    rw [he,show m-↑(m-k).toNat = k by omega]

/-- Negative drift for the carry term and the variational scores. -/
def GridStable (ω I : GridRow) :=
  ∀ m : ℤ, Tendsto (fun n => backSum ω m n - backSum I m n) atTop atBot ∧
    Tendsto (gridReward ω I m) atTop atBot

end

end StationaryHorizon
