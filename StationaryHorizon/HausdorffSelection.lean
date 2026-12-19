import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology

open Set Filter Metric TopologicalSpace
open scoped Topology

namespace StationaryHorizon

variable {X : Type*} [MetricSpace X] {K : ℕ → NonemptyCompacts X}
    {A : NonemptyCompacts X} {x : X} {z : ℕ → X}

set_option maxHeartbeats 700000 in
theorem hausdorff_mem (hk : Tendsto K atTop (𝓝 A)) (hz : Tendsto z atTop (𝓝 x))
    (hm : ∀ᶠ n in atTop, z n ∈ K n) : x ∈ A := by
  have hc : Continuous (fun p : X × NonemptyCompacts X => infDist p.1 p.2) :=
    NonemptyCompacts.uniformContinuous_infDist.continuous
  have ht := (hc.tendsto (x,A)).comp (hz.prodMk_nhds hk)
  simp only [Function.comp_def] at ht
  apply (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    (hm.mono fun _ h => infDist_zero_of_mem h)

theorem hausdorff_select (hk : Tendsto K atTop (𝓝 A)) (hx : x ∈ A) :
    ∃ z : ℕ → X, (∀ n, z n ∈ K n) ∧ Tendsto z atTop (𝓝 x) := by
  choose z hm he using fun n => (K n).isCompact.exists_infDist_eq_dist (K n).nonempty x
  refine ⟨z,hm,?_⟩
  have ht : Tendsto (fun n => infDist x (K n)) atTop (𝓝 (infDist x A)) :=
    ((NonemptyCompacts.lipschitz_infDist_const x).continuous.tendsto A).comp hk
  rw [infDist_zero_of_mem hx] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  exact ht.congr (fun n => (he n).trans (dist_comm _ _))

end StationaryHorizon
