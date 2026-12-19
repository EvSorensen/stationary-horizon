import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Function
open scoped Topology

namespace StationaryHorizon

variable {Y : Type*} [MetricSpace Y]

private theorem separated_tuple {n : ℕ} {f : Fin n → Y} (hf : Injective f) :
    ∃ m : ℕ, ∀ i j, i ≠ j → 1 / ((m:ℝ)+1) ≤ dist (f i) (f j) := by
  apply Eventually.exists (f := atTop)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ hn => (hn h).elim
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (dist_pos.mpr (hf.ne h)))] with m hm
  exact fun _ => le_of_lt hm

theorem infinite_iff_tuples (S : Set Y) : S.Infinite ↔ ∀ n : ℕ, ∃ m : ℕ, ∃ f : Fin n → Y,
    (∀ i, f i ∈ S) ∧ ∀ i j, i ≠ j → 1 / ((m:ℝ)+1) ≤ dist (f i) (f j) := by
  constructor
  · intro hs n
    let e := hs.natEmbedding S
    let f : Fin n → Y := fun i => (e i).val
    have hf : Injective f := fun _ _ he => Fin.ext (e.injective (Subtype.ext he))
    obtain ⟨m,hm⟩ := separated_tuple hf
    exact ⟨m,f,fun i => (e i).property,hm⟩
  · intro h hs
    let _ := hs.fintype
    obtain ⟨m,f,hf,hd⟩ := h (Fintype.card S + 1)
    have hi : Injective (fun i => (⟨f i,hf i⟩ : S)) := by
      intro i j he
      by_contra hn
      have h₁ := hd i j hn
      rw [show f i = f j from congrArg Subtype.val he,dist_self] at h₁
      exact (not_le.mpr (by positivity)) h₁
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hc
    exact Nat.not_succ_le_self _ hc

/-- Finiteness of a compact-space fiber of a closed set is Borel. -/
theorem measurable_finite_fiber {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace Y] (S : X → Set Y)
    (hc : IsClosed {p : X × Y | p.2 ∈ S p.1}) :
    MeasurableSet {x | (S x).Finite} := by
  let U (n m : ℕ) := {p : X × (Fin n → Y) | (∀ i, p.2 i ∈ S p.1) ∧
    ∀ i j, i ≠ j → 1 / ((m:ℝ)+1) ≤ dist (p.2 i) (p.2 j)}
  have hu (n m) : IsClosed (U n m) := by
    unfold U
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_iInter fun i => hc.preimage (f := fun p : X × (Fin n → Y) =>
      (p.1,p.2 i)) (by fun_prop)).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have he : {x | (S x).Finite}ᶜ = ⋂ n, ⋃ m, Prod.fst '' U n m := by
    ext x
    change (S x).Infinite ↔ _
    rw [infinite_iff_tuples,mem_iInter]
    refine forall_congr' fun n => ?_
    rw [mem_iUnion]
    exact ⟨fun ⟨m,f,hf⟩ => ⟨m,(x,f),hf,rfl⟩,fun ⟨m,p,hp,he⟩ =>
      ⟨m,p.2,by rw [← he]; exact hp⟩⟩
  rw [← compl_compl {x | (S x).Finite}]
  apply MeasurableSet.compl
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    (isClosedMap_fst_of_compactSpace _ (hu n m)).measurableSet

end StationaryHorizon
