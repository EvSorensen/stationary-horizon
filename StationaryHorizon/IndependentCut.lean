import StationaryHorizon.GridFactor
import StationaryHorizon.Independence

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure SheetField}

theorem grid_family_factor {N : ℕ} {τ : Fin (N+1) → ℝ} {ι : Type*} [Finite ι]
    (hp : IsContinuumLandscapeLaw σ P) (ht : StrictMono τ)
    (S : Finset (Fin N)) (p : ι → LandscapeDomain)
    (hs : ∀ i, (p i).val 2 ∈ range τ) (hu : ∀ i, (p i).val 3 ∈ range τ)
    (hc : ∀ i, ∀ j : Fin N, (p i).val 2 ≤ τ j.castSucc → τ j.succ ≤ (p i).val 3 → j ∈ S) :
    ∃ F : (S → SheetField) → ι → ℝ, Measurable F ∧
      ∀ᵐ g ∂P.toMeasure, F (fun j => continuumAdjacentFields g τ ht j) = fun i => g (p i) := by
  choose F hm he using fun i => grid_factor hp ht S (p i) (hs i) (hu i) (hc i)
  refine ⟨fun w i => F i w,Measurable.of_eval hm,?_⟩
  filter_upwards [ae_all_iff.mpr he] with g hg
  exact funext hg

/-- Past and future sigma fields are independent even when the
observation intervals on each individual side overlap. -/
theorem independent_time_cut {ι κ : Type*} (hp : IsContinuumLandscapeLaw σ P)
    (T : ℝ) (p : ι → LandscapeDomain) (q : κ → LandscapeDomain)
    (h₁ : ∀ i, (p i).val 3 ≤ T) (h₂ : ∀ j, T ≤ (q j).val 2) :
    IndepFun (fun g : LandscapeField => fun i => g (p i))
      (fun g : LandscapeField => fun j => g (q j)) P.toMeasure := by
  classical
  refine IndepFun.process_indepFun_process₀ (X := fun i (g : LandscapeField) => g (p i)) (Y := fun j (g : LandscapeField) => g (q j))
    (fun _ => (ContinuousMap.measurable_eval _).aemeasurable)
    (fun _ => (ContinuousMap.measurable_eval _).aemeasurable) ?_
  intro I J
  let A := insert T ((I.image (fun i => (p i).val 2) ∪ I.image (fun i => (p i).val 3)) ∪
    (J.image (fun j => (q j).val 2) ∪ J.image (fun j => (q j).val 3)))
  obtain ⟨N,τ,ht,ha⟩ := finite_time_grid A ⟨T,Finset.mem_insert_self _ _⟩
  let S := Finset.univ.filter (fun k : Fin N => τ k.succ ≤ T)
  let U := Finset.univ.filter (fun k : Fin N => T ≤ τ k.castSucc)
  have hd : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact (ht (Fin.castSucc_lt_succ : k.castSucc < k.succ)).not_ge
      ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hk').2)
  obtain ⟨F,hF,he⟩ := grid_family_factor hp ht S (fun i : I => p i)
    (fun i => ha _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property)))))
    (fun i => ha _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)))))
    (fun i k _ hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans (h₁ i)⟩)
  obtain ⟨G,hG,hf⟩ := grid_family_factor hp ht U (fun j : J => q j)
    (fun j => ha _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.property)))))
    (fun j => ha _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.property)))))
    (fun j k hk _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h₂ j).trans hk⟩)
  have hi := (independent_grid hp ht).indepFun_finset S U hd
    (measurable_continuumAdjacentFields τ ht)
  exact (hi.comp hF hG).congr he hf

end
end StationaryHorizon
