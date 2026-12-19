import StationaryHorizon.Semigroup

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL

namespace StationaryHorizon

noncomputable section

abbrev SheetField := C(ℝ × ℝ, ℝ)

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

theorem independent_last {W : Fin (n+1) → Ω → SheetField}
    (hm : ∀ i, Measurable (W i)) (hi : iIndepFun W Q) :
    IndepFun (fun ω (i : Fin n) => W i.castSucc ω) (W (Fin.last n)) Q := by
  let S := Finset.univ.erase (Fin.last n)
  let T := ({Fin.last n} : Finset (Fin (n+1)))
  have hst : Disjoint S T := by simp [S,T]
  let j (i : Fin n) : S := ⟨i.castSucc,Finset.mem_erase.mpr
    ⟨Fin.castSucc_ne_last i,Finset.mem_univ _⟩⟩
  exact (hi.indepFun_finset S T hst hm).comp
    (Measurable.of_eval fun i => measurable_pi_apply (j i))
    (measurable_pi_apply (⟨Fin.last n,by simp [T]⟩ : T))

variable {τ : Fin (n+2) → ℝ}

def adjacentSlab (ht : StrictMono τ) (i : Fin (n+1)) :=
  continuumLandscapeSlab (τ i.castSucc) (τ i.succ) (ht (Fin.castSucc_lt_succ_iff.mpr (le_refl i)))

def yHistory (τ : Fin (n+2) → ℝ) (u : YState) (g : LandscapeField) (i : Fin (n+1)) :=
  yFlow g u (τ 0) (τ i.castSucc)

theorem measurable_yHistory (τ : Fin (n+2) → ℝ) (u : YState) :
    Measurable (yHistory τ u) :=
  Measurable.of_eval fun i => (measurable_yFlow (τ 0) (τ i.castSucc)).comp (measurable_id.prodMk measurable_const)

/-- Every state in the observed history can be computed from the preceding
adjacent slabs alone. -/
theorem yHistory_factor (ht : StrictMono τ) (u : YState) :
    ∃ F : (Fin n → SheetField) → Fin (n+1) → YState, Measurable F ∧
      ∀ g, RegularLandscape g →
        F (fun i => adjacentSlab ht i.castSucc g) = yHistory τ u g := by
  have he (i : Fin (n+1)) : ∃ f : (Fin n → SheetField) → YState, Measurable f ∧
      ∀ g, RegularLandscape g →
        f (fun j => adjacentSlab ht j.castSucc g) = yHistory τ u g i := by
    induction i using Fin.induction with
    | zero => exact ⟨fun _ => u,measurable_const,fun _ _ => by simp [yHistory,yFlow]⟩
    | succ i ih =>
      obtain ⟨f,hf,he⟩ := ih
      refine ⟨fun w => updateY (f w,w i),measurable_updateY.comp
        (hf.prodMk (measurable_pi_apply i)),?_⟩
      intro g hg
      dsimp only
      rw [he g hg]
      have ha := ht.monotone (Fin.zero_le i.castSucc.castSucc)
      have hb := ht (Fin.castSucc_lt_succ_iff.mpr (le_refl i.castSucc))
      have h := hg.flow u ha hb.le
      rw [yFlow,dite_eq_left hb] at h
      exact h
  choose f hm hf using he
  exact ⟨fun w i => f i w,Measurable.of_eval hm,fun g hg => funext fun i => hf i g hg⟩

theorem independent_next_slab {P : ProbabilityMeasure LandscapeField}
    {σ : ProbabilityMeasure SheetField} (hp : IsContinuumLandscapeLaw σ P)
    (hr : ∀ᵐ g ∂P.toMeasure, RegularLandscape g)
    (ht : StrictMono τ) (u : YState) :
    IndepFun (yHistory τ u) (adjacentSlab ht (Fin.last n)) P.toMeasure := by
  have hi : iIndepFun (adjacentSlab ht) P.toMeasure := by
    apply hp.2.1 (n+1) (fun i => τ i.castSucc) (fun i => τ i.succ)
      (fun i => ht (Fin.castSucc_lt_succ_iff.mpr (le_refl i)))
    intro i j hij
    rcases lt_or_gt_of_ne hij with he|he
    · exact Or.inl (ht.monotone (by change i.val + 1 ≤ j.val; omega))
    · exact Or.inr (ht.monotone (by change j.val + 1 ≤ i.val; omega))
  obtain ⟨F,hf,he⟩ := yHistory_factor ht u
  have hi' := (independent_last (fun _ => measurable_slab _) hi).comp hf measurable_id
  exact hi'.congr (hr.mono he) Filter.EventuallyEq.rfl

end
end StationaryHorizon
