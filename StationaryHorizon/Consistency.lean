import StationaryHorizon.ProfileScaling

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n m : ℕ}

/-- Insert a new lowest profile and pass every other profile through it. -/
def insertLowest (q : PinnedPath × (Fin n → PinnedPath)) : Fin (n+1) → PinnedPath :=
  Fin.cases q.1 (update q)

theorem insertLowest_preserving (μ : Fin (n+1) → Measure PinnedPath)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving insertLowest ((μ 0).prod (profileLaw (fun i : Fin n => μ i.succ)))
      (profileLaw μ) := by
  let ν (i : Fin n) := μ i.succ
  have hm : Measurable (insertLowest (n := n)) := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_update
  have head : MeasurePreserving (fun p : Fin (n+1) → PinnedPath =>
      (p 0, fun i : Fin n => p i.succ)) (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) := by
    simpa only [ν, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail_def, Fin.succAbove_zero] using
      measurePreserving_piFinSuccAbove μ 0
  have ht : MeasurePreserving (horizon n) (Measure.pi ν) (profileLaw ν) :=
    ⟨measurable_horizon n, rfl⟩
  have h := ((MeasurePreserving.id (μ 0)).prod ht).comp head
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  rfl

theorem tail_preserving {μ : Fin (n+1) → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (μ i)] {a : Fin (n+1) → ℝ} (ha : StrictMono a)
    (hb : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (a i)) :
    MeasurePreserving (fun p : Fin (n+1) → PinnedPath => fun j : Fin n => p j.succ)
      (profileLaw μ) (profileLaw (fun i : Fin n => μ i.succ)) := by
  have ht : StrictMono (fun i : Fin n => a i.succ) :=
    fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
  have hu := brownian_profile_preserving ht (fun i => ha (Fin.succ_pos i)) (hb 0)
    (fun i => hb i.succ)
  have hm : Measurable (fun p : Fin (n+1) → PinnedPath => fun j : Fin n => p j.succ) :=
    Measurable.of_eval fun j => measurable_pi_apply j.succ
  refine ⟨hm, ?_⟩
  rw [← (insertLowest_preserving μ).map_eq, Measure.map_map hm (insertLowest_preserving μ).measurable]
  exact hu.map_eq

/-- Consistency under restriction to any ordered subfamily. If the lowest
direction is absent, use invariance under its Brownian update. Otherwise
retain the lowest line and restrict the independent remaining family. -/
theorem unit_profile_consistency {μ : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (μ i)] {a : Fin n → ℝ} (ha : StrictMono a)
    (hb : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (a i))
    {f : Fin m → Fin n} (hf : StrictMono f) :
    MeasurePreserving (fun p : Fin n → PinnedPath => fun i => p (f i))
      (profileLaw μ) (profileLaw (fun i => μ (f i))) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      have he : f = id := Subsingleton.elim _ _
      subst f
      exact MeasurePreserving.id _
    | succ m => exact Fin.elim0 (f 0)
  | succ n ih =>
    have ht : StrictMono (fun i : Fin n => a i.succ) :=
      fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
    have step {k : ℕ} (g : Fin k → Fin n) (hg : StrictMono g) :=
      ih ht (fun i => hb i.succ) hg
    by_cases h : ∀ i, f i ≠ 0
    · let g (i : Fin m) := (f i).pred (h i)
      have he (i : Fin m) : (g i).succ = f i := Fin.succ_pred _ _
      have hg : StrictMono g := fun i j hij =>
        Fin.succ_lt_succ_iff.mp (by rw [he, he]; exact hf hij)
      simpa only [Function.comp_def, he] using (step g hg).comp (tail_preserving ha hb)
    push Not at h
    obtain ⟨i, hi⟩ := h
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      have h₀ : f 0 = 0 := le_antisymm ((hf.monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
      have hp (j : Fin m) : f j.succ ≠ 0 := fun e =>
        (hf (Fin.succ_pos j)).ne' (e.trans h₀.symm)
      let g (j : Fin m) := (f j.succ).pred (hp j)
      have he (j : Fin m) : (g j).succ = f j.succ := Fin.succ_pred _ _
      have hg : StrictMono g := fun j k hjk =>
        Fin.succ_lt_succ_iff.mp (by rw [he, he]; exact hf (Fin.succ_lt_succ_iff.mpr hjk))
      have hi' := insertLowest_preserving (fun j => μ (f j))
      simp only [h₀, ← he] at hi'
      have hcomp := hi'.comp ((MeasurePreserving.id (μ 0)).prod (step g hg))
      have hm : Measurable (fun p : Fin (n+1) → PinnedPath => fun j => p (f j)) :=
        Measurable.of_eval fun j => measurable_pi_apply (f j)
      refine ⟨hm, ?_⟩
      rw [← (insertLowest_preserving μ).map_eq,
        Measure.map_map hm (insertLowest_preserving μ).measurable]
      refine Eq.trans ?_ hcomp.map_eq
      congr 1
      funext p j
      cases j using Fin.cases with
      | zero => simp only [Function.comp_apply, h₀]; rfl
      | succ j => simp only [Function.comp_apply, ← he]; rfl

/-- Consistency in the variance-two convention of the stationary horizon. -/
theorem profile_consistency {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)] {a : Fin n → ℝ} (ha : StrictMono a)
    (hb : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    {f : Fin m → Fin n} (hf : StrictMono f) :
    MeasurePreserving (fun p : Fin n → PinnedPath => fun i => p (f i))
      (profileLaw ν) (profileLaw (fun i => ν (f i))) := by
  choose μ hp hμ using fun i => KPZHorizon.pinned_brownian_law_exists (a i)
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := hp i
  have hv (i) : is_two_sided_brownian_with_drift Subtype.val (ν i)
      ((1:ℝ)^2*2*1) (1*2*a i+0) := by simpa using hb i
  have h₁ := profile_scaling two_pos one_pos 0 0 ha hμ hv
  have h₂ := profile_scaling two_pos one_pos 0 0 (ha.comp hf) (fun j => hμ (f j)) (fun j => hv (f j))
  have h₃ := unit_profile_consistency ha hμ hf
  have hm : Measurable (fun p : Fin n → PinnedPath => fun j => p (f j)) :=
    Measurable.of_eval fun j => measurable_pi_apply (f j)
  refine ⟨hm, ?_⟩
  rw [← h₁.map_eq, Measure.map_map hm h₁.measurable]
  exact (h₂.comp h₃).map_eq

end
end StationaryHorizon
