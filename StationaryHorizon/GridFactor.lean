import StationaryHorizon.Flip
import StationaryHorizon.History

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL

namespace StationaryHorizon

noncomputable section

variable {N : ℕ} {τ : Fin (N+1) → ℝ} {P : ProbabilityMeasure LandscapeField}
    {σ : ProbabilityMeasure SheetField}

theorem finite_time_grid (A : Finset ℝ) (hA : A.Nonempty) :
    ∃ (N : ℕ) (τ : Fin (N+1) → ℝ), StrictMono τ ∧ ∀ x ∈ A, x ∈ range τ := by
  have hc : A.card = A.card-1+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hA)).symm
  refine ⟨_,A.orderEmbOfFin hc,(A.orderEmbOfFin hc).strictMono,fun x hx => ?_⟩
  rwa [Finset.range_orderEmbOfFin]

theorem independent_grid (hp : IsContinuumLandscapeLaw σ P) (ht : StrictMono τ) :
    iIndepFun (fun i g => continuumAdjacentFields g τ ht i) P.toMeasure := by
  have hsep : ∀ i j : Fin N, i ≠ j →
      τ i.succ ≤ τ j.castSucc ∨ τ j.succ ≤ τ i.castSucc := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Or.inl (ht.monotone (by change i.val+1 ≤ j.val; omega))
    · exact Or.inr (ht.monotone (by change j.val+1 ≤ i.val; omega))
  simpa only [continuumLandscapeSlab_eq_adjacent] using hp.2.1 N
    (fun i => τ i.castSucc) (fun i => τ i.succ) (fun i => ht Fin.castSucc_lt_succ) hsep

/-- A time interval can be read from any subcollection of adjacent
sheets containing the edges of its block. -/
theorem grid_factor (hp : IsContinuumLandscapeLaw σ P) (ht : StrictMono τ)
    (S : Finset (Fin N)) (p : LandscapeDomain)
    (hs : p.val 2 ∈ range τ) (hu : p.val 3 ∈ range τ)
    (hc : ∀ i : Fin N, p.val 2 ≤ τ i.castSucc → τ i.succ ≤ p.val 3 → i ∈ S) :
    ∃ F : (S → SheetField) → ℝ, Measurable F ∧
      ∀ᵐ g ∂P.toMeasure, F (fun i => continuumAdjacentFields g τ ht i) = g p := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hu
  have hij : i < j := ht.lt_iff_lt.mp (by rw [hi,hj]; exact p.property)
  let e (k : Fin (j.val-i.val-1+1)) : Fin N := ⟨i.val+k.val,by omega⟩
  have he (k) : e k ∈ S := hc (e k)
    (by rw [← hi]; apply ht.monotone; change i.val ≤ i.val+k.val; omega)
    (by rw [← hj]; apply ht.monotone; change i.val+k.val+1 ≤ j.val; omega)
  let R := fun w : S → SheetField => fun k => w ⟨e k,he k⟩
  refine ⟨fun w => continuumFiniteReconstruction (p.val 0) (p.val 1) (R w),
    (measurable_continuumFiniteReconstruction _ _).comp
      (Measurable.of_eval fun k => measurable_pi_apply (⟨e k,he k⟩ : S)),?_⟩
  filter_upwards [hp.2.2] with g hg
  change continuumFiniteReconstruction _ _
    (continuumGridBlockFields i j hij (continuumAdjacentFields g τ ht)) = g p
  rw [continuumGridBlockReconstruction_eq_path g hg τ ht]
  congr 1
  apply Subtype.ext
  simp only [continuumMetricPoint,hi,hj]
  funext k
  fin_cases k <;> simp

end
end StationaryHorizon
