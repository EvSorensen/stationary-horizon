import StationaryHorizon.Consistency
import StationaryHorizon.FamilyOrder
import StationaryHorizon.TimeSlice
import PathLaws.Frozen.Extension.ExistsUniqueProjectiveLimitProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Projective

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable (ν : ℝ → Measure PinnedPath) [∀ x, IsProbabilityMeasure (ν x)]

def sortedDirections (F : Finset ℝ) : Fin F.card ≃o F := F.orderIsoOfFin rfl

def unsortPaths (F : Finset ℝ) (p : Fin F.card → PinnedPath) (x : F) :=
  p ((sortedDirections F).symm x)

def finiteHorizonLaw (F : Finset ℝ) : Measure (F → PinnedPath) :=
  (profileLaw (fun i => ν (sortedDirections F i))).map (unsortPaths F)

theorem measurable_unsortPaths (F : Finset ℝ) : Measurable (unsortPaths F) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

instance (F : Finset ℝ) : IsProbabilityMeasure (finiteHorizonLaw ν F) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_unsortPaths F).aemeasurable).mpr inferInstance

variable (hb : ∀ x, is_two_sided_brownian_with_drift Subtype.val (ν x) 2 (2*x))
include hb

theorem finiteHorizonLaw_projection {F : Finset ℝ} {n : ℕ}
    {a : Fin n → F} (ha : StrictMono a) :
    MeasurePreserving (fun p : F → PinnedPath => fun i => p (a i)) (finiteHorizonLaw ν F)
      (profileLaw (fun i => ν (a i))) := by
  let e := sortedDirections F
  have he : StrictMono (fun i => (e i).val) := fun _ _ h => e.strictMono h
  have hp := profile_consistency he (fun i => hb (e i)) (e.symm.strictMono.comp ha)
  have hm : Measurable (fun p : F → PinnedPath => fun i => p (a i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (a i)
  refine ⟨hm, ?_⟩
  rw [finiteHorizonLaw, Measure.map_map hm (measurable_unsortPaths F)]
  have h := hp.map_eq
  simp only [Function.comp_apply, OrderIso.apply_symm_apply] at h
  exact h

theorem horizon_projective : IsProjectiveMeasureFamily (α := fun _ : ℝ => PinnedPath)
    (finiteHorizonLaw ν) := by
  intro I J hJI
  let f (j : J) : I := ⟨j.val, hJI j.property⟩
  have hf : StrictMono f := fun _ _ h => h
  have hp := finiteHorizonLaw_projection ν hb (hf.comp (sortedDirections J).strictMono)
  have hm := measurable_unsortPaths J
  have he : Finset.restrict₂ (π := fun _ : ℝ => PinnedPath) hJI =
      unsortPaths J ∘ (fun p : I → PinnedPath => fun i => p (f (sortedDirections J i))) := by
    funext p j
    simp only [Function.comp_apply, unsortPaths, OrderIso.apply_symm_apply]
    rfl
  rw [he]
  have hs : MeasurePreserving (unsortPaths J)
      (profileLaw (fun i => ν (sortedDirections J i))) (finiteHorizonLaw ν J) := ⟨hm,rfl⟩
  exact (hs.comp hp).map_eq.symm

theorem horizonLaws_of_projective {P : Measure (ℝ → PinnedPath)}
    (hP : IsProjectiveLimit (α := fun _ : ℝ => PinnedPath) P (finiteHorizonLaw ν)) :
    HorizonLaws P (fun p => p) := by
  classical
  intro n a ha
  let F := Finset.univ.image a
  let f (i : Fin n) : F := ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : StrictMono f := fun _ _ h => ha h
  have hF : MeasurePreserving (fun p : ℝ → PinnedPath => fun i : F => p i.val)
      P (finiteHorizonLaw ν F) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply i.val, hP F⟩
  exact ⟨fun i => ν (a i), fun _ => inferInstance, fun i => hb (a i),
    ((finiteHorizonLaw_projection ν hb hf).comp hF).hasLaw⟩

end

/-- The consistent Brownian queue laws define a process on the coordinate
space. Regularization in the direction variable is a separate step. -/
theorem horizon_process_exists :
    ∃ P : Measure (ℝ → PinnedPath), IsProbabilityMeasure P ∧ HorizonLaws P id := by
  choose ν hp hb using variance_two_law
  let _ (x : ℝ) : IsProbabilityMeasure (ν x) := hp x
  obtain ⟨P, ⟨hP, hlim⟩, _⟩ := existsUnique_projective_limit_probability_measure
    ℝ (fun _ => PinnedPath) (finiteHorizonLaw ν) (horizon_projective ν hb)
  exact ⟨P, hP, horizonLaws_of_projective ν hb hlim⟩

theorem HorizonLaws.marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G) (x : ℝ) :
    ∃ ν : Measure PinnedPath, IsProbabilityMeasure ν ∧
      is_two_sided_brownian_with_drift Subtype.val ν 2 (2*x) ∧
      HasLaw (fun ω => G ω x) ν P := by
  obtain ⟨μ, hp, hb, hl⟩ := h 1 (fun _ => x) (by intro i j hij; omega)
  let _ (i : Fin 1) : IsProbabilityMeasure (μ i) := hp i
  have hm : Measurable (fun p : Fin 1 → PinnedPath => p 0) := measurable_pi_apply 0
  have he : MeasurePreserving (fun p : Fin 1 → PinnedPath => p 0) (profileLaw μ) (μ 0) := by
    refine ⟨hm, ?_⟩
    rw [profileLaw, Measure.map_map hm (measurable_horizon 1)]
    exact (measurePreserving_eval μ 0).map_eq
  exact ⟨μ 0, hp 0, hb 0, he.hasLaw.comp hl⟩

end StationaryHorizon
