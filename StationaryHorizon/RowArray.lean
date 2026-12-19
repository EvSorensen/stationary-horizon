import StationaryHorizon.RowError
import PathLaws.LastPassage.HeadlineBrownianEnvironment
import Mathlib.Probability.Independence.InfinitePi

open PathLaws MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

local notation "Path" => C(ℝ, ℝ)

/-- Independent rows of independent input paths. Column zero is the
initial path for each row of the central field. -/
abbrev RowArray := ℤ → ℕ → Path

def arrayColumn (i : ℕ) (ω : RowArray) : RowEnvironment := fun j => ω j i

abbrev rowLaw (μ : Measure Path) := Measure.infinitePi (fun _ : ℤ => μ)
abbrev arrayLaw (μ : Measure Path) :=
  Measure.infinitePi (fun _ : ℤ => Measure.infinitePi (fun _ : ℕ => μ))

theorem standard_row_exists : ∃ μ : Measure Path, IsProbabilityMeasure μ ∧
    IsTwoSidedBrownianReal id μ := by
  obtain ⟨μ,⟨hp,hb⟩,_⟩ := existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  exact ⟨μ,hp,(isTwoSidedBrownianReal_iff_drift_one_zero_provider μ id).mpr
    (by simpa [is_two_sided_brownian_with_drift,linearDriftPath] using hb.2)⟩

variable {μ : Measure Path} [IsProbabilityMeasure μ]

theorem rowLaw_brownian (hb : IsTwoSidedBrownianReal id μ) (j : ℤ) :
    IsTwoSidedBrownianReal (readRows j) (rowLaw μ) := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℤ => μ) j
  exact hb.of_identDistrib ⟨aemeasurable_id,h.measurable.aemeasurable,
    Measure.map_id.trans h.map_eq.symm⟩

theorem rowLaw_independent : iIndepFun readRows (rowLaw μ) :=
  iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)

theorem array_row_map {f : ℤ → (ℕ → Path) → Path}
    (hf : ∀ j, MeasurePreserving (f j) (Measure.infinitePi (fun _ : ℕ => μ)) μ) :
    MeasurePreserving (fun ω : RowArray => fun j => f j (ω j)) (arrayLaw μ) (rowLaw μ) := by
  refine ⟨Measurable.of_eval fun j => (hf j).measurable.comp (measurable_pi_apply j),?_⟩
  unfold arrayLaw rowLaw
  rw [Measure.infinitePi_map_pi _ (fun j => (hf j).measurable)]
  exact congrArg Measure.infinitePi (funext fun j => (hf j).map_eq)

theorem arrayColumn_preserving (i : ℕ) :
    MeasurePreserving (arrayColumn i) (arrayLaw μ) (rowLaw μ) :=
  array_row_map (f := fun _ w => w i)
    (fun _ => measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i)

/-- Reindex the product first by individual cells, then by the selected
columns. The first column is reserved for the central field. -/
theorem arrayColumn_independent (k : ℕ) :
    iIndepFun (fun i : Fin k => arrayColumn (i.val+1)) (arrayLaw μ) := by
  let swap (p : Fin k × ℤ) : ℤ × ℕ := (p.2,p.1.val+1)
  have hs : Function.Injective swap := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    simp [swap] at h
    exact Prod.ext (Fin.ext h.2) h.1
  let flat : RowArray → ℤ × ℕ → Path := (MeasurableEquiv.curry ℤ ℕ Path).symm
  let pick := fun (w : ℤ × ℕ → Path) (p : Fin k × ℤ) => w (swap p)
  let group : (Fin k × ℤ → Path) → (Fin k → RowEnvironment) := MeasurableEquiv.curry (Fin k) ℤ Path
  have hf : MeasurePreserving flat (arrayLaw μ) (Measure.infinitePi (fun _ => μ)) :=
    ⟨(MeasurableEquiv.curry ℤ ℕ Path).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ : ℤ => fun _ : ℕ => μ)⟩
  have hp : MeasurePreserving pick (Measure.infinitePi (fun _ => μ))
      (Measure.infinitePi (fun _ => μ)) :=
    ⟨Measurable.of_eval fun p => measurable_pi_apply (swap p),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ × ℕ => μ) hs⟩
  have hg : MeasurePreserving group (Measure.infinitePi (fun _ => μ))
      (Measure.infinitePi (fun _ => rowLaw μ)) :=
    ⟨(MeasurableEquiv.curry (Fin k) ℤ Path).measurable,
      Measure.infinitePi_map_curry (fun _ : Fin k => fun _ : ℤ => μ)⟩
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i : Fin k => (arrayColumn_preserving (μ := μ) (i.val+1)).measurable)).mpr
  have hmap (i : ℕ) := (arrayColumn_preserving (μ := μ) i).map_eq
  simp only [hmap]
  exact (hg.comp (hp.comp hf)).map_eq

end
end StationaryHorizon
