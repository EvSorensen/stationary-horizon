import StationaryHorizon.SweepLaw
import StationaryHorizon.ProfileScaling

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {v a b : ℝ} {μ ν : Measure PinnedPath}

theorem brownian_reverse_measure
    (h : is_two_sided_brownian_with_drift Subtype.val μ v a) :
    is_two_sided_brownian_with_drift Subtype.val (μ.map reversePath) v (-a) :=
  (KPZHorizon.brownian_map_iff μ reversePath measurable_reversePath Subtype.val
    measurable_subtype_coe v (-a)).mpr (reverse_brownian (B := id) h)

theorem brownian_pair [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hab : a < b)
    (hμ : is_two_sided_brownian_with_drift Subtype.val μ v a)
    (hν : is_two_sided_brownian_with_drift Subtype.val ν v b) :
    MeasurePreserving queue (μ.prod ν) (μ.prod ν) ∧
      ∀ᵐ p ∂μ.prod ν, Reversible p.1 p.2 := by
  have h₁ : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  have h := brownian_burke (B := Prod.fst) (Z := Prod.snd) hab
    ((KPZHorizon.brownian_map_iff (μ.prod ν) Prod.fst measurable_fst Subtype.val
      measurable_subtype_coe v a).mp (by rw [h₁.map_eq]; exact hμ))
    ((KPZHorizon.brownian_map_iff (μ.prod ν) Prod.snd measurable_snd Subtype.val
      measurable_subtype_coe v b).mp (by rw [h₂.map_eq]; exact hν)) hi
  have hp : MeasurePreserving queue (μ.prod ν) (μ.prod ν) := by
    simpa only [h₁.map_eq,h₂.map_eq] using h.preserving hi
  have hr : ∀ᵐ p ∂μ.prod ν, queue_domain (reversePath p.2) (reversePath p.1) := by
    have hu : MeasurePreserving reversePath μ (μ.map reversePath) := ⟨measurable_reversePath,rfl⟩
    have hv : MeasurePreserving reversePath ν (ν.map reversePath) := ⟨measurable_reversePath,rfl⟩
    have : IsProbabilityMeasure (μ.map reversePath) :=
      (Measure.isProbabilityMeasure_map_iff measurable_reversePath.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (ν.map reversePath) :=
      (Measure.isProbabilityMeasure_map_iff measurable_reversePath.aemeasurable).mpr inferInstance
    filter_upwards [(hu.comp h₁).quasiMeasurePreserving.ae (brownian_slope (brownian_reverse_measure hμ)),
      (hv.comp h₂).quasiMeasurePreserving.ae (brownian_slope (brownian_reverse_measure hν))]
      with p hB hZ
    exact (queue_slopes (B := reversePath p.2) (Z := reversePath p.1) hZ hB (neg_lt_neg hab)).1
  refine ⟨hp,?_⟩
  filter_upwards [h.domain,hr,hp.quasiMeasurePreserving.ae hr] with p h₀ h₁ h₂
  exact queue_inverse h₀ h₁ h₂

variable {n : ℕ}

theorem split_last (μ : Fin (n+1) → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun p : Lines (n+1) => (lastLine p,dropLast p))
      (Measure.pi μ) ((μ (Fin.last n)).prod (Measure.pi (fun i : Fin n => μ i.castSucc))) := by
  have hr (p : Fin (n+1) → PinnedPath) :
      (Fin.last n).removeNth p = fun i : Fin n => p i.castSucc :=
    funext fun i => congrArg p (Fin.succAbove_last_apply i)
  change MeasurePreserving (fun p : Fin (n+1) → PinnedPath =>
    (p (Fin.last n),fun i : Fin n => p i.castSucc)) _ _
  simpa only [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_symm_mk,hr,Fin.succAbove_last_apply] using
    measurePreserving_piFinSuccAbove μ (Fin.last n)

end
end StationaryHorizon
