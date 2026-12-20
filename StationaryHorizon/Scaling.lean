module

public import StationaryHorizon.Transfer
public import StationaryHorizon.Cut
public import Mathlib.Basic.Real.Pointwise

@[expose] public section

/-! Positive vertical rescaling of the joint Burke property. The parameter
multiplying heights is the standard deviation, not the variance rate. -/

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B Z : Ω → PinnedPath}

/-- Both conclusions of dissertation Theorem 2.2.2, with the domain
condition recorded so that the continuous-path law has its literal meaning. -/
structure Burke (P : Measure Ω) (B Z : Ω → PinnedPath) : Prop where
  domain : ∀ᵐ ω ∂P, queue_domain (B ω) (Z ω)
  law : IdentDistrib (fun ω => outputPath (B ω) (Z ω)) (fun ω => pairPath (B ω, Z ω)) P P
  cut : ∀ y : ℝ, IndepFun
    (fun ω (x : Set.Iic y) => (increment (departure (Z ω) (B ω)) x y,
      increment (residual (Z ω) (B ω)) x y))
    (fun ω (t : Set.Ici y) => workload (Z ω) (B ω) t) P

def scale (c : ℝ) (p : PinnedPath) : PinnedPath :=
  ⟨c • p.1, by simp [p.2]⟩

@[simp] theorem scale_apply (c : ℝ) (p : PinnedPath) (t : ℝ) : scale c p t = c * p t := rfl

theorem measurable_scale (c : ℝ) : Measurable (scale c) := by
  change Measurable (fun p : PinnedPath => (⟨c • p.1, _⟩ : PinnedPath))
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.mul ((ContinuousMap.measurable_eval t).comp measurable_subtype_coe)

variable {c : ℝ} {b z : PinnedPath}

theorem scale_domain (hc : 0 < c) (h : queue_domain b z) :
    queue_domain (scale c b) (scale c z) := by
  obtain ⟨a, ha, ht⟩ := EReal.exists_between_coe_real h
  have hpos : 0 < a := EReal.coe_lt_coe_iff.mp ha
  refine (EReal.coe_lt_coe_iff.mpr (mul_pos hc hpos)).trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [eventually_lt_of_lt_liminf ht] with x hx
  have hx' : a < (z x - b x) / x := EReal.coe_lt_coe_iff.mp hx
  apply EReal.coe_le_coe_iff.mpr
  simp only [scale_apply, ← mul_sub, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx'.le hc.le

theorem scale_workload (hc : 0 < c) (z b : PinnedPath) (y : ℝ) :
    workload (scale c z) (scale c b) y = c * workload z b y := by
  have he : (fun x => increment (scale c b) x y - increment (scale c z) x y) =
      (fun t => c * t) ∘ (fun x => increment b x y - increment z x y) := by
    funext x
    simp only [Function.comp_apply, increment, scale_apply, mul_sub]
  unfold workload
  rw [he, Set.image_comp]
  exact Real.sSup_smul_of_nonneg hc.le _

theorem scale_departure (hc : 0 < c) (z b : PinnedPath) (y : ℝ) :
    departure (scale c z) (scale c b) y = c * departure z b y := by
  simp only [departure, scale_workload hc, scale_apply, mul_sub, mul_add]

theorem scale_residual (hc : 0 < c) (z b : PinnedPath) (y : ℝ) :
    residual (scale c z) (scale c b) y = c * residual z b y := by
  simp only [residual, scale_workload hc, scale_apply, mul_sub, mul_add]

theorem Burke.scale_by (h : Burke P B Z) (hc : 0 < c) :
    Burke P (scale c ∘ B) (scale c ∘ Z) := by
  refine ⟨h.domain.mono fun _ hd => scale_domain hc hd, ?_, ?_⟩
  · have hm : Measurable (fun p : C(ℝ, ℝ × ℝ) => c • p) :=
      ContinuousMap.measurable_iff_eval.mpr fun t =>
        ((measurable_const.mul (ContinuousMap.measurable_eval t).fst).prodMk
          (measurable_const.mul (ContinuousMap.measurable_eval t).snd))
    have hl := h.law.comp hm
    refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm.trans hl
    filter_upwards [h.domain] with ω hd
    ext t <;> simp only [Function.comp_apply, ContinuousMap.smul_apply,
      outputPath_apply hd, outputPath_apply (scale_domain hc hd), Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, scale_departure hc, scale_residual hc]
  · intro y
    have hf : Measurable (fun p : Set.Iic y → ℝ × ℝ => fun x => (c * (p x).1, c * (p x).2)) :=
      Measurable.of_eval fun x => (measurable_const.mul (measurable_pi_apply x).fst).prodMk
        (measurable_const.mul (measurable_pi_apply x).snd)
    have hg : Measurable (fun p : Set.Ici y → ℝ => fun t => c * p t) :=
      Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply t)
    simpa only [Function.comp_def, increment, scale_departure hc, scale_residual hc,
      scale_workload hc, mul_sub] using (h.cut y).comp hf hg

end
end StationaryHorizon

