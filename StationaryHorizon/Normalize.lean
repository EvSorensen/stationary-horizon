module

public import StationaryHorizon.Scaling
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B Z : Ω → PinnedPath} {d a b : ℝ}

/-- In KPZ the variance rate is d. Divide both the path and its drift by √d. -/
theorem brownian_unit_variance
    (h : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P d a) :
    is_two_sided_brownian_with_drift
      (fun ω => (scale (Real.sqrt d)⁻¹ (B ω)).1) P 1 ((Real.sqrt d)⁻¹ * a) := by
  refine ⟨one_pos, ?_⟩
  rw [Real.sqrt_one, inv_one]
  simp only [one_smul]
  convert h.2 using 1
  funext ω
  ext x
  change (Real.sqrt d)⁻¹ * B ω x - (Real.sqrt d)⁻¹ * a * x =
    (Real.sqrt d)⁻¹ * (B ω x - a * x)
  ring

omit [MeasurableSpace Ω] in
theorem scale_unscale (hd : 0 < d) (B : Ω → PinnedPath) :
    scale (Real.sqrt d) ∘ (scale (Real.sqrt d)⁻¹ ∘ B) = B := by
  funext ω
  apply Subtype.ext
  ext x
  exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hd).ne' (B ω x)

/-- The unit variance Burke theorem suffices for every variance rate. -/
theorem burke_of_unit
    (unit : ∀ (a b : ℝ), a < b → ∀ B Z : Ω → PinnedPath,
      is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a →
      is_two_sided_brownian_with_drift (fun ω => (Z ω).1) P 1 b →
      IndepFun B Z P → Burke P B Z)
    (hab : a < b)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P d a)
    (hZ : is_two_sided_brownian_with_drift (fun ω => (Z ω).1) P d b)
    (hi : IndepFun B Z P) : Burke P B Z := by
  have hp := Real.sqrt_pos.mpr hB.1
  have hm := measurable_scale (Real.sqrt d)⁻¹
  have h := unit _ _ (mul_lt_mul_of_pos_left hab (inv_pos.mpr hp))
    (scale (Real.sqrt d)⁻¹ ∘ B) (scale (Real.sqrt d)⁻¹ ∘ Z)
    (brownian_unit_variance hB) (brownian_unit_variance hZ) (hi.comp hm hm)
  simpa only [scale_unscale hB.1] using h.scale_by hp

end StationaryHorizon

