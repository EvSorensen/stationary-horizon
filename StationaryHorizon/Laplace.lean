module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Zero-temperature limit on a half-line. The upper bound uses the integral at
inverse temperature one to absorb the infinite volume. For the lower bound
a one-sided neighborhood suffices even if the peak is at the endpoint. -/

open MeasureTheory Set Filter
open scoped Topology

namespace StationaryHorizon

private theorem affine_log_limit (m c : ℝ) :
    Tendsto (fun b : ℝ => b⁻¹ * (b * m + c)) atTop (𝓝 m) := by
  have h : Tendsto (fun b : ℝ => m + b⁻¹ * c) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const c)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [mul_add, inv_mul_cancel_left₀ hb.ne']

/-- Laplace principle with exactly the integrability and positivity supplied by
the positive-temperature queue domain. No uniform tail estimate is needed. -/
theorem laplace_Iic {f : ℝ → ℝ} {y : ℝ} (hf : Continuous f)
    (hb : BddAbove (f '' Iic y))
    (hi : ∀ b : ℝ, 0 < b → IntegrableOn (fun x => Real.exp (b * f x)) (Iic y) ∧
      0 < ∫ x in Iic y, Real.exp (b * f x)) :
    Tendsto (fun b : ℝ => b⁻¹ * Real.log (∫ x in Iic y, Real.exp (b * f x)))
      atTop (𝓝 (sSup (f '' Iic y))) := by
  let m := sSup (f '' Iic y)
  have hn : (f '' Iic y).Nonempty := ⟨f y, y, mem_Iic.mpr le_rfl, rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hac, hcm⟩ := exists_between ha
    obtain ⟨_, ⟨z, hz, rfl⟩, hcz⟩ := exists_lt_of_lt_csSup hn hcm
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hf.continuousAt.preimage_mem_nhds (lt_mem_nhds hcz)) (exists_lt z)
    have hinc : Ioc l z ⊆ Iic y := fun _ hx => hx.2.trans hz
    filter_upwards [(affine_log_limit c (Real.log (z - l))).eventually
      (lt_mem_nhds hac), eventually_gt_atTop (0 : ℝ)] with b hlow hpos
    have hI := (hi b hpos).1
    have hle : (z - l) * Real.exp (b * c) ≤ ∫ x in Iic y, Real.exp (b * f x) := by
      calc
        _ = ∫ _ in Ioc l z, Real.exp (b * c) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hl.le, smul_eq_mul]
        _ ≤ ∫ x in Ioc l z, Real.exp (b * f x) := by
          apply setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne))
            (hI.mono_set hinc) measurableSet_Ioc
          exact fun x hx => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_of_lt (show c < f x from hsub hx)) hpos.le)
        _ ≤ _ := setIntegral_mono_set hI (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hx => hinc hx)
    have hlog := Real.log_le_log (mul_pos (sub_pos.mpr hl) (Real.exp_pos _)) hle
    rw [Real.log_mul (sub_pos.mpr hl).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm] at hlog
    exact lt_of_lt_of_le hlow (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hpos.le))
  · intro a ha
    let Z := ∫ x in Iic y, Real.exp (1 * f x)
    have hZ : 0 < Z := (hi 1 one_pos).2
    filter_upwards [(affine_log_limit m (Real.log Z - m)).eventually
      (gt_mem_nhds ha), eventually_ge_atTop (1 : ℝ)] with b hhigh h1
    have hpos := one_pos.trans_le h1
    have hle : (∫ x in Iic y, Real.exp (b * f x)) ≤ Real.exp ((b - 1) * m) * Z := by
      unfold Z
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hi b hpos).1 ((hi 1 one_pos).1.const_mul _) measurableSet_Iic
      intro x hx
      rw [← Real.exp_add, Real.exp_le_exp]
      have hx' : f x ≤ m := le_csSup hb ⟨x, hx, rfl⟩
      linarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h1)]
    have hlog := Real.log_le_log (hi b hpos).2 hle
    rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
    apply lt_of_le_of_lt _ hhigh
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
    linarith

end StationaryHorizon

