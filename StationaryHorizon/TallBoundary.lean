import StationaryHorizon.GridRegion

open MeasureTheory ProbabilityTheory Set Real

namespace StationaryHorizon

noncomputable section

def gridBox {X : Type*} (m : ℕ) (A : Set X) : Set (ℕ → X) :=
  Set.pi (↑(Finset.range m)) (fun _ => A)

theorem grid_box_measurable {X : Type*} [MeasurableSpace X] (m : ℕ) {A : Set X}
    (ha : MeasurableSet A) : MeasurableSet (gridBox m A) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => ha

theorem grid_box_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (m : ℕ) {A : Set X} (ha : MeasurableSet A) :
    iidGrid ℕ μ (gridBox m A) = (μ A)^m := by
  unfold iidGrid gridBox
  rw [Measure.infinitePi_pi _ (fun _ _ => ha)]
  simp

theorem exp_grid_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (exp (-(r*t))) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,expMeasure_Iic hr,
    ite_eq_left ht,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))),
    sub_sub_cancel]

theorem grid_small_weight {r : ℝ} (hr : 1/2 ≤ r) :
    ENNReal.ofReal (exp (-1)) ≤ expMeasure r (Icc 0 4) := by
  have he : Icc (0 : ℝ) 4 =ᵐ[expMeasure r] Iic 4 := by
    have ha : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
      rw [ae_iff]
      simpa only [not_le,Iio_def] using expMeasure_Iio_zero r
    filter_upwards [ha] with x hx
    simp [hx]
  rw [measure_congr he,expMeasure_Iic (by linarith),ite_eq_left (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have h₂ : exp (-(r*4)) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
  linarith

def tallBoundary (n m : ℕ) : Set GridRegion :=
  gridBox n (Ioi (4*((n:ℝ)+m)) ×ˢ gridBox m (Icc (0:ℝ) 4)) ×ˢ gridBox m (Icc 0 4)

theorem tall_boundary_mass (n m : ℕ) :
    ENNReal.ofReal (exp (-(2*(n:ℝ)^2 + (3*n+1)*m))) ≤ regionLaw (1/2) (tallBoundary n m) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have := isProbabilityMeasure_expMeasure hp
  have hs := grid_box_measurable m (measurableSet_Icc (a := (0:ℝ)) (b := 4))
  unfold regionLaw tallBoundary
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,Measure.prod_prod,
    grid_box_mass _ _ (measurableSet_Ioi.prod hs),Measure.prod_prod,
    exp_grid_tail hp (by positivity),grid_box_mass _ _ measurableSet_Icc,
    grid_box_mass _ _ measurableSet_Icc]
  apply le_trans _ (mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' (grid_small_weight (show (1:ℝ)/2 ≤ 1 by norm_num)) m)) n)
      (pow_le_pow_left' (grid_small_weight (le_refl ((1:ℝ)/2))) m))
  simp only [← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← Real.exp_nat_mul,← Real.exp_add]
  apply le_of_eq
  congr 2
  ring

end

end StationaryHorizon
