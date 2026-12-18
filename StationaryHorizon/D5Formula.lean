import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Real Set

namespace StationaryHorizon

noncomputable section

def standardNormalCDF (u : ℝ) := (gaussianReal 0 1).real (Iic u)

/-- The expression on page 64, with the final exponential denominator
exposed so the printed and corrected statements can be compared. -/
def incrementCDFExpr (x ξ z D : ℝ) :=
  standardNormalCDF ((z-4*ξ*x) / (2*√(2*x))) +
    exp (ξ*z) * ((1+ξ*z+4*ξ^2*x) * standardNormalCDF (-(z+4*ξ*x) / (2*√(2*x))) -
      2*ξ*√(x/π) * exp (-((z+4*ξ*x)^2) / D))

def printedIncrementCDF (x ξ z : ℝ) := incrementCDFExpr x ξ z (8*√x)

def correctedIncrementCDF (x ξ z : ℝ) := incrementCDFExpr x ξ z (16*x)

/-- Seppäläinen–Sorensen (3.14), or Sorensen Theorem 2.4.1 with t = σ²d. -/
def incrementFormula (t ξ z : ℝ) :=
  standardNormalCDF ((z-ξ*t) / √(2*t)) +
    exp (ξ*z) * ((1+ξ*z+ξ^2*t) * standardNormalCDF (-(z+ξ*t) / √(2*t)) -
      ξ*√(t/π) * exp (-((z+ξ*t)^2) / (4*t)))

/-- The change of variables from Seppäläinen–Sorensen (3.14),
with time 4x and drift ξ. This is an algebraic identity only. -/
theorem correctedIncrementCDF_eq (x ξ z : ℝ) :
    correctedIncrementCDF x ξ z = incrementFormula (4*x) ξ z := by
  unfold incrementFormula
  have hs : √(4:ℝ) = 2 := by norm_num
  rw [correctedIncrementCDF, incrementCDFExpr, show 2*(4*x) = 4*(2*x) by ring,
    show 4*x/π = 4*(x/π) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), hs]
  ring_nf

/-- The dissertation uses diffusivity √2 on the interval [-x,x]. -/
theorem correctedIncrementCDF_dissertation (x ξ z : ℝ) :
    correctedIncrementCDF x ξ z = incrementFormula ((√2)^2 * (2*x)) ξ z := by
  rw [correctedIncrementCDF_eq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show 2 * (2*x) = 4*x by ring]

theorem standardNormalCDF_bound {u : ℝ} (hu : u ≤ 0) :
    standardNormalCDF u ≤ exp (-(u^2)/2) := by
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) u hu
    (integrable_exp_mul_gaussianReal u)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  refine h.trans_eq ?_
  congr 1
  norm_num
  ring

/-- The printed CDF in Theorem D.5(iv) is negative at admissible
parameters. No numerical approximation to the normal CDF is needed. -/
theorem printedIncrementCDF_negative : printedIncrementCDF (1/16) 16 0 < 0 := by
  let u : ℝ := -4 / (2*√(1/8))
  have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hu' : u^2 = 32 := by
    unfold u
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/8)]
    norm_num
  have htail := standardNormalCDF_bound hu
  rw [hu', show -(32:ℝ)/2 = -16 by norm_num] at htail
  have hx : √((1:ℝ)/16) = 1/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/16 by norm_num),
      Real.sqrt_nonneg ((1:ℝ)/16)]
  have he : printedIncrementCDF (1/16) 16 0 =
      66 * standardNormalCDF u - 32 * √((1/16)/π) * exp (-8) := by
    unfold printedIncrementCDF incrementCDFExpr u
    rw [hx]
    norm_num
    ring
  have hs : (1:ℝ)/8 < √((1/16)/π) := by
    have hh : (1:ℝ)/64 < (1/16)/π := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (1/16)/π by positivity),
      Real.sqrt_nonneg ((1/16)/π)]
  have hexp : (25:ℝ) ≤ exp 8 := by
    rw [show (8:ℝ) = 4+4 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 4]
  have he' : 25 * exp (-16) ≤ exp (-8) := by
    have hh := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-16)).le
    rwa [← Real.exp_add, show (8:ℝ)+ -16 = -8 by norm_num] at hh
  rw [he]
  linarith only [htail, he', mul_lt_mul_of_pos_right hs (Real.exp_pos (-8)), Real.exp_pos (-16)]

theorem printedIncrementCDF_not_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) : P.real A ≠ printedIncrementCDF (1/16) 16 0 :=
  ne_of_gt (lt_of_lt_of_le printedIncrementCDF_negative measureReal_nonneg)

end
end StationaryHorizon
