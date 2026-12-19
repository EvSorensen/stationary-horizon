import StationaryHorizon.GridExpectation
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace StationaryHorizon

private theorem sublinear_step {A : ℝ} {E : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : ∀ n, c + E n ≤ E (n+1))
    (hu : ∀ n, E n ≤ ENNReal.ofReal (A * Real.sqrt n)) : c = 0 := by
  have hl (n : ℕ) : n * c ≤ E n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (add_le_add_right ih c).trans (hs n)
  by_contra h
  have hc : c ≠ ⊤ := by
    have h' := (hl 1).trans (hu 1)
    simpa only [Nat.cast_one,one_mul] using (lt_of_le_of_lt h' ENNReal.ofReal_lt_top).ne
  have hp := ENNReal.toReal_pos h hc
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (A/c.toReal))
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hm
  have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp h₁) h₀
  have he := (hl (m^2)).trans (hu (m^2))
  rw [Nat.cast_pow,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg m)] at he
  have hlt' : A*m < (m:ℝ)^2*c.toReal := by linarith
  have hh := ENNReal.ofReal_lt_ofReal_iff (p := A*m) (show 0 < (m:ℝ)^2*c.toReal by positivity)
  have hcontra := hh.mpr hlt'
  rw [ENNReal.ofReal_mul (sq_nonneg (m:ℝ)), ENNReal.ofReal_pow (Nat.cast_nonneg m),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hc] at hcontra
  exact hcontra.not_ge he

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : ℕ → Ω → ℝ≥0∞} {A : ℝ}

/-- If trimming a unit interval gives the previous expectation and the
total grows sublinearly, a positive contribution cannot persist at every
length on an event of positive probability. -/
theorem no_persistent_gain (hy : ∀ n, Measurable (Y n)) (hz : ∀ n, Measurable (Z n))
    (hm : ∀ n, Z n ≤ᵐ[P] Y (n+1))
    (he : ∀ n, (∫⁻ ω, Z n ω ∂P) = ∫⁻ ω, Y n ω ∂P)
    (hu : ∀ n, (∫⁻ ω, Y n ω ∂P) ≤ ENNReal.ofReal (A * Real.sqrt n)) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ¬ ∀ n, Z n ω + ENNReal.ofReal δ ≤ Y (n+1) ω := by
  have aux (δ : ℝ) (hδ : 0 < δ) :
      ∀ᵐ ω ∂P, ¬ ∀ n, Z n ω + ENNReal.ofReal δ ≤ Y (n+1) ω := by
    let S : Set Ω := {ω | ∀ n, Z n ω + ENNReal.ofReal δ ≤ Y (n+1) ω}
    have hs : MeasurableSet S := by
      simp only [S,Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_le ((hz n).add measurable_const) (hy _)
    let F := S.indicator (fun _ => ENNReal.ofReal δ)
    have hf : Measurable F := measurable_const.indicator hs
    have hzero : (∫⁻ ω, F ω ∂P) = 0 := by
      refine sublinear_step (E := fun n => ∫⁻ ω, Y n ω ∂P) ?_ hu
      intro n
      rw [← he n, ← lintegral_add_left hf]
      apply lintegral_mono_ae
      filter_upwards [hm n] with ω hω
      by_cases hw : ω ∈ S
      · rw [show F ω = ENNReal.ofReal δ from indicator_of_mem hw _,add_comm]
        exact hw n
      · rw [show F ω = 0 from indicator_of_notMem hw _,zero_add]
        exact hω
    filter_upwards [(lintegral_eq_zero_iff hf).mp hzero] with ω hω
    intro hw
    have hh : F ω = ENNReal.ofReal δ := indicator_of_mem (show ω ∈ S from hw) _
    exact (ENNReal.ofReal_pos.mpr hδ).ne' (hh.symm.trans hω)
  filter_upwards [ae_all_iff.mpr fun m : ℕ => aux (1/((m:ℝ)+1)) (by positivity)] with ω hω
  intro δ hδ h
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  exact hω m fun n => (add_le_add_right (ENNReal.ofReal_le_ofReal hm.le) _).trans (h n)

end StationaryHorizon
