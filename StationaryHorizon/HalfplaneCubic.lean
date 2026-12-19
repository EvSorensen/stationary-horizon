import StationaryHorizon.LineFinite

open Filter MeasureTheory Real

namespace StationaryHorizon

/-- Lemma C.5, for arbitrary couplings across N. The constants are
uniform in the target offset on the given compact set. Even the
threshold N for a fixed M can be chosen uniformly in this offset. -/
theorem halfplane_cubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → GridInput} {z : ℕ → ℝ}
    {t ρ C : ℝ} (hp : 0 < ρ) (hq : ρ < 1) (ht : 0 < t)
    (hl : ∀ᶠ N in atTop, MeasurePreserving (X N) P (gridInputLaw (z N)))
    (hz : ∀ᶠ N in atTop, |z N-ρ| ≤ C / (N:ℝ)^(1/3:ℝ))
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ M : ℝ, 0 < M →
      (∀ᶠ N in atTop, ∀ y ∈ K, P.real (X N ⁻¹' lineTail N ρ t y M) ≤ A*exp (-B*M^3)) ∧
      ∀ y ∈ K, limsup (fun N => P.real (X N ⁻¹' lineTail N ρ t y M)) atTop ≤
        A*exp (-B*M^3) := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  let D := 2*t * |C| + |R| + 1
  let L := 16*D / lineTheta ρ
  let B := lineDecay t ρ
  have hθ := lineTheta_pos hp hq
  have hB : 0 < B := div_pos (pow_pos (lineScale_pos ht hθ) _) (by norm_num)
  let A := 2 * exp (B*L^3)
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := div_pos (by positivity) hθ
  have hA : 2 ≤ A := le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by positivity))
  refine ⟨A,B,by linarith,hB,?_⟩
  intro M hM
  suffices he : ∀ᶠ N in atTop, ∀ y ∈ K,
      P.real (X N ⁻¹' lineTail N ρ t y M) ≤ A*exp (-B*M^3) by
    refine ⟨he,fun y hy => ?_⟩
    have hb : atTop.IsBoundedUnder (· ≥ ·) (fun N => P.real (X N ⁻¹' lineTail N ρ t y M)) :=
      ⟨0,eventually_map.mpr (.of_forall fun _ => measureReal_nonneg)⟩
    exact limsup_le_of_le hb.isCoboundedUnder_le (he.mono fun N hn => hn y hy)
  rcases le_total M L with hm|hm
  · have hu : 1 ≤ exp (B*L^3+ -B*M^3) := by
      rw [one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hm 3) hB.le]
    unfold A
    rw [mul_assoc,← exp_add]
    exact .of_forall fun N y _ => measureReal_le_one.trans (by linarith)
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl,hz,hr.eventually (eventually_ge_atTop 1),
    (hr.const_mul_atTop hp).eventually (eventually_ge_atTop (2 * |C|)),
    (hr.const_mul_atTop (sub_pos.mpr hq)).eventually (eventually_ge_atTop (2 * |C|)),
    (hr.const_mul_atTop (mul_pos ht hθ)).eventually (eventually_ge_atTop (2*(D+M))),
    (hr₂.const_mul_atTop hM).eventually (eventually_ge_atTop 4)] with N hl' hz' hr' ha hb hc hd
  intro y hy
  have hY : |y| ≤ |R| := by simpa only [Real.norm_eq_abs] using (hR y hy).trans (le_abs_self R)
  have hC := ((le_div_iff₀ (lt_of_lt_of_le one_pos hr')).mp hz').trans (le_abs_self C)
  have he : 16*D ≤ lineTheta ρ * M := by rw [mul_comm (lineTheta ρ)]; exact (div_le_iff₀ hθ).mp hm
  exact (line_finite hp hq ht (abs_nonneg C) hY hM he hl' hr' hC ha hb hc hd).trans
    (mul_le_mul_of_nonneg_right hA (exp_pos _).le)

end StationaryHorizon
