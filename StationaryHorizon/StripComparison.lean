import StationaryHorizon.ScaledRows

open Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

theorem rowScale_tendsto : Tendsto rowScale atTop (𝓝 0) := by
  change Tendsto (fun n : ℝ => 2 * n ^ (-(1:ℝ)/3)) atTop (𝓝 0)
  simpa only [neg_div, mul_zero] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul 2

theorem rowScale_wide : ∀ᶠ n : ℝ in atTop, 8 ≤ n*rowScale n := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).eventually (eventually_ge_atTop 4)]
    with n hn h
  have he : n*rowScale n = 2*n^((2:ℝ)/3) := by
    unfold rowScale
    rw [show (2:ℝ)/3 = 1 + -1/3 by norm_num, Real.rpow_add hn, Real.rpow_one]
    ring
  rw [he]
  linarith

/-- The copies may use different Brownian samples at every scale.
It suffices to share increments on the moving strips. -/
theorem scaledRows_comparison {W V : ℕ → RowEnvironment} {N : ℕ → ℝ} {c : ℝ}
    (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, StripAgreement (W i) (V i) (N i) (rowScale (N i)) c) :
    ExcursionComparison (fun i => scaledRows (W i) (N i)) (fun i => scaledRows (V i) (N i)) c := by
  intro x s y t hx hy _ ht
  have hclock (s x : ℝ) : Tendsto (fun i => s+rowScale (N i)*x) atTop (𝓝 s) := by
    simpa using (((rowScale_tendsto.comp hN).mul_const x).const_add s)
  have hmesh : Tendsto (fun i => 1/N i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  filter_upwards [he, hN.eventually (eventually_gt_atTop (0:ℝ)), hN.eventually rowScale_wide,
    (hclock s x).eventually_lt (hclock t y) ht,
    hmesh.eventually (ge_mem_nhds (show (0:ℝ) < (t-s)/32 by linarith))]
    with i hi hn hw hp hδ
  intro hne
  have hσ : 0 < rowScale (N i) := by unfold rowScale; positivity
  let F (B : RowEnvironment) := rowLPP B ⌊s*N i⌋ (s+rowScale (N i)*x)
    ⌊t*N i⌋ (t+rowScale (N i)*y)
  have h : F (V i) ≠ F (W i) := by
    intro h
    apply hne
    unfold F at h
    dsimp only [scaledRows]
    rw [h]
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ((hi.detour hn hσ hw hx hy ht hp.le h).scaled hn ht hδ)
  · exact Or.inr ((hi.symm.detour hn hσ hw hx hy ht hp.le h).scaled hn ht hδ)

end
end StationaryHorizon
