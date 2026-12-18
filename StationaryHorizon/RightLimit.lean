import StationaryHorizon.Projective
import StationaryHorizon.Law
import PathLaws.Frozen.KH.Cadlag.AeEqOfIncrementLeOfMapEq
import PathLaws.Frozen.KH.Cadlag.ExistsUniqueMeasurableCadlagExtension
import PathLaws.Frozen.KH.Cadlag.MeasurableEval

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Correct the deterministic drift before taking a one-sided limit.
The resulting sequence has a common Brownian path law. -/
theorem HorizonLaws.right_law (h : HorizonLaws P G) {t : ℝ} {u : ℕ → ℝ}
    (ht : Tendsto u atTop (𝓝 t)) {Y : Ω → C(ℝ, ℝ)}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun k => (G ω (u k)).val) atTop (𝓝 (Y ω))) :
    IdentDistrib Y (fun ω => (G ω t).val) P P := by
  let X (k : ℕ) (ω : Ω) := (affinePath 1 1 0 (2*t - 2*u k) (G ω (u k))).val
  have hx (k : ℕ) : IdentDistrib (X k) (fun ω => (G ω t).val) P P := by
    obtain ⟨ν, _, hn, hv⟩ := h.marginal t
    obtain ⟨μ, _, hm, hu⟩ := h.marginal (u k)
    have hb : is_two_sided_brownian_with_drift Subtype.val ν
        ((1:ℝ)^2*1*2) (1*1*(2*u k)+(2*t-2*u k)) := by
      rw [show (1:ℝ)*1*(2*u k)+(2*t-2*u k) = 2*t by ring]
      simpa using hn
    have hp := affine_preserving one_pos one_pos 0 _ hm hb
    exact ((hp.hasLaw.comp hu).identDistrib hv).comp measurable_subtype_coe
  refine path_law_limit hx ?_
  filter_upwards [hy] with ω hw
  intro x
  have hv : Tendsto (fun k => G ω (u k) x) atTop (𝓝 (Y ω x)) :=
    ((continuous_eval_const x).tendsto _).comp hw
  have he : Tendsto (fun k => (2*t - 2*u k)*x) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := 2*t)).sub (ht.const_mul 2)).mul_const x
  have hpin (k : ℕ) : G ω (u k) 0 = 0 := (G ω (u k)).2
  simp only [X, affinePath_apply, one_mul, add_zero, hpin, sub_zero]
  simpa only [add_zero] using hv.add he

theorem HorizonLaws.right_eq (h : HorizonLaws P G) {t : ℝ} {u : ℕ → ℝ}
    (hu : ∀ k, t < u k) (ht : Tendsto u atTop (𝓝 t)) {Y : Ω → C(ℝ, ℝ)}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun k => (G ω (u k)).val) atTop (𝓝 (Y ω))) :
    (fun ω => (G ω t).val) =ᵐ[P] Y := by
  have hl := h.right_law ht hy
  refine ae_eq_of_increment_le_of_map_eq P _ _ hl.aemeasurable_snd hl.aemeasurable_fst
    ?_ ?_ hl.map_eq.symm
  · filter_upwards [hy] with ω hw
    have h₀ : Tendsto (fun k => G ω (u k) 0) atTop (𝓝 (Y ω 0)) :=
      ((continuous_eval_const 0).tendsto _).comp hw
    rw [show (fun k => G ω (u k) 0) = fun _ => (0:ℝ) from funext fun k => (G ω (u k)).2] at h₀
    exact ⟨(G ω t).2, tendsto_nhds_unique h₀ tendsto_const_nhds⟩
  · filter_upwards [hy, ae_all_iff.mpr (fun k => h.pair_order (hu k))] with ω hw ho
    intro x y hxy
    have hv (z : ℝ) : Tendsto (fun k => G ω (u k) z) atTop (𝓝 (Y ω z)) :=
      ((continuous_eval_const z).tendsto _).comp hw
    exact ge_of_tendsto ((hv y).sub (hv x)) (.of_forall fun k => ho k x y hxy)

end StationaryHorizon
