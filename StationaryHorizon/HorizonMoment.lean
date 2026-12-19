import StationaryHorizon.Projective
import PathLaws.Brownian.DriftedLawsAux
import GaussianAnalysis.Probability.GaussianAbsoluteMoments

open PathLaws PathLaws.Queues ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.gaussian_increment (h : HorizonLaws P G) (a s t : ℝ) :
    HasLaw (fun ω => G ω a t - G ω a s)
      (gaussianReal (2*a*(t-s)) ⟨2*|t-s|,by positivity⟩) P := by
  obtain ⟨ν,_,hb,hl⟩ := h.marginal a
  exact (is_two_sided_brownian_with_drift_hasLaw_increment_provider
    ν Subtype.val 2 (2*a) hb s t).comp hl

theorem HorizonLaws.window_moment (h : HorizonLaws P G) (a : ℝ)
    {R q : ℝ} (hr : 0 < R) (hq : 1 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ t s : ℝ, |t| ≤ R → |s| ≤ R →
      (∫⁻ ω, ENNReal.ofReal (dist (G ω a t) (G ω a s) ^ (2*q)) ∂P) ≤
        ENNReal.ofReal (A * dist t s ^ q) := by
  obtain ⟨C,hC,hg⟩ := GaussianAnalysis.gaussianReal_abs_rpow_moment_le (2*q) (by linarith)
  refine ⟨C * ((2:ℝ)^q + |2*a|^(2*q) * (2*R)^q),by positivity,?_⟩
  intro t s ht hs
  have hi := h.gaussian_increment a s t
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ (2*q))) := by fun_prop
  have he := lintegral_map' hm.aemeasurable hi.aemeasurable
  rw [hi.map_eq] at he
  simp only [Real.dist_eq]
  rw [← he]
  obtain ⟨hint,hb⟩ := hg (2*a*(t-s)) ⟨2*|t-s|,by positivity⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall
    fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  refine hb.trans ?_
  change C * ((2*|t-s|) ^ (2*q/2) + |2*a*(t-s)| ^ (2*q)) ≤ _
  have hd : |t-s| ≤ 2*R := by linarith only [abs_sub t s,ht,hs]
  have hh := Real.rpow_le_rpow (abs_nonneg _) hd (show 0 ≤ q by linarith)
  rw [show 2*q/2 = q by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),
    abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    show 2*q = q + q by ring,Real.rpow_add_of_nonneg (abs_nonneg (t-s)) (by linarith : 0 ≤ q)
      (by linarith : 0 ≤ q)]
  rw [mul_assoc C,add_mul,mul_assoc (|2*a| ^ (q+q))]
  gcongr

end StationaryHorizon
