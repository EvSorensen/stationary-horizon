module

public import StationaryHorizon.Affine
public import StationaryHorizon.Invariance

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {v m : ℝ} {μ ν : Measure PinnedPath}

theorem brownian_slope [IsProbabilityMeasure μ]
    (h : is_two_sided_brownian_with_drift Subtype.val μ v m) :
    ∀ᵐ p : PinnedPath ∂μ, has_left_slope p m := by
  have hs := KPZHorizon.brownian_left_slope μ _ _
    (brownian_unit_variance (B := id) h)
  filter_upwards [hs] with p hp
  have hpos := Real.sqrt_pos.mpr h.1
  simpa only [has_left_slope, id_eq, scale_apply, ← mul_div_assoc,
    mul_inv_cancel_left₀ hpos.ne'] using hp.const_mul (Real.sqrt v)

theorem affine_preserving {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (b d : ℝ)
    (hμ : is_two_sided_brownian_with_drift Subtype.val μ v m)
    (hν : is_two_sided_brownian_with_drift Subtype.val ν (c^2*r*v) (c*r*m+d)) :
    MeasurePreserving (affinePath r c b d) μ ν := by
  have h := affine_brownian (B := id) hr hc b d hμ
  have he := identDistrib_two_sided_brownian_with_drift_provider μ ν _ _ _ _ h hν
  refine ⟨measurable_affinePath r c b d, ?_⟩
  have hpin : MeasurableSet {p : C(ℝ, ℝ) | p 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  apply (MeasurableEmbedding.subtype_coe hpin).map_injective
  exact (Measure.map_map (μ := μ) (show Measurable (Subtype.val : PinnedPath → C(ℝ, ℝ))
    from measurable_subtype_coe) (measurable_affinePath r c b d)).trans he.map_eq

variable {n : ℕ} {μ ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {a : Fin n → ℝ}

/-- Scaling, joint stationarity of increments, and common drift shifts for
every finite list of directions, with arbitrary positive variance rate. -/
theorem profile_scaling {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (b d : ℝ)
    (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) v (a i))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) (c^2*r*v) (c*r*a i+d)) :
    MeasurePreserving (fun p i => affinePath r c b d (p i)) (profileLaw μ) (profileLaw ν) := by
  have ht := measurePreserving_pi μ ν (f := fun _ => affinePath r c b d)
    (fun i => affine_preserving hr hc b d (hμ i) (hν i))
  have hs : ∀ᵐ p : Fin n → PinnedPath ∂Measure.pi μ, ∀ i, has_left_slope (p i) (a i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (brownian_slope (hμ i))
  refine ⟨ht.measurable, ?_⟩
  unfold profileLaw
  rw [Measure.map_map ht.measurable (measurable_horizon n), ← ht.map_eq,
    Measure.map_map (measurable_horizon n) ht.measurable]
  exact Measure.map_congr (hs.mono fun p hp => (affine_horizon hr hc b d ha hp).symm)

/-- DOV uses s = N^(1/6). Use b = 0 for the input and b = 1 for the
recentered output. The transformed drift is 2ξ and variance rate is 2. -/
theorem dov_profile_scaling {s : ℝ} (hs : 0 < s) (b : ℝ) (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (s*(a i+s^2)))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i)) :
    MeasurePreserving (fun p i => affinePath (2/s^2) s b (-(2*s^2)) (p i))
      (profileLaw μ) (profileLaw ν) := by
  have hmono : StrictMono (fun i => s*(a i+s^2)) :=
    fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_left (ha h) _) hs
  refine profile_scaling (by positivity) hs b _ hmono hμ fun i => ?_
  rw [show s^2*(2/s^2)*1 = 2 by field_simp,
    show s*(2/s^2)*(s*(a i+s^2)) + -(2*s^2) = 2*a i by field_simp; ring]
  exact hν i

/-- Realize every finite Brownian boundary from a single variance-two
profile, independently of the environment coupling. -/
theorem dov_boundary_scaling {s : ℝ} (hs : 0 < s) (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (s*(a i+s^2)))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i)) :
    MeasurePreserving (fun p i => affinePath (s^2/2) s⁻¹ 0 (s^3) (p i))
      (profileLaw ν) (profileLaw μ) := by
  have hmono : StrictMono (fun i => 2*a i) := fun _ _ h => mul_lt_mul_of_pos_left (ha h) two_pos
  refine profile_scaling (by positivity) (inv_pos.mpr hs) 0 _ hmono hν fun i => ?_
  rw [show (s⁻¹)^2*(s^2/2)*2 = 1 by field_simp,
    show s⁻¹*(s^2/2)*(2*a i) + s^3 = s*(a i+s^2) by field_simp]
  exact hμ i

theorem dov_boundary_value {s : ℝ} (hs : 0 < s) (p : PinnedPath) (x : ℝ) :
    s * (affinePath (s^2/2) s⁻¹ 0 (s^3) p ((2/s^2)*x)) = p x + 2*x*s^2 := by
  simp only [affinePath_apply, add_zero, p.2, sub_zero,
    show s^2/2*(2/s^2*x) = x by field_simp]
  field_simp

end StationaryHorizon
