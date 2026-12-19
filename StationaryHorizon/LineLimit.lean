import StationaryHorizon.RayHorizon
import StationaryHorizon.MoveLaw

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

/-- Passage from absolute speed to speed relative to a bounded starting point. -/
theorem cone_coordinate_change (a d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ x s v : ℝ, |x| ≤ a → |s| ≤ a → |v-d| ≤ ε/4 →
      a < u ∧ |(u*v-x)/(u-s)-d| ≤ ε := by
  filter_upwards [eventually_gt_atTop a,eventually_ge_atTop (2*a),
    eventually_ge_atTop (2*(a+a*|d|)/ε+a)] with u hu h₂ h₃
  intro x s v hx hs hv
  have h := (le_abs_self s).trans hs
  have hp := sub_pos.mpr (h.trans_lt hu)
  have h₄ : 2*(a+a*|d|) ≤ (u-a)*ε := (div_le_iff₀ he).mp (by linarith)
  refine ⟨hu,?_⟩
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₅ := mul_le_mul_of_nonneg_left hv (abs_nonneg u)
  rw [← abs_mul,abs_of_pos ((abs_nonneg x).trans_lt (hx.trans_lt hu))] at h₅
  have h₆ := mul_le_mul_of_nonneg_right hs (abs_nonneg d)
  rw [← abs_mul] at h₆
  rw [abs_le] at h₅ h₆ hx ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₂ he.le,
    mul_le_mul_of_nonneg_right h he.le]

def IsLineLimit (L : ℝ → ℝ → ℝ → ℝ → ℝ) (s d : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, |v-d| ≤ ε →
    ∀ x ∈ Icc (-a) a, L x s (u*v) u - L 0 s (u*v) u = f x

variable {P : ProbabilityMeasure LandscapeField}

theorem time_preserving (hp : IsDirectedLandscapeLaw P) (s : ℝ) :
    MeasurePreserving (moveField 0 s 0) P.toMeasure P.toMeasure := by
  obtain ⟨σ,hσ,h⟩ := hp
  exact ⟨(moveField 0 s 0).measurable,congrArg ProbabilityMeasure.toMeasure (move_law hσ h 0 s 0)⟩

theorem time_value (g : LandscapeField) (s : ℝ) {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    landscapeValue (moveField 0 s 0 g) x 0 y u = landscapeValue g x s y (u+s) := by
  simpa [moveField] using move_value 0 s 0 g hu x y

theorem IsRayLimit.line {g : LandscapeField} {s d : ℝ} {f : C(ℝ, ℝ)}
    (h : IsRayLimit (moveField 0 s 0 g) d f) : IsLineLimit (landscapeValue g) s d f := by
  intro a ha
  obtain ⟨ε,he,ht⟩ := h a ha
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  refine ⟨ε/4,by positivity,?_⟩
  filter_upwards [cone_coordinate_change |s| d he,eventually_ge_atTop (T+s)] with u hu hU
  intro v hv x hx
  obtain ⟨hs,hr⟩ := hu 0 s v (by simp) le_rfl hv
  have hp := sub_pos.mpr ((le_abs_self s).trans_lt hs)
  rw [sub_zero] at hr
  have hw := hT (u-s) (by linarith) _ hr hx
  simp only [rayProfile,ContinuousMap.coe_mk,time_value g s hp,
    mul_div_cancel₀ _ hp.ne',sub_add_cancel] at hw
  exact hw

/-- At each deterministic time the spatial limits admit a càdlàg version
with the stationary horizon law, with stabilization in absolute coordinates. -/
theorem ray_horizon_at (hp : IsDirectedLandscapeLaw P) (s : ℝ) :
    ∃ G : LandscapeField → ℝ → PinnedPath,
      (∀ d, Measurable (fun g => G g d)) ∧
      (∀ g, IsCadlag (fun d => (G g d).val)) ∧ HorizonLaws P.toMeasure G ∧
      ∀ d, ∀ᵐ g ∂P.toMeasure, IsLineLimit (landscapeValue g) s d (G g d) := by
  obtain ⟨G,hm,hc,hH,hr⟩ := ray_horizon hp
  have ht := time_preserving hp s
  refine ⟨G ∘ moveField 0 s 0,fun d => (hm d).comp ht.measurable,fun _ => hc _,?_,?_⟩
  · intro k a ha
    obtain ⟨ν,hν,hb,hl⟩ := hH k a ha
    exact ⟨ν,hν,hb,hl.comp ht.hasLaw⟩
  · intro d
    filter_upwards [ht.quasiMeasurePreserving.ae (hr d)] with g hg
    exact IsRayLimit.line hg

end
end StationaryHorizon
