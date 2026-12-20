module

public import StationaryHorizon.ScaledBLPP
public import StationaryHorizon.Localization
public import StationaryHorizon.Parabolic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PathLaws.Queues
open scoped Topology ENNReal

namespace StationaryHorizon

/-- Compare a stationary height increment with a point-to-point increment
in the direction of the exit. The endpoints may occur in either order. -/
theorem scaled_exit_comparison {s x y z m : ℝ} {B : ℕ → PinnedPath} {p : PinnedPath}
    (hs : 0 < s) (hb : ∀ j, has_left_slope (B j) 0)
    (hp : has_left_slope (boundary s p) m) (hm : 0 < m) (k : ℕ)
    (hx : start s z ≤ endpoint s x) (hy : start s z ≤ endpoint s y)
    (he : 0 ≤ (y-x)*(scaledExit s B p k x-z)) :
    scaledPassage s B k z y - scaledPassage s B k z x ≤
      scaledHeight s B p k y - scaledHeight s B p k x := by
  have hr : 0 < 2/s^2 := by positivity
  have hmono : Monotone (endpoint s) :=
    fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h hr.le) _
  unfold scaledPassage scaledHeight
  rcases lt_trichotomy x y with h | rfl | h
  · have hz := sub_nonneg.mp (nonneg_of_mul_nonneg_right he (sub_pos.mpr h))
    have hz' := (le_div_iff₀' hr).mp hz
    have H := exit_right_bound hb hp hm (n := k) hx (hmono h.le) hz'
    linarith only [mul_le_mul_of_nonneg_left H hs.le]
  · simp
  · have hz := sub_nonpos.mp (nonpos_of_mul_nonneg_right he (sub_neg.mpr h))
    have hz' := (div_le_iff₀' hr).mp hz
    have H := exit_left_bound hb hp hm (n := k) hy (hmono h.le) hz'
    linarith only [mul_le_mul_of_nonneg_left H hs.le]

theorem eventual_guard {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (z x : ℝ) :
    ∀ᶠ n in atTop, start (s n) z ≤ endpoint (s n) x := by
  have ht := (hs.atTop_mul_atTop₀ hs).const_div_atTop (2 : ℝ)
  have h₁ : Tendsto (fun n => start (s n) z) atTop (𝓝 0) := by
    simpa only [start, sq, zero_mul] using ht.mul_const z
  have h₂ : Tendsto (fun n => endpoint (s n) x) atTop (𝓝 1) := by
    simpa only [endpoint, start, sq, zero_mul, zero_add] using (ht.mul_const x).add_const 1
  obtain ⟨u, hu, hu'⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [h₁.eventually (gt_mem_nhds hu), h₂.eventually (lt_mem_nhds hu')] with n hn hn'
  exact hn.le.trans hn'.le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A one-sided tightness bound in the DOV scaling. Take q = 1 and y = x+1
for the right exit, q = -1 and y = x-1 for the left exit. -/
theorem scaled_exit_tight {s : ℕ → ℝ} {W : ℕ → Ω → ℕ → PinnedPath}
    {G : Ω → PinnedPath} {A : Ω → ℝ} {L : Ω → C(ℝ × ℝ, ℝ)} {x y q : ℝ}
    (hd : 0 < q*(y-x)) (hs : Tendsto s atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, (∀ j, has_left_slope (W n ω j) 0) ∧
      ∃ m, 0 < m ∧ has_left_slope (boundary (s n) (G ω)) m)
    (hH : ∀ᶠ n in atTop, IdentDistrib (fun ω =>
      scaledHeight (s n) (W n ω) (G ω) n y - scaledHeight (s n) (W n ω) (G ω) n x) A P P)
    (hm : AEMeasurable L P)
    (hc : ∀ z, TendstoInMeasure P (fun n ω =>
      scaledPassage (s n) (W n ω) n z y - scaledPassage (s n) (W n ω) n z x)
      atTop (fun ω => L ω (z,y) - L ω (z,x)))
    (hl : ∀ u : ℝ, ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ => (L ω (q*m,u) + (u - q*m)^2) / m) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop,
      P {ω | 0 ≤ (y-x)*(scaledExit (s n) (W n ω) (G ω) n x - q*m)} < ε := by
  refine exit_tight_of_comparison hH (fun m =>
    ((ContinuousMap.measurable_eval (q*m,y)).comp_aemeasurable hm).sub
      ((ContinuousMap.measurable_eval (q*m,x)).comp_aemeasurable hm))
    (fun m => hc (q*m)) ?_ ?_ hε
  · filter_upwards [hl x, hl y] with ω hx hy
    exact parabolic_increment (L := fun m u => L ω (q*m,u)) one_pos hd
      (by simpa using hx) (by simpa using hy)
  · intro m
    filter_upwards [hs.eventually (eventually_gt_atTop 0), hb, eventual_guard hs (q*m) x,
      eventual_guard hs (q*m) y] with n hn hbn hx hy
    filter_upwards [hbn] with ω hω
    obtain ⟨hw, a, ha, hp⟩ := hω
    exact scaled_exit_comparison hn hw hp ha n hx hy

end StationaryHorizon
