import StationaryHorizon.QuadDisplacement
import StationaryHorizon.FloorCoordinates

open MeasureTheory Real Filter

namespace StationaryHorizon

/-- The corrected spatial version of Lemma C.4, uniformly for any
compact range of rates with z² and (1-z)² at least 4c. For a fixed
positive b all three scale conditions hold eventually. -/
theorem quadrant_cubic {z c b N : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hc : 0 < c) (hx : 4*c ≤ z^2) (hy : 4*c ≤ (1-z)^2)
    (hN : 0 < N) (hb : 0 < b) (hs : 1 ≤ c*N)
    (hk : 1 ≤ c*b*N^(2/3:ℝ)) (hd : b ≤ c*N^(1/3:ℝ)) :
    (regionLaw z).real {p | quadExit p false ⌊N*(1-z)^2⌋₊
      ⌊N*z^2 - b*N^(2/3:ℝ)⌋₊} ≤ exp (-(c^4/1728)*b^3) ∧
    (regionLaw z).real {p | quadExit p true ⌊N*(1-z)^2⌋₊
      ⌊N*z^2 + b*N^(2/3:ℝ)⌋₊} ≤ exp (-(c^4/1728)*b^3) := by
  let r := N^(1/3:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h₃ : r^3 = N := by
    unfold r
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have h₂ : r^2 = N^(2/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hx' : z^2 ≤ 1 := by nlinarith
  have hy' : (1-z)^2 ≤ 1 := by nlinarith
  have hf (d : ℝ) (h : |d| ≤ c*r) := floor_coordinates hx hy hx' hy' hc hr
    (by rwa [h₃]) h hb (by rwa [h₂])
  have hl := hf (-b) (by rw [abs_neg,abs_of_pos hb]; exact hd)
  have hu := hf b (by rw [abs_of_pos hb]; exact hd)
  simp only [h₃,h₂,neg_mul,← sub_eq_add_neg] at hl hu
  exact ⟨horizontal_cubic hz hz' hc hb hr (by rw [h₃]; exact hl.2.1)
      (by rw [h₃]; exact hl.2.2.1) (by rw [h₂]; exact hl.2.2.2.1 trivial),
    vertical_cubic hz hz' hc hb hr (by rw [h₃]; exact hu.1)
      (by rw [h₃]; exact hu.2.2.1) (by rw [h₂]; exact hu.2.2.2.2 trivial)⟩

theorem quadrant_cubic_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → ∀ᶠ N : ℝ in atTop,
      ∀ z ∈ Set.Icc κ (1-κ),
      (regionLaw z).real {p | quadExit p false ⌊N*(1-z)^2⌋₊
        ⌊N*z^2 - b*N^(2/3:ℝ)⌋₊} ≤ exp (-C*b^3) ∧
      (regionLaw z).real {p | quadExit p true ⌊N*(1-z)^2⌋₊
        ⌊N*z^2 + b*N^(2/3:ℝ)⌋₊} ≤ exp (-C*b^3) := by
  let c := κ^2/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c^4/1728,by positivity,?_⟩
  intro b hb
  have h₁ : Tendsto (fun N : ℝ => c*N) atTop atTop := tendsto_id.const_mul_atTop hc
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul_atTop (mul_pos hc hb)
  have h₃ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 0,h₁.eventually (eventually_ge_atTop 1),
    h₂.eventually (eventually_ge_atTop 1),h₃.eventually (eventually_ge_atTop b)]
    with N hN hs hk hd
  rintro z ⟨hz,hz'⟩
  apply quadrant_cubic (hκ.trans_le hz) (by linarith) hc _ _ hN hb hs hk hd
  · unfold c
    nlinarith
  · unfold c
    nlinarith

end StationaryHorizon
