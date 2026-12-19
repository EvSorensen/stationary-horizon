import Mathlib.Tactic

namespace StationaryHorizon

noncomputable section

def lineScale (t θ : ℝ) :=
  min ((t*θ/2)/(t+1)^3) ((θ/8)/(t+1)^2)

theorem lineScale_pos {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) : 0 < lineScale t θ := by
  unfold lineScale
  positivity

theorem line_coordinate {x r t θ D M m s : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hx : θ ≤ x) (hx' : x ≤ 1)
    (hm : |m-t*r^3*x| ≤ D*r^2) (hs : |s| ≤ M*r^2) (hn : 2*(D+M) ≤ t*θ*r) :
    lineScale t θ * ((t+1)*r)^3 ≤ m+s ∧ m+s ≤ 3/2*((t+1)*r)^3 := by
  have hc : lineScale t θ * (t+1)^3 ≤ t*θ/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hu := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le 3)
  have ha := mul_le_mul_of_nonneg_right hn (sq_nonneg r)
  have hb := mul_le_mul_of_nonneg_left hx (show 0 ≤ t*r^3 by positivity)
  have hd := mul_le_mul_of_nonneg_left hx' (show 0 ≤ t*r^3 by positivity)
  have he : t ≤ (t+1)^3 := by nlinarith [show 0 ≤ t^3 by positivity]
  have hf := mul_le_mul_of_nonneg_right he (pow_nonneg hr.le 3)
  obtain ⟨hl,hh⟩ := abs_le.mp hm
  obtain ⟨hl',hh'⟩ := abs_le.mp hs
  constructor
  · linarith only [hu,ha,hb,hl,hl']
  · linarith only [ha,hb,hd,hf,hh,hh']

/-- For a shift of at least M*r²/4, the two center errors of size
D*r² are absorbed by the displacement. -/
theorem line_gap {x y r t θ D M m n k : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (hx : θ ≤ x) (hy : θ ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hm : |m-t*r^3*x| ≤ D*r^2) (hn : |n-t*r^3*y| ≤ D*r^2)
    (hk : M*r^2/4 ≤ k) (hb : 16*D ≤ θ*M) :
    lineScale t θ * M * ((t+1)*r)^2 ≤ n*x - (m-k)*y ∧
    lineScale t θ * M * ((t+1)*r)^2 ≤ (m+k)*y - n*x := by
  have hc : lineScale t θ * (t+1)^2 ≤ θ/8 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ M*r^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
  have hky := mul_le_mul hk hy (by positivity) (show 0 ≤ k by linarith [show 0 ≤ M*r^2 by positivity])
  have hmx := mul_le_mul_of_nonneg_left hx' (show 0 ≤ D*r^2 by positivity)
  have hny := mul_le_mul_of_nonneg_left hy' (show 0 ≤ D*r^2 by positivity)
  have hm' := (abs_le.mp hm)
  have hn' := (abs_le.mp hn)
  have h₁ := mul_le_mul_of_nonneg_right hm'.1 (hθ.le.trans hy)
  have h₂ := mul_le_mul_of_nonneg_right hm'.2 (hθ.le.trans hy)
  have h₃ := mul_le_mul_of_nonneg_right hn'.1 (hθ.le.trans hx)
  have h₄ := mul_le_mul_of_nonneg_right hn'.2 (hθ.le.trans hx)
  constructor <;> linarith only [he,hu,hky,hmx,hny,h₁,h₂,h₃,h₄]

end

end StationaryHorizon
