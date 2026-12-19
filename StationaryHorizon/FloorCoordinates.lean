import Mathlib.Tactic

namespace StationaryHorizon

/-- Common estimates for the two displaced lattice endpoints, with
x and y denoting the two squared characteristic speeds. -/
theorem floor_coordinates {x y c b r d : ℝ}
    (hx : 4*c ≤ x) (hy : 4*c ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hs : 1 ≤ c*r^3) (hd : |d| ≤ c*r)
    (hb : 0 < b) (hk : 1 ≤ c*b*r^2) :
    let n := ⌊r^3*y⌋₊
    let m := ⌊r^3*x + d*r^2⌋₊
    c*r^3 ≤ n ∧ c*r^3 ≤ m ∧ (m:ℝ)+n ≤ 3*r^3 ∧
      (d = -b → c*b*r^2 ≤ (n:ℝ)*x - m*y) ∧
      (d = b → c*b*r^2 ≤ (m:ℝ)*y - n*x) := by
  let n := ⌊r^3*y⌋₊
  let m := ⌊r^3*x+d*r^2⌋₊
  have h₁ := mul_le_mul_of_nonneg_left hx (pow_nonneg hr.le 3)
  have h₂ := mul_le_mul_of_nonneg_left hy (pow_nonneg hr.le 3)
  have h₃ := mul_le_mul_of_nonneg_left hx' (pow_nonneg hr.le 3)
  have h₄ := mul_le_mul_of_nonneg_left hy' (pow_nonneg hr.le 3)
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 (sq_nonneg r)
  have h₆ := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 (sq_nonneg r)
  have hml : r^3*x+d*r^2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hnl : r^3*y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hmu : (m:ℝ) ≤ r^3*x+d*r^2 := Nat.floor_le (by linarith only [h₁,h₅,hs])
  have hnu : (n:ℝ) ≤ r^3*y := Nat.floor_le (by linarith only [h₂,hs])
  have he := mul_le_mul_of_nonneg_right hy (show 0 ≤ b*r^2 by positivity)
  have hmu' := mul_le_mul_of_nonneg_right hmu (show 0 ≤ y by linarith)
  have hnu' := mul_le_mul_of_nonneg_right hnu (show 0 ≤ x by linarith)
  have hml' := mul_le_mul_of_nonneg_right hml.le (show 0 ≤ y by linarith)
  have hnl' := mul_le_mul_of_nonneg_right hnl.le (show 0 ≤ x by linarith)
  change c*r^3 ≤ n ∧ c*r^3 ≤ m ∧ (m:ℝ)+n ≤ 3*r^3 ∧
    (d = -b → c*b*r^2 ≤ (n:ℝ)*x - m*y) ∧ (d = b → c*b*r^2 ≤ (m:ℝ)*y - n*x)
  refine ⟨by linarith only [hnl,h₂,hs],by linarith only [hml,h₁,h₅,hs],
    by linarith only [hmu,hnu,h₃,h₄,h₆,h₁],?_,?_⟩
  · intro hd'
    rw [hd'] at hmu'
    linarith only [hmu',hnl',he,hk,hx']
  · intro hd'
    rw [hd'] at hml'
    linarith only [hml',hnu',he,hk,hy']

end StationaryHorizon
