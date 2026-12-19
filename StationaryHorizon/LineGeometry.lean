import StationaryHorizon.LineShift

namespace StationaryHorizon

/-- Shift the origin to the right and left by half the target exit
threshold. Both resulting endpoints lie in the range of the cubic
estimates once the scale dominates the prescribed displacement. -/
theorem line_geometry {x y r t θ D M : ℝ} {m : ℤ} {n : ℕ}
    (ht : 0 < t) (hr : 0 < r) (hθ : 0 < θ) (hx : θ ≤ x) (hy : θ ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hD : 0 ≤ D) (hM : 0 < M)
    (hm : |(m:ℝ)-t*r^3*x| ≤ D*r^2) (hn : |(n:ℝ)-t*r^3*y| ≤ D*r^2)
    (hb : 16*D ≤ θ*M) (hs : 2*(D+M) ≤ t*θ*r) (hq : 4 ≤ M*r^2) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ m ∧ (k:ℝ) < M*r^2 ∧ 0 < n ∧
      let R := (t+1)*r
      let c := lineScale t θ
      let l : ℝ := (m-k).toNat
      let u : ℝ := (m+k).toNat
      c*R^3 ≤ l ∧ c*R^3 ≤ n ∧ l+n ≤ 3*R^3 ∧ u+n ≤ 3*R^3 ∧
        c*M*R^2 ≤ n*x-l*y ∧ c*M*R^2 ≤ u*y-n*x := by
  let k := ⌊M*r^2/2⌋
  have hk₁ : (k:ℝ) ≤ M*r^2/2 := Int.floor_le _
  have hk₂ : M*r^2/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hk : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have ha : |(k:ℝ)| ≤ M*r^2 := by rw [abs_of_nonneg (by exact_mod_cast hk)]; linarith
  have hl := line_coordinate ht hr hx hx' hm
    (show |-(k:ℝ)| ≤ M*r^2 by rwa [abs_neg]) hs
  have hu := line_coordinate ht hr hx hx' hm ha hs
  have hv := line_coordinate ht hr hy hy' hn (show |(0:ℝ)| ≤ M*r^2 by
    rw [abs_zero]; positivity) hs
  rw [add_zero] at hv
  have hp : 0 < lineScale t θ * ((t+1)*r)^3 :=
    mul_pos (lineScale_pos ht hθ) (by positivity)
  have hkm : k ≤ m := by exact_mod_cast (show (k:ℝ) ≤ m by linarith [hl.1])
  have hn' : 0 < n := by exact_mod_cast hp.trans_le hv.1
  have hg := line_gap ht hθ hx hy hx' hy' hD hM.le hm hn
    (show M*r^2/4 ≤ k by linarith) hb
  refine ⟨k,hk,hkm,by linarith,hn',?_⟩
  dsimp only
  have h₁ : ((m-k).toNat : ℝ) = (m:ℝ)-k := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have h₂ : ((m+k).toNat : ℝ) = (m:ℝ)+k := by
    rw [← Int.cast_add,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  rw [h₁,h₂]
  exact ⟨by linarith [hl.1],hv.1,by linarith [hl.2,hv.2],by linarith [hu.2,hv.2],hg⟩

end StationaryHorizon
