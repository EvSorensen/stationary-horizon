import StationaryHorizon.Evolution

open Filter Real Set
open scoped Topology

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t a : ℝ} {f : ℝ → EReal}

/-- Either a point is on the controlled tail of the initial profile
or its distance from the target dominates both coordinates up to a
fixed additive constant. -/
theorem IsUC.transfer_bound (hf : IsUC f) (a R : ℝ) :
    ∃ A B : ℝ, 0 < B ∧ ∀ x y z : ℝ, (z : EReal) ≤ f x →
      (f x ≤ ((a*x : ℝ) : EReal) ∨
        (|x| ≤ R+|x-y| ∧ |y| ≤ R+|x-y|)) →
      z ≤ a*y + A + B*|x-y| := by
  obtain ⟨u,v,hu,hv,hh⟩ := hf.upper
  refine ⟨u+(v+|a|)*|R|,v+|a|,by positivity,fun x y z hz he => ?_⟩
  rcases he with he|⟨h₁,h₂⟩
  · have hd := le_abs_self (a*(x-y))
    rw [abs_mul] at hd
    linarith only [EReal.coe_le_coe_iff.mp (hz.trans he),hd,hu,
      mul_nonneg hv.le (abs_nonneg (x-y)),
      mul_nonneg (by positivity : 0 ≤ v+|a|) (abs_nonneg R)]
  · have hd := neg_abs_le (a*y)
    rw [abs_mul] at hd
    linarith only [hd,EReal.coe_le_coe_iff.mp (hz.trans (hh x)),
      mul_le_mul_of_nonneg_left h₁ hv.le,mul_le_mul_of_nonneg_left h₂ (abs_nonneg a),
      mul_le_mul_of_nonneg_left (le_abs_self R) (by positivity : 0 ≤ v+|a|)]

theorem GlobalParabolicBound.transfer_upper (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t)
    {l : Filter ℝ} (hy : Tendsto (fun y : ℝ => |y|) l atTop)
    (R : ℝ) (he : ∀ᶠ y in l, ∀ x, f x ≤ ((a*x : ℝ) : EReal) ∨
      (|x| ≤ R+|x-y| ∧ |y| ≤ R+|x-y|))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in l, evolve L f s t y ≤ a*y + ε*|y| := by
  have ht := sub_pos.mpr hst
  obtain ⟨A,B,_,hu⟩ := hf.transfer_bound a R
  obtain ⟨D,_,hd⟩ := h.sublinear (s := s) ht ht (by positivity : 0 < ε/4)
  let m := (B+ε/4)^2*(t-s)/4
  have hh := hy.eventually (eventually_ge_atTop ((A+D+m)/(ε/2)))
  filter_upwards [he,hh] with y hyy hm
  obtain ⟨x,hx⟩ := (h.evolve_continuous hf hl).2 t y hst
  obtain ⟨z,hz,hs,_⟩ := value_at_exit hx
  have hx' : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  have hg : (B+ε/4)*|x-y| - (x-y)^2/(t-s) ≤ m := by
    unfold m
    field_simp
    nlinarith only [sq_nonneg ((B+ε/4)*(t-s)-2*|x-y|),sq_abs (x-y)]
  unfold evolve
  rw [hs]
  linarith only [hu x y z hz.ge (hyy x),(abs_le.mp (hd x y t le_rfl le_rfl)).2,
    mul_le_mul_of_nonneg_left hx' hε.le,hg,(div_le_iff₀ (by positivity : 0 < ε/2)).mp hm]

theorem GlobalParabolicBound.transfer_lower (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t)
    {l : Filter ℝ} (hy : Tendsto (fun y : ℝ => |y|) l atTop)
    (he : ∀ᶠ y in l, ((a*y : ℝ) : EReal) ≤ f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in l, a*y - ε*|y| ≤ evolve L f s t y := by
  have ht := sub_pos.mpr hst
  obtain ⟨D,_,hd⟩ := h.sublinear (s := s) ht ht (by positivity : 0 < ε/4)
  filter_upwards [he,hy.eventually (eventually_ge_atTop (D/(ε/2)))] with y hyy hm
  obtain ⟨x,hx⟩ := (h.evolve_continuous hf hl).2 t y hst
  obtain ⟨_,_,_,hs⟩ := value_at_exit hx
  have hh := (abs_le.mp (hd y y t le_rfl le_rfl)).1
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hh
  unfold evolve
  linarith only [hh,hs y _ hyy,(div_le_iff₀ (by positivity : 0 < ε/2)).mp hm]

end StationaryHorizon
