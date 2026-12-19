import StationaryHorizon.Evolution

open Filter Real Set
open scoped Topology

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s d D : ℝ} {f : ℝ → EReal}

theorem absorb_linear (B v : ℝ) (hD : 0 < D) :
    B*|v| - v^2/D ≤ B^2*D/2 - v^2/(2*D) := by
  field_simp
  nlinarith only [sq_nonneg (B*D-|v|),sq_abs v]

theorem GlobalParabolicBound.upper_score (h : GlobalParabolicBound L C)
    (hf : IsUC f) (s : ℝ) (hd : 0 < d) (hD : 0 < D) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x y z t : ℝ,
      d ≤ t-s → t-s ≤ D → (z : EReal) ≤ f x →
      z + L x s y t ≤ A + B*|y| - (x-y)^2/(2*D) := by
  obtain ⟨a,b,ha,hb,hu⟩ := hf.upper
  obtain ⟨m,hm,he⟩ := h.sublinear (s := s) hd hD one_pos
  refine ⟨a + m + (b+1)^2*D/2,b+2,by positivity,by positivity,fun x y z t ht hT hz => ?_⟩
  have hx : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  have h₁ := EReal.coe_le_coe_iff.mp (hz.trans (hu x))
  have h₂ := (abs_le.mp (he x y t ht hT)).2
  have h₃ : (x-y)^2/D ≤ (x-y)^2/(t-s) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hd.trans_le ht) hT
  linarith only [h₁,h₂,h₃,absorb_linear (b+1) (x-y) hD,
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b+1)]

theorem GlobalParabolicBound.diagonal_lower (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hd : 0 < d) (hD : 0 < D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf' : ∀ x, ((-a-b*|x| : ℝ) : EReal) ≤ f x) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ y t : ℝ,
      d ≤ t-s → t-s ≤ D → -A-B*|y| ≤ evolve L f s t y := by
  obtain ⟨m,hm,he⟩ := h.sublinear (s := s) hd hD one_pos
  refine ⟨a+m,b+2,by positivity,by positivity,fun y t ht hT => ?_⟩
  obtain ⟨x,hx⟩ := (h.evolve_continuous hf hl).2 t y (sub_pos.mp (hd.trans_le ht))
  obtain ⟨_,_,_,hmax⟩ := value_at_exit hx
  have h₁ := (abs_le.mp (he y y t ht hT)).1
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h₁
  unfold evolve
  linarith only [h₁,hmax y _ (hf' y)]

/-- B.8(ii), on a time interval bounded away from the initial time. -/
theorem GlobalParabolicBound.growth (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hd : 0 < d) (hD : 0 < D) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ y t : ℝ,
      d ≤ t-s → t-s ≤ D → evolve L f s t y ≤ A+B*|y| := by
  obtain ⟨A,B,hA,hB,hu⟩ := h.upper_score hf s hd hD
  refine ⟨A,B,hA,hB,fun y t ht hT => ?_⟩
  obtain ⟨x,hx⟩ := (h.evolve_continuous hf hl).2 t y (sub_pos.mp (hd.trans_le ht))
  obtain ⟨z,hz,he,_⟩ := value_at_exit hx
  unfold evolve
  exact he.le.trans ((hu x y z t ht hT hz.ge).trans (sub_le_self _ (by positivity)))

theorem GlobalParabolicBound.exit_square (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hd : 0 < d) (hD : 0 < D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf' : ∀ x, ((-a-b*|x| : ℝ) : EReal) ≤ f x) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y t : ℝ, d ≤ t-s → t-s ≤ D →
      IsExitPoint f (fun u => L u s y t) x → (x-y)^2 ≤ M*(1+|y|) := by
  obtain ⟨A,B,hA,hB,hu⟩ := h.upper_score hf s hd hD
  obtain ⟨u,v,hu',hv,hl'⟩ := h.diagonal_lower hf hl hd hD ha hb hf'
  refine ⟨(A+B+u+v)*(2*D),by positivity,fun x y t ht hT hx => ?_⟩
  obtain ⟨z,hz,he,_⟩ := value_at_exit hx
  have h₁ := (hl' y t ht hT).trans (he.le.trans (hu x y z t ht hT hz.ge))
  rw [show (A+B+u+v)*(2*D)*(1+|y|) = (A+B+u+v)*(1+|y|)*(2*D) by ring,
    ← div_le_iff₀ (by positivity : 0 < 2*D)]
  linarith only [h₁,hB,hv,mul_nonneg hA.le (abs_nonneg y),mul_nonneg hu'.le (abs_nonneg y)]

theorem subpower_of_square {M δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, ∀ v : ℝ, v^2 ≤ M*(1+r) → |v| < r^(1/2+δ : ℝ) := by
  have ht := tendsto_rpow_atTop (by positivity : 0 < 2*δ)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*|M|)),eventually_ge_atTop 1]
    with r hr hr' v hv
  have hpos : 0 < r := by linarith
  have hs : (r^(1/2+δ : ℝ))^2 = r*r^(2*δ) := by
    rw [← rpow_mul_natCast hpos.le,show (1/2+δ)*(↑(2:ℕ):ℝ) = 1+2*δ by push_cast; ring,
      rpow_add hpos,rpow_one]
  have hv' : v^2 < (r^(1/2+δ : ℝ))^2 := by
    rw [hs]
    linarith only [hv,mul_lt_mul_of_pos_left hr hpos,
      mul_le_mul_of_nonneg_left hr' (abs_nonneg M),
      mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity : 0 ≤ 1+r)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rwa [sq_abs])

/-- B.8(iii), uniformly over closed bounded ranges of positive elapsed times. -/
theorem GlobalParabolicBound.subpower_exit (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hd : 0 < d) (hD : 0 < D)
    {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hf' : ∀ x, ((-a-b*|x| : ℝ) : EReal) ≤ f x) :
    ∃ Y > 0, ∀ x y t : ℝ, d ≤ t-s → t-s ≤ D → Y ≤ |y| →
      IsExitPoint f (fun u => L u s y t) x →
      x ∈ Ioo (y-|y|^(1/2+δ : ℝ)) (y+|y|^(1/2+δ : ℝ)) := by
  obtain ⟨M,_,hM⟩ := h.exit_square hf hl hd hD ha hb hf'
  obtain ⟨R,hR⟩ := eventually_atTop.mp (subpower_of_square (M := M) hδ)
  refine ⟨max 1 R,lt_max_of_lt_left zero_lt_one,fun x y t ht hT hy hx => ?_⟩
  obtain ⟨hu,hv⟩ := abs_lt.mp (hR _ ((le_max_right _ _).trans hy) _ (hM x y t ht hT hx))
  exact ⟨by linarith,by linarith⟩

end StationaryHorizon
