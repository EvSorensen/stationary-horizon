import StationaryHorizon.RowLPP

namespace StationaryHorizon

noncomputable section

/-- Distance to a moving strip, in rescaled spatial units. -/
def stripDist (n σ c : ℝ) (k : ℤ) (w : ℝ) := |(w - k/n)/σ - c|

def StripAgreement (W V : RowEnvironment) (n σ c : ℝ) : Prop :=
  ∀ (k : ℤ) (u v : ℝ), u ≤ v → stripDist n σ c k u ≤ 3/8 → stripDist n σ c k v ≤ 3/8 →
    W (-k) v - W (-k) u = V (-k) v - V (-k) u

variable {W V : RowEnvironment} {n σ c x y s t : ℝ}

theorem floor_clock_bounds (hn : 0 < n) (s : ℝ) :
    s - 1/n ≤ (⌊s*n⌋ : ℝ)/n ∧ (⌊s*n⌋ : ℝ)/n ≤ s := by
  constructor
  · rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith [Int.lt_floor_add_one (s*n)]
  · exact (div_le_iff₀ hn).mpr (Int.floor_le _)

private theorem clock_error (h : 8 ≤ n*σ) :
    1/n/σ ≤ 1/8 := by
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem stripDist_start (hn : 0 < n) (hσ : 0 < σ) (h : 8 ≤ n*σ)
    (s : ℝ) (hx : |x-c| ≤ 1/4) : stripDist n σ c ⌊s*n⌋ (s+σ*x) ≤ 3/8 := by
  obtain ⟨hl,hr⟩ := floor_clock_bounds hn s
  have hu := (div_le_div_of_nonneg_right
    (show s-(⌊s*n⌋ : ℝ)/n ≤ 1/n by linarith) hσ.le).trans (clock_error h)
  have hd := div_nonneg (sub_nonneg.mpr hr) hσ.le
  unfold stripDist
  rw [show (s+σ*x-(⌊s*n⌋ : ℝ)/n)/σ-c = x-c+(s-(⌊s*n⌋ : ℝ)/n)/σ by
    field_simp; ring]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hd]; linarith)

theorem stripDist_step (hn : 0 < n) (hσ : 0 < σ) (h : 8 ≤ n*σ) (k : ℤ) (w : ℝ) :
    stripDist n σ c (k+1) w ≤ stripDist n σ c k w + 1/8 := by
  unfold stripDist
  push_cast
  rw [show (w-((k:ℝ)+1)/n)/σ-c = ((w-k/n)/σ-c) - 1/n/σ by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (show 0 < 1/n/σ by positivity)]
  exact add_le_add_right (clock_error h) _

theorem StripAgreement.symm (he : StripAgreement W V n σ c) : StripAgreement V W n σ c :=
  fun k u v h hu hv => (he k u v h hu hv).symm

theorem StripAgreement.detour (he : StripAgreement W V n σ c)
    (hn : 0 < n) (hσ : 0 < σ) (h : 8 ≤ n*σ)
    (hx : |x-c| ≤ 1/4) (hy : |y-c| ≤ 1/4) (ht : s < t) (hp : s+σ*x ≤ t+σ*y)
    (hlt : rowLPP V ⌊s*n⌋ (s+σ*x) ⌊t*n⌋ (t+σ*y) <
      rowLPP W ⌊s*n⌋ (s+σ*x) ⌊t*n⌋ (t+σ*y)) :
    RowExcursion (rowLPP W) (stripDist n σ c) ⌊s*n⌋ (s+σ*x) ⌊t*n⌋ (t+σ*y) := by
  refine (rowLPP_composition W).detour (rowLPP_composition V)
    (fun k => by unfold stripDist; fun_prop) (stripDist_step hn hσ h) ?_
    (Int.floor_mono (mul_le_mul_of_nonneg_right ht.le hn.le)) hp
    (stripDist_start hn hσ h s hx) (stripDist_start hn hσ h t hy) hlt
  intro k u v huv hu hv
  rw [rowLPP_single W k huv, rowLPP_single V k huv]
  exact he k u v huv hu hv

end
end StationaryHorizon
