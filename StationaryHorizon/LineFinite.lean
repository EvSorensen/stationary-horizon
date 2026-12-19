import StationaryHorizon.LineCenter
import StationaryHorizon.LineLarge

open MeasureTheory ProbabilityTheory Real Filter

namespace StationaryHorizon

noncomputable section

def lineTheta (ρ : ℝ) := min (ρ^2/4) ((1-ρ)^2/4)
def lineDecay (t ρ : ℝ) := (lineScale t (lineTheta ρ))^4 / 1728

def lineTail (N : ℕ) (ρ t y M : ℝ) :=
  {p : GridInput | M*(N:ℝ)^(2/3:ℝ) ≤
    |(lineExit p ⌊t*N*(1-ρ)^2⌋₊ ⌊t*N*ρ^2 + y*(N:ℝ)^(2/3:ℝ)⌋ : ℝ)|}

theorem lineTheta_pos {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) : 0 < lineTheta ρ := by
  have := sub_pos.mpr hq
  unfold lineTheta
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → GridInput} {t ρ z C R y M : ℝ} {N : ℕ}

theorem line_finite (hp : 0 < ρ) (hq : ρ < 1) (ht : 0 < t) (hC : 0 ≤ C) (hy : |y| ≤ R)
    (hM : 0 < M) (hb : 16*(2*t*C+R+1) ≤ lineTheta ρ * M)
    (hl : MeasurePreserving X P (gridInputLaw z)) (hr : 1 ≤ (N:ℝ)^(1/3:ℝ))
    (hc : |z-ρ| * (N:ℝ)^(1/3:ℝ) ≤ C)
    (hx : 2*C ≤ ρ*(N:ℝ)^(1/3:ℝ)) (hv : 2*C ≤ (1-ρ)*(N:ℝ)^(1/3:ℝ))
    (hs : 2*(2*t*C+R+1+M) ≤ t*lineTheta ρ * (N:ℝ)^(1/3:ℝ))
    (hd : 4 ≤ M*(N:ℝ)^(2/3:ℝ)) :
    P.real (X ⁻¹' lineTail N ρ t y M) ≤ 2*exp (-lineDecay t ρ * M^3) := by
  let r := (N:ℝ)^(1/3:ℝ)
  have hr' : 0 < r := lt_of_lt_of_le one_pos hr
  have h₃ : r^3 = (N:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₂ : r^2 = (N:ℝ)^(2/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hc' : |(1-z)-(1-ρ)| * r ≤ C := by
    rw [show (1-z)-(1-ρ) = -(z-ρ) by ring,abs_neg]
    exact hc
  have hR := (abs_nonneg _).trans hy
  obtain ⟨hz,hz₂⟩ := line_rate_range hp hr' hc hx
  obtain ⟨hz',hz₃⟩ := line_rate_range (sub_pos.mpr hq) hr' hc' hv
  have hmr := line_center_error (r := r) ht hr hp hq hz (by linarith) hc hy
    (Int.floor_le _) (Int.lt_floor_add_one _)
  have hnr := line_center_error (r := r) ht hr (sub_pos.mpr hq) (by linarith) hz' (by linarith) hc'
    (show |(0:ℝ)| ≤ R by rwa [abs_zero])
    (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
  simp only [h₃,h₂,zero_mul,add_zero] at hnr hmr
  unfold lineTail lineDecay
  rw [← h₂]
  apply line_large ht hr' (lineTheta_pos hp hq) hz (by linarith)
    ((min_le_left _ _).trans hz₂) ((min_le_right _ _).trans hz₃)
    (show 0 ≤ 2*t*C+R+1 by positivity) hM _ _ hb hs _ hl
  · rw [h₃,h₂]
    exact hmr
  · rw [h₃,h₂]
    exact hnr
  · rwa [h₂]

end

end StationaryHorizon
