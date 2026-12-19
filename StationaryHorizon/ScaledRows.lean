import StationaryHorizon.StripDistance
import StationaryHorizon.CouplingReduction
import PathLaws.LastPassage.BrownianPublicContinuumFloor

open PathLaws.DL Filter

namespace StationaryHorizon

noncomputable section

/-- DOV's horizontal clock multiplier. -/
def rowScale (n : ℝ) := 2 * n ^ (-(1:ℝ)/3)

/-- Extend the centered readout to all endpoints. Only ordered arguments
with increasing physical clocks will be used in the limit. -/
def scaledRows (W : RowEnvironment) (n : ℝ) : PassageField := fun x s y t =>
  let u := s + rowScale n * x
  let v := t + rowScale n * y
  n ^ ((1:ℝ)/6) * (rowLPP W ⌊s*n⌋ u ⌊t*n⌋ v - Real.sqrt n * ((t-s) + (v-u)))

variable {n c x y s t : ℝ} {W V : RowEnvironment}

theorem scaledRows_readout {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω)
    (hn : 1 ≤ n) (ht : s < t) (hj : -⌊t*n⌋ ≤ -⌊s*n⌋)
    (hp : s + 2*x*n^(-(1:ℝ)/3) ≤ t + 2*y*n^(-(1:ℝ)/3)) :
    scaledRows (fun k => B k ω) n x s y t =
      brownianPublicContinuumReadout B n x y s t hn ht hj hp ω := by
  unfold scaledRows rowScale
  dsimp only
  rw [mul_right_comm 2 _ x, mul_right_comm 2 _ y, rowLPP_eq _ hp
    (show (⌊t*n⌋ - ⌊s*n⌋).toNat = (-⌊s*n⌋ - -⌊t*n⌋).toNat by omega)]
  rfl

/-- Pad both ends before splitting the physical path. This absorbs the
floor error at either end, even when the excursion is on the first row. -/
theorem RowExcursion.scaled (hn : 0 < n) (ht : s < t) (hδ : 1/n ≤ (t-s)/32)
    (he : RowExcursion (rowLPP W) (stripDist n (rowScale n) c)
      ⌊s*n⌋ (s+rowScale n*x) ⌊t*n⌋ (t+rowScale n*y)) :
    ExcursionWitness (scaledRows W n) c x s y t := by
  obtain ⟨k,w,hi,hj,hu,hv,hd,hD,hw⟩ := he
  let r := (k:ℝ)/n
  let z := (w-r)/rowScale n
  have hσ : 0 < rowScale n := by unfold rowScale; positivity
  have hz : r+rowScale n*z = w := by
    unfold z
    rw [mul_div_cancel₀ _ hσ.ne']
    ring
  have hr : ⌊r*n⌋ = k := by unfold r; rw [div_mul_cancel₀ _ hn.ne', Int.floor_intCast]
  refine ⟨z,r,hd,hD,?_,?_,?_⟩
  · have h := (floor_clock_bounds hn s).1.trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr hi) hn.le)
    unfold r
    linarith
  · have h := (div_le_div_of_nonneg_right (Int.cast_le.mpr hj) hn.le).trans
      (floor_clock_bounds hn t).2
    unfold r
    linarith
  · let a := s-(t-s)/16
    let b := t+(t-s)/16
    have ha : a ≤ s := by unfold a; linarith
    have hb : t ≤ b := by unfold b; linarith
    have hl := rowLPP_triangle W (Int.floor_mono (mul_le_mul_of_nonneg_right ha hn.le))
      hi (add_le_add_left ha (rowScale n*x)) hu
    have hr' := rowLPP_triangle W hj (Int.floor_mono (mul_le_mul_of_nonneg_right hb hn.le))
      hv (add_le_add_left hb (rowScale n*y))
    dsimp only [scaledRows]
    rw [hz, hr]
    dsimp only [a, b] at hl hr'
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ n^((1:ℝ)/6) by positivity),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ n^((1:ℝ)/6) by positivity),
      mul_le_mul_of_nonneg_left hw (show 0 ≤ n^((1:ℝ)/6) by positivity)]

end
end StationaryHorizon
