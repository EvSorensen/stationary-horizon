module

public import StationaryHorizon.SheetTransfer

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {n : ℕ} {X Y : Ω → SheetInput n} {r c : ℝ}

/-- Joint space and height scaling of a stationary variational problem.
Only the values of the transformed inputs are required. -/
theorem SheetStationary.scale (hs : SheetStationary P X) (hr : 0 < r) (hc : 0 < c)
    (hL : ∀ᵐ ω ∂P, ∀ x y : ℝ, (Y ω).1 (x,y) = c * (X ω).1 (r*x,r*y))
    (hG : ∀ᵐ ω ∂P, ∀ i, (Y ω).2 i = affinePath r c 0 0 ((X ω).2 i)) :
    SheetStationary P Y := by
  obtain ⟨U, hu, he⟩ := hs
  let T (p : Fin n → PinnedPath) (i : Fin n) := affinePath r c 0 0 (p i)
  have hm : Measurable T := Measurable.of_eval fun i =>
    (measurable_affinePath r c 0 0).comp (measurable_pi_apply i)
  have hd := hu.comp hm
  refine ⟨T ∘ U, hd.trans (IdentDistrib.of_ae_eq hd.aemeasurable_snd ?_), ?_⟩
  · filter_upwards [hG] with ω hw
    exact funext fun i => (hw i).symm
  filter_upwards [he, hL, hG] with ω hw hL' hG'
  intro i x
  let F (x z : ℝ) := (X ω).2 i z + (X ω).1 (z,x)
  let G (x z : ℝ) := (Y ω).2 i z + (Y ω).1 (z,x)
  have hf (y z : ℝ) : G y z = c * F (r*y) (r*z) := by
    unfold G F
    rw [hL', hG', affinePath_apply, add_zero, ((X ω).2 i).2, sub_zero, zero_mul,
      add_zero, mul_add]
  have hval (y : ℝ) : (∃ z, ∀ v, G y v ≤ G y z) ∧
      sheetHeight (Y ω).1 ((Y ω).2 i) y = c * sheetHeight (X ω).1 ((X ω).2 i) (r*y) := by
    obtain ⟨z, hz⟩ := (hw i (r*y)).1
    have hz' (v : ℝ) : G y v ≤ G y (z/r) := by
      rw [hf, hf, mul_div_cancel₀ _ hr.ne']
      exact mul_le_mul_of_nonneg_left (hz _) hc.le
    refine ⟨⟨z / r, hz'⟩, ?_⟩
    rw [sheetHeight_eq (L := (Y ω).1) (p := (Y ω).2 i) (x := y) (z := z/r) hz',
      sheetHeight_eq hz]
    change G y (z/r) = c * F (r*y) z
    rw [hf, mul_div_cancel₀ _ hr.ne']
  refine ⟨(hval x).1, ?_⟩
  change affinePath r c 0 0 (U ω i) x = _
  rw [affinePath_apply, add_zero, (U ω i).2, sub_zero, zero_mul, add_zero, (hw i _).2,
    (hval x).2, (hval 0).2, mul_zero, mul_sub]

end StationaryHorizon
