import StationaryHorizon.MeshCost
import StationaryHorizon.ShiftJumps

open PathLaws PathLaws.Queues PathLaws.Cadlag Set MeasureTheory Metric Filter Real
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {a b : ℝ}

def profileDifference (g : ℝ → PinnedPath) (a b x : ℝ) := g b x - g a x

theorem HorizonLaws.difference_change_bound (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (hab : a < b)
    (x δ : ℝ) (hδ : 0 < δ) :
    P {ω | profileDifference (G ω) a b (x-δ) ≠ profileDifference (G ω) a b (x+2*δ)} ≤
      ENNReal.ofReal ((b-a)*(2*√(6/π)) * √δ) := by
  let X := directionIncrement G (x-δ) (x+2*δ)
  have he : {ω | profileDifference (G ω) a b (x-δ) ≠ profileDifference (G ω) a b (x+2*δ)} =
      {ω | X ω a ≠ X ω b} := by
    ext ω
    simp only [mem_ofPred_eq,profileDifference,X,directionIncrement]
    exact not_congr ⟨fun h => by linarith,fun h => by linarith⟩
  have hs : MeasurableSet {ω | X ω a ≠ X ω b} :=
    (measurableSet_eq_fun (measurable_directionIncrement hm _ _ a)
      (measurable_directionIncrement hm _ _ b)).compl
  have he' := h.expected_changes hm hd (show x-δ < x+2*δ by linarith) hab
  rw [he,← lintegral_indicator_one hs,← gridChanges_zero X a b]
  refine (lintegral_mono (g := fun ω => totalChanges (X ω) a b) fun ω =>
    le_iSup (fun n => (gridChanges (X ω) n a b : ℝ≥0∞)) 0).trans_eq (he'.trans ?_)
  rw [show 2*(x+2*δ-(x-δ))/π = 6/π*δ by ring,Real.sqrt_mul (by positivity)]
  ring_nf

theorem HorizonLaws.difference_upper (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH {x | ∀ ε > 0, profileDifference (G ω) a b (x-ε) <
      profileDifference (G ω) a b (x+ε)} ≤ (1/2:ℝ≥0∞) := by
  let F := fun ω => profileDifference (G ω) a b
  have hf (t : ℝ) : Measurable (fun ω => F ω t) :=
    ((ContinuousMap.measurable_eval t).comp (measurable_subtype_coe.comp (hm b))).sub
      ((ContinuousMap.measurable_eval t).comp (measurable_subtype_coe.comp (hm a)))
  have hv := h.difference_change_bound hm hd hab
  filter_upwards [h.order hd,ae_all_iff.mpr (fun j : ℤ => mesh_finite hf hv j)] with ω ho hu
  have hmono : Monotone (F ω) := by
    intro x y hxy
    unfold F profileDifference
    linarith only [ho a b hab.le x y hxy]
  let S := {x | ∀ ε > 0, F ω (x-ε) < F ω (x+ε)}
  have hs : S ⊆ ⋃ j : ℤ, S ∩ Icc (j:ℝ) (j+1) :=
    fun x hx => mem_iUnion.mpr ⟨⌊x⌋,hx,Int.floor_le x,(Int.lt_floor_add_one x).le⟩
  refine (dimH_mono hs).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun j => ?_
  have hh := (variation_measure_bound j _ hmono).trans_lt (hu j)
  have hn : Measure.hausdorffMeasure ((1/2:ℝ≥0):ℝ) (S ∩ Icc (j:ℝ) (j+1)) ≠ ∞ := by
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hh.ne
  simpa using dimH_le_of_hausdorffMeasure_ne_top (d := 1/2) hn

end
end StationaryHorizon
