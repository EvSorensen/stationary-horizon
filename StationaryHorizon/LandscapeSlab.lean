import StationaryHorizon.TimeSlice
import StationaryHorizon.ExitOrder
import PathLaws.LastPassage.ContinuumLandscapeLawInterface

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL Set

namespace StationaryHorizon

noncomputable section

abbrev LandscapeField := C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ)

/-- Extend by zero only to give the kernel a total type. All variational
identities use the strict-time domain. -/
def landscapeValue (g : LandscapeField) (x s y t : ℝ) : ℝ :=
  if h : s < t then g (continuumMetricPoint x y s t h) else 0

theorem landscapeValue_eq (g : LandscapeField) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    landscapeValue g x s y t = continuumLandscapeSlab s t hst g (x,y) :=
  dite_eq_left hst

theorem measurable_slab {s t : ℝ} (hst : s < t) :
    Measurable (continuumLandscapeSlab s t hst) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval (continuumMetricPoint p.1 p.2 s t hst)

theorem scaleSheet_eq {d : ℝ} (hd : 0 < d) :
    continuumLandscapeScaleSheet d hd = rescaleSheet (d^(-(2:ℝ)/3)) (d^((1:ℝ)/3)) := by
  ext f p
  change _ * f (p.1 * _, p.2 * _) = _ * f (_ * p.1, _ * p.2)
  rw [mul_comm p.1,mul_comm p.2]

variable {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}

theorem slab_law (h : IsContinuumLandscapeLaw σ P)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {L : Ω → LandscapeField} (hl : HasLaw L P.toMeasure Q) {s t : ℝ} (hst : s < t) :
    HasLaw (continuumLandscapeSlab s t hst ∘ L)
      (σ.toMeasure.map (rescaleSheet ((t-s)^(-(2:ℝ)/3)) ((t-s)^((1:ℝ)/3)))) Q := by
  refine HasLaw.comp ⟨(measurable_slab hst).aemeasurable,?_⟩ hl
  rw [h.1 s t hst,scaleSheet_eq]


theorem landscape_metric (h : IsContinuumLandscapeLaw σ P) :
    ∀ᵐ g ∂P.toMeasure, MetricComposition (landscapeValue g) := by
  filter_upwards [h.2.2] with g hg
  intro x y s r t hsr hrt
  obtain ⟨hu,z,hz⟩ := hg x y s r t hsr hrt
  simp only [landscapeValue,dite_eq_left hsr,dite_eq_left hrt,dite_eq_left (hsr.trans hrt)]
  exact ⟨⟨z,hz⟩,by rintro _ ⟨w,rfl⟩; exact hu w⟩

theorem landscape_slice_continuous (g : LandscapeField) (s : ℝ) :
    SliceContinuous (landscapeValue g) s := by
  rw [SliceContinuous,continuousOn_iff_continuous_domRestrict]
  let q := fun p : {p : (ℝ × ℝ) × ℝ // s < p.1.1} =>
    continuumMetricPoint p.1.2 p.1.1.2 s p.1.1.1 p.2
  have hq : Continuous q := by
    unfold q continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact (g.continuous.comp hq).congr fun p => (landscapeValue_eq g p.2 _ _).symm

/-- Only countably many time pairs are needed to verify the simultaneous
quadrangle inequality for a continuous field. -/
theorem all_slabs_ordered {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {L : Ω → LandscapeField}
    (hq : ∀ s t : ℝ, ∀ h : s < t, ∀ᵐ ω ∂Q, OrderedSheet (continuumLandscapeSlab s t h (L ω))) :
    ∀ᵐ ω ∂Q, Quadrangle (landscapeValue (L ω)) := by
  let J := {p : ℝ × ℝ // p.1 < p.2}
  let _ : Nonempty J := ⟨⟨(0,1),zero_lt_one⟩⟩
  let u := TopologicalSpace.denseSeq J
  have hd : DenseRange u := TopologicalSpace.denseRange_denseSeq J
  filter_upwards [ae_all_iff.mpr (fun n => hq _ _ (u n).2)] with ω hw
  let V (x y : ℝ) (p : J) := L ω (continuumMetricPoint x y p.1.1 p.1.2 p.2)
  have hv (x y : ℝ) : Continuous (V x y) := by
    unfold V
    suffices Continuous (fun p : J => continuumMetricPoint x y p.1.1 p.1.2 p.2) from
      (L ω).continuous.comp this
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  intro s t hst a b x y hab hxy
  simp only [landscapeValue,dite_eq_left hst]
  exact hd.induction_on (p := fun p => V a y p + V b x p ≤ V a x p + V b y p)
    ⟨(s,t),hst⟩ (isClosed_le ((hv _ _).add (hv _ _)) ((hv _ _).add (hv _ _)))
    (fun n => hw n a b x y hab hxy)

end
end StationaryHorizon
