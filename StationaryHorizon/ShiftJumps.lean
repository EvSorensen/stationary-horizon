import StationaryHorizon.Construction
import StationaryHorizon.CadlagReflection
import StationaryHorizon.JumpCover

open PathLaws PathLaws.Cadlag PathLaws.Queues MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

def jumpProfile (g : ℝ → PinnedPath) (d x : ℝ) := g d x - leftProfile g d x

theorem jumpProfile_mono {g : ℝ → PinnedPath} (hd : IsCadlag (fun d => (g d).val))
    (ho : ∀ a b : ℝ, a ≤ b → ∀ x y : ℝ, x ≤ y → g a y - g a x ≤ g b y - g b x)
    (d : ℝ) : Monotone (jumpProfile g d) := by
  intro x y hxy
  unfold jumpProfile
  linarith only [leftProfile_order hd ho d x y hxy]

theorem jumpProfile_zero {g : ℝ → PinnedPath} (hd : IsCadlag (fun d => (g d).val))
    (d : ℝ) : jumpProfile g d 0 = 0 := by
  rw [jumpProfile,(g d).2,leftProfile_zero hd,sub_zero]

def pinCadlag (Y : CadlagPath C(ℝ,ℝ)) (d : ℝ) := pinPath (Y.val d)

theorem pinCadlag_reg (Y : CadlagPath C(ℝ,ℝ)) :
    IsCadlag (fun d => (pinCadlag Y d).val) := by
  have hc : Continuous (fun f : C(ℝ,ℝ) => (pinPath f).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.sub ((continuous_eval_const 0).comp continuous_fst)
  exact Y.property.continuous_comp hc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

omit [IsProbabilityMeasure P] in
theorem HorizonLaws.pin_law (h : HorizonLaws P G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) {Y : Ω → CadlagPath C(ℝ,ℝ)}
    (he : IdentDistrib Y (fun ω => ⟨fun d => (G ω d).val,hd ω⟩) P P) :
    HorizonLaws P (pinCadlag ∘ Y) := by
  intro n a ha
  obtain ⟨ν,hν,hb,hl⟩ := h n a ha
  have hm : Measurable (fun f : CadlagPath C(ℝ,ℝ) => fun i => pinCadlag f (a i)) :=
    Measurable.of_eval fun i => measurable_pinPath.comp (measurable_eval _)
  have hu := he.symm.comp hm
  have hp (p : PinnedPath) : pinPath p.val = p := Subtype.ext (pinPath_eq p.2)
  simp only [Function.comp_def,pinCadlag,hp] at hu
  exact ⟨ν,hν,hb,hu.hasLaw hl⟩

theorem HorizonLaws.shift_jumps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (r : ℝ) :
    ∃ H : Ω → ℝ → PinnedPath, HorizonLaws P H ∧ (∀ d, Measurable (fun ω => H ω d)) ∧
      (∀ ω, IsCadlag (fun d => (H ω d).val)) ∧ ∀ ω d x,
        jumpProfile (H ω) d x = jumpProfile (G ω) d (x+r) - jumpProfile (G ω) d r := by
  obtain ⟨Y,hy,hl,he⟩ := h.spatial_stationarity hm hd r
  let H := pinCadlag ∘ Y
  refine ⟨H,h.pin_law hd hl,fun d => measurable_pinPath.comp ((measurable_eval d).comp hy),
    fun ω => pinCadlag_reg (Y ω),?_⟩
  intro ω d x
  have hv (u : ℝ) : H ω u x = G ω u (x+r) - G ω u r := by
    change (Y ω).val u x - (Y ω).val u 0 = _
    rw [he,he,zero_add,sub_self,sub_zero]
  have hv' : leftProfile (H ω) d x = leftProfile (G ω) d (x+r) - leftProfile (G ω) d r :=
    tendsto_nhds_unique (leftProfile_limit (pinCadlag_reg (Y ω)) x d)
      (((leftProfile_limit (hd ω) (x+r) d).sub (leftProfile_limit (hd ω) r d)).congr
        fun u => (hv u).symm)
  unfold jumpProfile
  rw [hv,hv']
  ring

end
end StationaryHorizon
