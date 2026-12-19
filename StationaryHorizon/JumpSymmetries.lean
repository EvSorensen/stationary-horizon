import StationaryHorizon.JumpEncoding
import StationaryHorizon.CadlagReflection
import StationaryHorizon.Symmetry

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Cadlag PathLaws.DL.Draft
open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField}

private theorem test_law {X Y : LandscapeField → CadlagPath C(ℝ,ℝ)}
    {S : LandscapeField → Set ℝ} {x y : ℝ}
    (hl : IdentDistrib Y X P.toMeasure P.toMeasure)
    (he : ∀ᵐ g ∂P.toMeasure, pathTests x y (Y g) = jumpTests (S g)) :
    IdentDistrib (fun g => jumpTests (S g)) (fun g => pathTests x y (X g))
      P.toMeasure P.toMeasure := by
  have hi := hl.comp (measurable_pathTests x y)
  exact (IdentDistrib.of_ae_eq hi.aemeasurable_fst
    (g := fun g => jumpTests (S g)) he).symm.trans hi

/-- Theorem 5.5(v). In each case the full array of rational-interval
hitting events has the same joint distribution. Preimages encode the
reflected set and the affine image S/c - ν, respectively. -/
theorem jump_symmetries (hp : IsDirectedLandscapeLaw P) (x y t ν : ℝ) {c : ℝ} (hc : 0 < c) :
    let J := fun (t : ℝ) (g : LandscapeField) => jumpTests (directionJumps g (y,t) (x,t))
    let R := fun g => jumpTests ((fun d : ℝ => -d) ⁻¹' directionJumps g (-y,0) (-x,0))
    let A := fun g => jumpTests ((fun d : ℝ => c*(d+ν)) ⁻¹'
      directionJumps g ((c^2)⁻¹*y,0) ((c^2)⁻¹*x,0))
    IdentDistrib (J t) (J 0) P.toMeasure P.toMeasure ∧
      IdentDistrib (J 0) R P.toMeasure P.toMeasure ∧
      IdentDistrib R A P.toMeasure P.toMeasure := by
  intro J R A
  obtain ⟨G,hm,hd,hH,hv⟩ := busemann_line hp 0
  let X := fun g => (⟨fun d => (G g d).val,hd g⟩ : CadlagPath C(ℝ,ℝ))
  let F := fun g => pathTests x y (X g)
  have base (s : ℝ) : IdentDistrib (J s) F P.toMeasure P.toMeasure := by
    obtain ⟨Y,_,hl,he⟩ := busemann_line_law hp s hH hm hd
    refine test_law (S := fun g => directionJumps g (y,s) (x,s)) (x := x) (y := y) hl ?_
    filter_upwards [busemann_event hp,he,ae_all_iff.mpr (fun r : ℚ => nonexceptional_ae hp r)]
      with g h hg hr
    refine h.jump_tests x y x y s id Function.surjective_id (.inl strictMono_id) hr (Y g) ?_
    intro p q
    simp only [hg,id_eq]
    constructor <;> intro he' <;>
      linarith only [he',h.add p .right (y,s) (x,s) (0,s),h.add q .right (y,s) (x,s) (0,s)]
  have refl : IdentDistrib R F P.toMeasure P.toMeasure := by
    obtain ⟨Y,_,hl,he⟩ := hH.reflection hm hd
    refine test_law (x := x) (y := y) (S := fun g =>
      (fun d : ℝ => -d) ⁻¹' directionJumps g (-y,0) (-x,0)) hl ?_
    filter_upwards [busemann_event hp,he,hv,
      ae_all_iff.mpr (fun r : ℚ => nonexceptional_ae hp (-(r:ℝ)))] with g h hg hw hr
    refine h.jump_tests x y (-x) (-y) 0 (fun d => -d)
      (fun d => ⟨-d,neg_neg d⟩) (.inr (fun _ _ he' => neg_lt_neg he')) hr (Y g) ?_
    have hh (r : ℚ) : (Y g).val r y - (Y g).val r x =
        busemann (landscapeValue g) (-(r:ℝ)) .right (-y,0) (-x,0) := by
      rw [hg,hg,← (HorizontalVersion.increment hw h (-x) (-y) (-(r:ℝ))).2]
      exact not_not.mp fun hn => hr r ⟨_,_,hn⟩
    exact fun r s => by rw [hh r,hh s]
  have scale : IdentDistrib A F P.toMeasure P.toMeasure := by
    obtain ⟨Y,_,hl,he⟩ := hH.scaling hm hd hc ν
    refine test_law (x := x) (y := y) (S := fun g => (fun d : ℝ => c*(d+ν)) ⁻¹'
      directionJumps g ((c^2)⁻¹*y,0) ((c^2)⁻¹*x,0)) hl ?_
    filter_upwards [busemann_event hp,hv,
      ae_all_iff.mpr (fun r : ℚ => nonexceptional_ae hp (c*((r:ℝ)+ν)))] with g h hw hr
    have hs : Function.Surjective (fun d : ℝ => c*(d+ν)) :=
      fun d => ⟨d/c-ν,by dsimp; rw [sub_add_cancel,mul_div_cancel₀ _ hc.ne']⟩
    refine h.jump_tests x y _ _ 0 (fun d => c*(d+ν)) hs
      (.inl (fun _ _ he' => mul_lt_mul_of_pos_left (add_lt_add_left he' _) hc)) hr (Y g) ?_
    intro r s
    simp only [he,(HorizontalVersion.increment hw h _ _ _).1]
    constructor
    · intro h'
      apply mul_left_cancel₀ hc.ne'
      linarith only [h']
    · intro h'
      linarith only [congrArg (fun z => c*z) h']
  exact ⟨(base t).trans (base 0).symm,(base 0).trans refl.symm,refl.trans scale.symm⟩

end
end StationaryHorizon
