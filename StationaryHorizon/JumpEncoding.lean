import StationaryHorizon.HitInterval
import StationaryHorizon.HorizontalJumps

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Cadlag PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section
open Classical

/-- The joint indicators of hitting open intervals with rational ends
encode the law of a random closed subset of the line. -/
def jumpTests (S : Set ℝ) (p : ℚ × ℚ) : ℝ :=
  if (Ioo (p.1:ℝ) (p.2:ℝ) ∩ S).Nonempty then 1 else 0

def pathTests (x y : ℝ) (F : CadlagPath C(ℝ,ℝ)) (p : ℚ × ℚ) : ℝ :=
  if (p.1:ℝ) < p.2 ∧ F.val p.1 y - F.val p.1 x ≠ F.val p.2 y - F.val p.2 x then 1 else 0

theorem measurable_pathTests (x y : ℝ) : Measurable (pathTests x y) := by
  apply Measurable.of_eval
  intro p
  have hm (d : ℚ) (z : ℝ) : Measurable (fun F : CadlagPath C(ℝ,ℝ) => F.val d z) :=
    (ContinuousMap.measurable_eval z).comp (measurable_eval d)
  exact Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_eq_fun ((hm p.1 y).sub (hm p.1 x)) ((hm p.2 y).sub (hm p.2 x))).compl)
    measurable_const measurable_const

theorem BusemannEvent.jump_tests {g : LandscapeField} (h : BusemannEvent g)
    (x y u v t : ℝ) (e : ℝ → ℝ) (hs : Function.Surjective e)
    (he : StrictMono e ∨ StrictAnti e)
    (hr : ∀ r : ℚ, ¬ Exceptional (landscapeValue g) (e r))
    (F : CadlagPath C(ℝ,ℝ))
    (hf : ∀ r s : ℚ, F.val r y - F.val r x = F.val s y - F.val s x ↔
      busemann (landscapeValue g) (e r) .right (v,t) (u,t) =
      busemann (landscapeValue g) (e s) .right (v,t) (u,t)) :
    pathTests x y F = jumpTests (e ⁻¹' directionJumps g (v,t) (u,t)) := by
  funext p
  obtain ⟨r,s⟩ := p
  simp only [jumpTests,pathTests,ne_eq,hf]
  by_cases hrs : (r:ℝ) < s
  · simp only [hrs,true_and,← ne_eq]
    refine if_congr ?_ rfl rfl
    rcases he with he|he
    · rw [← h.hits u v t (he hrs) (hr r) (hr s)]
      constructor
      · rintro ⟨d,⟨hd,hd'⟩,hj⟩
        obtain ⟨z,rfl⟩ := hs d
        exact ⟨z,⟨he.lt_iff_lt.mp hd,he.lt_iff_lt.mp hd'⟩,hj⟩
      · rintro ⟨d,⟨hd,hd'⟩,hj⟩
        exact ⟨e d,⟨he hd,he hd'⟩,hj⟩
    · rw [ne_comm,← h.hits u v t (he hrs) (hr s) (hr r)]
      constructor
      · rintro ⟨d,⟨hd,hd'⟩,hj⟩
        obtain ⟨z,rfl⟩ := hs d
        exact ⟨z,⟨he.lt_iff_gt.mp hd',he.lt_iff_gt.mp hd⟩,hj⟩
      · rintro ⟨d,⟨hd,hd'⟩,hj⟩
        exact ⟨e d,⟨he hd',he hd⟩,hj⟩
  · simp [hrs]

end
end StationaryHorizon
