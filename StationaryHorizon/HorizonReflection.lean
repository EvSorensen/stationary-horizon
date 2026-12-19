import StationaryHorizon.ProfileReflection
import StationaryHorizon.FamilyOrder
import StationaryHorizon.Environment

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → PinnedPath}

/-- Reflection for all deterministic finite lists of directions. The
left limits needed for a càdlàg realization are immaterial at fixed directions. -/
theorem HorizonLaws.reflect (h : HorizonLaws P G) :
    HorizonLaws P (fun ω d => reversePath (G ω (-d))) := by
  intro k a ha
  let b := fun i : Fin k => -a i.rev
  have hb : StrictMono b := fun _ _ h => neg_lt_neg (ha (Fin.rev_lt_rev.mpr h))
  obtain ⟨μ,hμ,hm,hl⟩ := h k b hb
  have hs : StrictMono (fun i => 2*b i) := fun _ _ h =>
    mul_lt_mul_of_pos_left (hb h) two_pos
  refine ⟨reverseMeasures μ,fun i => inferInstance,?_,?_⟩
  · intro i
    have he := brownian_reverse_measure (hm i.rev)
    simpa only [b,Fin.rev_rev,mul_neg,neg_neg,reverseMeasures] using he
  · have he := (profile_reflection hs hm).hasLaw.comp hl
    have eq : (fun ω i => reversePath (G ω (-a i))) =
        reverseLines ∘ (fun ω i => G ω (b i)) := by
      funext ω i
      simp [reverseLines,b]
    rw [eq]
    exact he

theorem pin_reverse (p : PinnedPath) : pinPath (reverseSpace p.val) = reversePath p :=
  Subtype.ext (pinPath_eq (reversePath p).property)

theorem pin_reverse_twice (p : PinnedPath) :
    pinPath (reverseSpace (reverseSpace p.val)) = p :=
  (pin_reverse (reversePath p)).trans (reversePath_twice p)

end
end StationaryHorizon
