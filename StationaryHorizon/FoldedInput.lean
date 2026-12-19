import StationaryHorizon.ExitOrder
import StationaryHorizon.Maximizers

open Set Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Smooth initial profiles for the comparison counterexamples. -/
def foldedInput (a x : ℝ) : EReal := ↑(-2*(x-a)^2 : ℝ)

theorem foldedInput_uc (a : ℝ) : IsUC (foldedInput a) := by
  have hc : Continuous (fun x : ℝ => -2*(x-a)^2) := by fun_prop
  refine ⟨(EReal.continuous_coe_iff.mpr hc).upperSemicontinuous,
    ⟨1,1,one_pos,one_pos,fun x => EReal.coe_le_coe_iff.mpr ?_⟩,⟨0,EReal.bot_lt_coe _⟩⟩
  nlinarith [sq_nonneg (x-a),abs_nonneg x]

theorem foldedInput_order : UCIncrementOrder (foldedInput (-1)) (foldedInput 0) := by
  apply (real_increment_order (fun x => -2*(x- -1)^2) (fun x => -2*(x-0)^2)).mpr
  intro x y hxy
  linarith

theorem folded_score_le (a x y : ℝ) {t : ℝ} (ht : 0 < t) :
    -2*(x-a)^2 + foldedKernel x 0 y t ≤ -2*(x-a)^2 := by
  apply add_le_of_nonpos_right
  rw [foldedKernel,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le

theorem folded_exit_iff (a x y t : ℝ) :
    IsExitPoint (foldedInput a) (fun u => foldedKernel u 0 y t) x ↔
      ∀ u : ℝ, -2*(u-a)^2 + foldedKernel u 0 y t ≤ -2*(x-a)^2 + foldedKernel x 0 y t := by
  constructor
  · rintro ⟨z,hz,h⟩
    have he : -2*(x-a)^2 = z := EReal.coe_eq_coe_iff.mp hz
    subst z
    exact fun u => h u _ le_rfl
  intro h
  refine ⟨-2*(x-a)^2,rfl,fun u v hv => ?_⟩
  have hh : v ≤ -2*(u-a)^2 := EReal.coe_le_coe_iff.mp hv
  exact (add_le_add hh le_rfl).trans (h u)

theorem folded_has_exits (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasExits foldedKernel (foldedInput a) 0 t := by
  intro y
  let F := fun x => -2*(x-a)^2 + foldedKernel x 0 y t
  have hc : Continuous F := by
    unfold F foldedKernel
    simp only [sub_zero]
    fun_prop
  have hf : Tendsto F (cocompact ℝ) atBot := by
    apply tendsto_atBot.mpr
    intro b
    let R := 1 + |a| + |b|
    filter_upwards [(show IsCompact (Icc (-R) R) from isCompact_Icc).compl_mem_cocompact] with x hx
    refine (folded_score_le a x y ht).trans ?_
    have h : 1+|b| ≤ |x-a| := by
      rcases le_or_gt (-R) x with hl|hl
      · have hh : R < x := lt_of_not_ge (fun hu => hx ⟨hl,hu⟩)
        unfold R at hh
        linarith only [hh,le_abs_self a,le_abs_self (x-a)]
      · unfold R at hl
        linarith only [hl,neg_le_abs a,neg_le_abs (x-a)]
    nlinarith only [sq_abs (x-a),sq_nonneg (|x-a|-1),neg_le_abs b,h,abs_nonneg b]
  obtain ⟨x,hx⟩ := hc.exists_forall_ge hf
  exact ⟨x,(folded_exit_iff _ _ _ _).mpr hx⟩

theorem folded_value (a y : ℝ) :
    ∃ x : ℝ, evolve foldedKernel (foldedInput a) 0 1 y =
      -2*(x-a)^2 + foldedKernel x 0 y 1 ∧
      ∀ u : ℝ, -2*(u-a)^2 + foldedKernel u 0 y 1 ≤ evolve foldedKernel (foldedInput a) 0 1 y := by
  obtain ⟨x,hx⟩ := folded_has_exits a zero_lt_one y
  obtain ⟨z,hz,hv,hm⟩ := value_at_exit hx
  have he : -2*(x-a)^2 = z := EReal.coe_eq_coe_iff.mp hz
  subst z
  exact ⟨x,hv,fun u => hm u _ le_rfl⟩

end
end StationaryHorizon
