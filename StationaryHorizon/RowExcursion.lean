import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace StationaryHorizon

noncomputable section

abbrev RowField := ℤ → ℝ → ℤ → ℝ → ℝ

/-- A last-passage field on integer rows with the first jump selected
at an attaining point. Row numbers increase in the direction of travel. -/
structure RowComposition (F : RowField) : Prop where
  zero : ∀ i x, F i x i x = 0
  add : ∀ i x z y, x ≤ z → z ≤ y → F i x i z + F i z i y = F i x i y
  jump : ∀ i j x z y, i < j → x ≤ z → z ≤ y →
    F i x i z + F (i+1) z j y ≤ F i x j y
  first : ∀ i j x y, i < j → x ≤ y →
    ∃ z, x ≤ z ∧ z ≤ y ∧ F i x i z + F (i+1) z j y = F i x j y

def RowExcursion (F : RowField) (D : ℤ → ℝ → ℝ) (i : ℤ) (x : ℝ) (j : ℤ) (y : ℝ) : Prop :=
  ∃ k z, i ≤ k ∧ k ≤ j ∧ x ≤ z ∧ z ≤ y ∧ 3/8 ≤ D k z ∧ D k z ≤ 1/2 ∧
    F i x j y ≤ F i x k z + F k z j y

variable {F G : RowField} {D : ℤ → ℝ → ℝ}

theorem RowComposition.detour (h : RowComposition F) (h' : RowComposition G)
    (hd : ∀ i, Continuous (D i)) (hj : ∀ i z, D (i+1) z ≤ D i z + 1/8)
    (he : ∀ i x y, x ≤ y → D i x ≤ 3/8 → D i y ≤ 3/8 → F i x i y = G i x i y)
    {i j : ℤ} {x y : ℝ} (hij : i ≤ j) (hxy : x ≤ y)
    (hx : D i x ≤ 3/8) (hy : D j y ≤ 3/8) (hlt : G i x j y < F i x j y) :
    RowExcursion F D i x j y := by
  by_cases hi : i = j
  · subst j
    exact False.elim (hlt.ne (he i x y hxy hx hy).symm)
  have hij' : i < j := lt_of_le_of_ne hij hi
  obtain ⟨z,hxz,hzy,hz⟩ := h.first i j x y hij' hxy
  by_cases hZ : D i z ≤ 3/8
  · have hj' : i+1 ≤ j := by omega
    by_cases hk : D (i+1) z ≤ 3/8
    · have hgt : G (i+1) z j y < F (i+1) z j y := by
        linarith only [hlt,hz,h'.jump i j x z y hij' hxz hzy,he i x z hxz hx hZ]
      obtain ⟨k,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.detour h' hd hj he hj' hzy hk hy hgt
      exact ⟨k,w,by omega,h₂,hxz.trans h₃,h₄,h₅,h₆,
        by linarith only [h₇,hz,h.jump i k x z w (by omega) hxz h₃]⟩
    · refine ⟨i+1,z,by omega,hj',hxz,hzy,le_of_not_ge hk,?_,?_⟩
      · linarith only [hj i z,hZ]
      · linarith only [hz,h.jump i (i+1) x z z (by omega) hxz le_rfl,h.zero (i+1) z]
  · obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hxz (hd i).continuousOn
      (show (3/8:ℝ) ∈ Set.Icc (D i x) (D i z) from ⟨hx,le_of_not_ge hZ⟩)
    refine ⟨i,w,le_rfl,hij,hw.1,hw.2.trans hzy,hw'.ge,by rw [hw']; norm_num,?_⟩
    linarith only [hz,h.add i x w z hw.1 hw.2,h.jump i j w z y hij' hw.2 hzy]
termination_by (j-i).toNat
decreasing_by omega

end
end StationaryHorizon
