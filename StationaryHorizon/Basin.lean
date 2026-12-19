import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace StationaryHorizon

/-- Initial conditions in UC. Values of minus infinity are allowed.
The growth bound rules out positive infinity. -/
structure IsUC (f : ℝ → EReal) : Prop where
  usc : UpperSemicontinuous f
  upper : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x, f x ≤ ((A+B*|x| : ℝ) : EReal)
  nontrivial : ∃ x, ⊥ < f x

/-- One-sided drift conditions of Theorem 2.1, written as eventual
upper and lower bounds on the graph. At negative x, multiplying the
bounds on the slope by x reverses the inequalities. -/
def Basin (f : ℝ → EReal) (ξ : ℝ) : Prop :=
  (ξ = 0 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, f x ≤ ((ε*x : ℝ) : EReal)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atBot, f x ≤ ((-ε*x : ℝ) : EReal))) ∧
  (0 < ξ →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      (((2*ξ-ε)*x : ℝ) : EReal) ≤ f x ∧ f x ≤ (((2*ξ+ε)*x : ℝ) : EReal)) ∧
    (∃ c : ℝ, -2*ξ < c ∧ ∀ᶠ x in atBot, f x ≤ ((c*x : ℝ) : EReal))) ∧
  (ξ < 0 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atBot,
      (((2*ξ+ε)*x : ℝ) : EReal) ≤ f x ∧ f x ≤ (((2*ξ-ε)*x : ℝ) : EReal)) ∧
    (∃ c : ℝ, c < -2*ξ ∧ ∀ᶠ x in atTop, f x ≤ ((c*x : ℝ) : EReal)))

variable {f : ℝ → EReal} {ξ : ℝ}

theorem IsUC.finite_point (hf : IsUC f) : ∃ x z : ℝ, f x = z := by
  obtain ⟨x,hx⟩ := hf.nontrivial
  obtain ⟨A,B,_,_,hu⟩ := hf.upper
  exact ⟨x,(f x).toReal,(EReal.coe_toReal ((hu x).trans_lt (EReal.coe_lt_top _)).ne hx.ne').symm⟩

/-- A second, strictly inferior speed bounds the unfavorable half-line.
For zero drift there is a single target speed. -/
theorem Basin.two_slopes (h : Basin f ξ) :
    ∃ w : ℝ, (w = ξ ∨ w^2 < ξ^2) ∧ ∀ ε : ℝ, 0 < ε →
      (∀ᶠ x in atTop, f x ≤ ((max (2*ξ*x) (2*w*x) + ε*|x| : ℝ) : EReal)) ∧
      (∀ᶠ x in atBot, f x ≤ ((max (2*ξ*x) (2*w*x) + ε*|x| : ℝ) : EReal)) := by
  rcases lt_trichotomy 0 ξ with hp | hz | hn
  · obtain ⟨hu,c,hc,hl⟩ := h.2.1 hp
    let w := min 0 (c/2)
    have hw : -ξ < w := lt_min (by linarith) (by linarith)
    have hw' : w < ξ := lt_of_le_of_lt (min_le_left _ _) hp
    refine ⟨w,.inr (by nlinarith [mul_pos (sub_pos.mpr hw') (sub_pos.mpr hw)]), fun ε hε => ⟨?_,?_⟩⟩
    · filter_upwards [hu ε hε,eventually_ge_atTop 0] with x hx h0
      refine hx.2.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [abs_of_nonneg h0]
      linarith [le_max_left (2*ξ*x) (2*w*x)]
    · filter_upwards [hl,eventually_le_atBot 0] with x hx h0
      refine hx.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hh : 2*w ≤ c := by linarith [show w ≤ c/2 from min_le_right _ _]
      linarith [mul_le_mul_of_nonpos_right hh h0,le_max_right (2*ξ*x) (2*w*x),
        mul_nonneg hε.le (abs_nonneg x)]
  · subst ξ
    refine ⟨0,.inl rfl,fun ε hε => ⟨?_,?_⟩⟩
    · filter_upwards [(h.1 rfl).1 ε hε,eventually_ge_atTop 0] with x hx h0
      simpa [abs_of_nonneg h0] using hx
    · filter_upwards [(h.1 rfl).2 ε hε,eventually_le_atBot 0] with x hx h0
      simpa [abs_of_nonpos h0] using hx
  · obtain ⟨hl,c,hc,hu⟩ := h.2.2 hn
    let w := max 0 (c/2)
    have hw : w < -ξ := max_lt (by linarith) (by linarith)
    have hw' : ξ < w := lt_of_lt_of_le hn (le_max_left _ _)
    refine ⟨w,.inr (by nlinarith [mul_pos (sub_pos.mpr hw') (sub_pos.mpr hw)]), fun ε hε => ⟨?_,?_⟩⟩
    · filter_upwards [hu,eventually_ge_atTop 0] with x hx h0
      refine hx.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hh : c ≤ 2*w := by linarith [show c/2 ≤ w from le_max_right _ _]
      linarith [mul_le_mul_of_nonneg_right hh h0,le_max_right (2*ξ*x) (2*w*x),
        mul_nonneg hε.le (abs_nonneg x)]
    · filter_upwards [hl ε hε,eventually_le_atBot 0] with x hx h0
      refine hx.2.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [abs_of_nonpos h0]
      linarith [le_max_left (2*ξ*x) (2*w*x)]

theorem Basin.linear_upper (h : Basin f ξ) (hf : IsUC f) :
    ∃ w : ℝ, (w = ξ ∨ w^2 < ξ^2) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ A : ℝ, ∀ x : ℝ, f x ≤ ((A+max (2*ξ*x) (2*w*x) + ε*|x| : ℝ) : EReal) := by
  obtain ⟨w,hw,he⟩ := h.two_slopes
  obtain ⟨a,b,ha,hb,hu⟩ := hf.upper
  refine ⟨w,hw,fun ε hε => ?_⟩
  obtain ⟨u,hu'⟩ := eventually_atTop.mp (he ε hε).1
  obtain ⟨v,hv'⟩ := eventually_atBot.mp (he ε hε).2
  let R := max |u| |v|
  let A := a+(b+|2*ξ|)*R
  have hA : 0 ≤ A := by unfold A R; positivity
  refine ⟨A,fun x => ?_⟩
  by_cases hn : x ≤ v ∨ u ≤ x
  · have he' : f x ≤ ((max (2*ξ*x) (2*w*x) + ε*|x| : ℝ) : EReal) :=
      hn.elim (hv' x) (hu' x)
    exact he'.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hA]))
  push Not at hn
  have hx : |x| ≤ R := abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le v).trans hn.1.le),
      hn.2.le.trans ((le_abs_self u).trans (le_max_left _ _))⟩
  refine (hu x).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b+|2*ξ|)
  have h₂ := neg_abs_le (2*ξ*x)
  rw [abs_mul] at h₂
  unfold A
  linarith only [h₁,h₂,le_max_left (2*ξ*x) (2*w*x), mul_nonneg hε.le (abs_nonneg x)]

end StationaryHorizon
