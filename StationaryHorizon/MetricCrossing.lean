import Mathlib.Tactic

open Set Real

namespace StationaryHorizon

noncomputable section

def MetricComposition (L : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y s r t : ℝ, s < r → r < t →
    IsGreatest (range fun z => L x s z r + L z r y t) (L x s y t)

def Quadrangle (L : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → ∀ a b x y : ℝ, a ≤ b → x ≤ y →
    L a s y t + L b s x t ≤ L a s x t + L b s y t

/-- The parabolic kernel pulled back by a non-monotone spatial map. -/
def foldedKernel (x s y t : ℝ) := -(x^2-y^2)^2/(t-s)

theorem continuous_foldedKernel :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => foldedKernel p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.2 < p.2.2} := by
  unfold foldedKernel
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp => (sub_pos.mpr hp).ne')

theorem folded_decomposition (x y z s r t : ℝ) (hs : s < r) (ht : r < t) :
    foldedKernel x s y t - (foldedKernel x s z r + foldedKernel z r y t) =
      ((t-s)*z^2 - ((t-r)*x^2+(r-s)*y^2))^2/((r-s)*(t-r)*(t-s)) := by
  unfold foldedKernel
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr (hs.trans ht)
  field_simp
  ring

theorem folded_composition : MetricComposition foldedKernel := by
  intro x y s r t hs ht
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr (hs.trans ht)
  constructor
  · let v := ((t-r)*x^2+(r-s)*y^2)/(t-s)
    refine ⟨√v, Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [folded_decomposition x y _ s r t hs ht, sq_sqrt (show 0 ≤ v by unfold v; positivity)]
    unfold v
    rw [mul_div_cancel₀ _ h₃.ne', sub_self, zero_pow (by decide : 2 ≠ 0),zero_div]
  · rintro _ ⟨z,rfl⟩
    apply sub_nonneg.mp
    rw [folded_decomposition x y z s r t hs ht]
    positivity

/-- The hypotheses printed in B.5(i) do not imply its conclusion.
For a=-1, b=0, x=0, y=1 the increment inequality becomes 1 ≤ -1. -/
theorem folded_not_quadrangle : ¬ Quadrangle foldedKernel := by
  intro h
  have he := h 0 1 zero_lt_one (-1) 0 0 1 (by norm_num) zero_le_one
  norm_num [foldedKernel] at he

/-- A sufficient extra hypothesis is the existence of continuous
maximizing paths between all pairs of points. -/
def ContinuousMaximizers (L : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → ∀ a b : ℝ, ∃ γ : ℝ → ℝ,
    ContinuousOn γ (Icc s t) ∧ γ s = a ∧ γ t = b ∧
    ∀ r ∈ Ioo s t, L a s (γ r) r + L (γ r) r b t = L a s b t

theorem MetricComposition.quadrangle {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : MetricComposition L) (hc : ContinuousMaximizers L) : Quadrangle L := by
  intro s t hst a b x y hab hxy
  rcases hab.eq_or_lt with rfl|hab
  · exact le_of_eq (add_comm _ _)
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  obtain ⟨p,hp,hps,hpt,hpe⟩ := hc s t hst a y
  obtain ⟨q,hq,hqs,hqt,hqe⟩ := hc s t hst b x
  have hs : (p-q) s < 0 := by rw [Pi.sub_apply,hps,hqs]; exact sub_neg.mpr hab
  have ht : 0 < (p-q) t := by rw [Pi.sub_apply,hpt,hqt]; exact sub_pos.mpr hxy
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hst.le (hp.sub hq) (show 0 ∈ Icc _ _ from ⟨hs.le,ht.le⟩)
  have hri : r ∈ Ioo s t := ⟨hr.1.lt_of_ne (fun e => hs.ne (e.symm ▸ he)),
    hr.2.lt_of_ne (fun e => ht.ne' (e ▸ he))⟩
  have heq : p r = q r := sub_eq_zero.mp he
  have hu : L a s (q r) r + L (q r) r x t ≤ L a s x t :=
    (h a x s r t hri.1 hri.2).2 (mem_range_self (q r))
  have hv : L b s (q r) r + L (q r) r y t ≤ L b s y t :=
    (h b y s r t hri.1 hri.2).2 (mem_range_self (q r))
  rw [← hpe r hri,← hqe r hri,heq]
  linarith

end
end StationaryHorizon
