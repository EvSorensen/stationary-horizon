import StationaryHorizon.MetricCrossing
import StationaryHorizon.Evolution
import StationaryHorizon.LinearExit

open Set Filter

namespace StationaryHorizon

noncomputable section

/-- Cross-multiplication avoids subtracting two values of minus infinity. -/
def UCIncrementOrder (f g : ℝ → EReal) : Prop :=
  ∀ x y : ℝ, x ≤ y → f y + g x ≤ f x + g y

theorem real_increment_order (p q : ℝ → ℝ) :
    UCIncrementOrder (fun x => (p x : EReal)) (fun x => (q x : EReal)) ↔
      ∀ x y : ℝ, x ≤ y → p y - p x ≤ q y - q x := by
  unfold UCIncrementOrder
  simp only [← EReal.coe_add,EReal.coe_le_coe_iff]
  constructor <;> intro h x y hxy <;> linarith only [h x y hxy]

variable {f g : ℝ → EReal} {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t x y : ℝ}

def HasExits (L : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → EReal) (s t : ℝ) : Prop :=
  ∀ y : ℝ, ∃ x : ℝ, IsExitPoint f (fun u => L u s y t) x

/-- Lemma B.5(iii) for any pair of ordered maximizers. -/
theorem Quadrangle.exit_comparison (h : Quadrangle L) (hst : s < t)
    (hf : HasExits L f s t) (hg : HasExits L g s t) (hxy : x ≤ y)
    {a b : ℝ} (ha : IsExitPoint f (fun u => L u s y t) a)
    (hb : IsExitPoint g (fun u => L u s x t) b) (hab : a ≤ b) :
    evolve L f s t y - evolve L f s t x ≤ evolve L g s t y - evolve L g s t x := by
  obtain ⟨u,hu⟩ := hf x
  obtain ⟨v,hv⟩ := hg y
  obtain ⟨p,hp,h₁,_⟩ := value_at_exit ha
  obtain ⟨q,hq,h₂,_⟩ := value_at_exit hb
  obtain ⟨_,_,_,h₃⟩ := value_at_exit hu
  obtain ⟨_,_,_,h₄⟩ := value_at_exit hv
  unfold evolve
  rw [h₁,h₂]
  linarith only [h s t hst a b x y hab hxy,h₃ a p hp.ge,h₄ b q hq.ge]

theorem IsUC.finite_value (hf : IsUC f) {x : ℝ} (hx : f x ≠ ⊥) :
    ∃ z : ℝ, f x = z := by
  obtain ⟨_,_,_,_,hu⟩ := hf.upper
  exact ⟨_,(EReal.coe_toReal ((hu x).trans_lt (EReal.coe_lt_top _)).ne hx).symm⟩

/-- Lemma B.5(ii). When the two exits are in the opposite order,
compare the initial data directly at their starting points. -/
theorem Quadrangle.preserve_order (h : Quadrangle L) (hst : s < t)
    (hf : IsUC f) (hg : IsUC g) (he : HasExits L f s t) (he' : HasExits L g s t)
    (ho : UCIncrementOrder f g) (hxy : x ≤ y) :
    evolve L f s t y - evolve L f s t x ≤ evolve L g s t y - evolve L g s t x := by
  obtain ⟨a,ha⟩ := he y
  obtain ⟨b,hb⟩ := he' x
  rcases le_total a b with hab|hab
  · exact h.exit_comparison hst he he' hxy ha hb hab
  obtain ⟨u,hu⟩ := he x
  obtain ⟨v,hv⟩ := he' y
  obtain ⟨p,hp,h₁,_⟩ := value_at_exit ha
  obtain ⟨q,hq,h₂,_⟩ := value_at_exit hb
  obtain ⟨_,_,_,h₃⟩ := value_at_exit hu
  obtain ⟨_,_,_,h₄⟩ := value_at_exit hv
  have h₅ := ho b a hab
  rw [hp,hq,← EReal.coe_add] at h₅
  have hn := EReal.add_ne_bot_iff.mp ((EReal.bot_lt_coe _).trans_le h₅).ne'
  obtain ⟨c,hc⟩ := hf.finite_value hn.1
  obtain ⟨d,hd⟩ := hg.finite_value hn.2
  rw [hc,hd,← EReal.coe_add,EReal.coe_le_coe_iff] at h₅
  unfold evolve
  rw [h₁,h₂]
  linarith only [h₅,h₃ b c hc.ge,h₄ a d hd.ge]

/-- Distinct asymptotic speeds eventually order all output increments
on a compact spatial window. -/
theorem GlobalParabolicBound.eventual_order (h : GlobalParabolicBound L C)
    (hl : SliceContinuous L s) (hq : Quadrangle L)
    (hf : IsUC f) (hg : IsUC g) {a ξ ζ : ℝ} (ha : 0 < a) (hξ : Basin f ξ) (hζ : Basin g ζ)
    (hs : ξ < ζ) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a, x ≤ y →
      evolve L f s t y - evolve L f s t x ≤ evolve L g s t y - evolve L g s t x := by
  have hd : 0 < (ζ-ξ)/2 := by linarith
  filter_upwards [h.forward_exit hf hξ ha hd s,h.forward_exit hg hζ ha hd s,
    Filter.eventually_gt_atTop s] with t ht ht' hst
  have he : HasExits L f s t := fun y => (h.evolve_continuous hf hl).2 t y hst
  have he' : HasExits L g s t := fun y => (h.evolve_continuous hg hl).2 t y hst
  intro x hx y hy hxy
  obtain ⟨u,hu⟩ := he y
  obtain ⟨v,hv⟩ := he' x
  have h₁ := (ht (show u ∈ ExitWindow L f a s t from ⟨y,abs_le.mpr hy,hu⟩)).2
  have h₂ := (ht' (show v ∈ ExitWindow L g a s t from ⟨x,abs_le.mpr hx,hv⟩)).1
  exact hq.exit_comparison hst he he' hxy hu hv (by linarith only [h₁,h₂])

end
end StationaryHorizon
