import StationaryHorizon.UniqueBrownianMax
import StationaryHorizon.IsolatedSites

open Set MeasureTheory ProbabilityTheory Real PathLaws

namespace StationaryHorizon

noncomputable section

def clipTo (u v x : ℝ) := max u (min x v)

def intervalReadout (u v a b m : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
  tieReadout a b 0 ((fun x => p.1 (clipTo u v x) + m * clipTo u v x),
    p.2.1 ∘ clipTo u v,p.2.2 ∘ clipTo u v)

theorem measurable_intervalReadout (u v a b m : ℝ) :
    Measurable (intervalReadout u v a b m) := by
  apply (measurable_tieReadout a b 0).comp
  exact (Measurable.of_eval fun _ =>
    ((measurable_pi_apply _).comp measurable_fst).add measurable_const).prodMk
      ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp
        (measurable_fst.comp measurable_snd)).prodMk
        (Measurable.of_eval fun _ => (measurable_pi_apply _).comp
          (measurable_snd.comp measurable_snd)))

variable {a b u v m x y : ℝ}

theorem intervalReadout_eq {F w k : ℝ → ℝ} (hc : Continuous F)
    (he : ∀ t, F t = k t + √2*w t + m*t)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hx' : ∀ z ∈ Icc u v, F z ≤ F x) (hy' : ∀ z ∈ Icc u v, F z ≤ F y)
    (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
    w b - w a = intervalReadout u v a b m (k,beforeCut a w,afterCut b w) := by
  let r := clipTo u v
  have hr : Continuous r := by unfold r clipTo; fun_prop
  have hr' : Monotone r := fun _ _ ht => max_le_max le_rfl (min_le_min ht le_rfl)
  have hI (z) : r z ∈ Icc u v :=
    ⟨le_max_left _ _,max_le (hx.1.trans hx.2) (min_le_right _ _)⟩
  have idr {t : ℝ} (ht : t ∈ Icc u v) : r t = t := by
    exact (congrArg (max u) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  have ra := idr (show a ∈ Icc u v from ⟨hx.1.trans ha,(hab.trans hb).trans hy.2⟩)
  have rb := idr (show b ∈ Icc u v from ⟨(hx.1.trans ha).trans hab,hb.trans hy.2⟩)
  have h₁ : beforeCut a (w ∘ r) = beforeCut a w ∘ r := by
    funext z
    simp only [beforeCut,Function.comp_apply,hr'.map_min,ra]
  have h₂ : afterCut b (w ∘ r) = afterCut b w ∘ r := by
    funext z
    simp only [afterCut,Function.comp_apply,hr'.map_max,rb]
  have hw : ∀ z, (F ∘ r) z = (k (r z) + m * r z) + √2*(w ∘ r) z + 0*z := by
    intro z
    simp only [Function.comp_apply,he]
    ring
  have hm {t} (ht : t ∈ Icc u v) (ht' : ∀ z ∈ Icc u v, F z ≤ F t) :
      t ∈ maximizers (F ∘ r) := by
    intro z
    simp only [Function.comp_apply,idr ht]
    exact ht' _ (hI z)
  have eq := tieReadout_eq (w := w ∘ r) (k := fun z => k (r z) + m * r z)
    (hc.comp hr) hw (hm hx hx') (hm hy hy') ha hb
  rw [h₁,h₂,Function.comp_apply,Function.comp_apply,ra,rb] at eq
  exact eq

end
end StationaryHorizon
