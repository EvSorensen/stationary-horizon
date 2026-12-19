import StationaryHorizon.AvoidGraph
import StationaryHorizon.BrownianSplit
import StationaryHorizon.CutMaximum

open PathLaws MeasureTheory ProbabilityTheory Real Set

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)} {L : Ω → ℝ → ℝ} {a b : ℝ}

def tieReadout (a b m : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
  (cutMaximum (fun y => min y a) m (p.1,p.2.1) -
    cutMaximum (fun y => max y b) m (p.1,p.2.2)) / √2

theorem measurable_tieReadout (a b m : ℝ) : Measurable (tieReadout a b m) :=
  (((measurable_cutMaximum _ m).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    ((measurable_cutMaximum _ m).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).div_const _

theorem tieReadout_eq {F w k : ℝ → ℝ} {m x y : ℝ} (hc : Continuous F)
    (he : ∀ t, F t = k t + √2*w t + m*t)
    (hx : x ∈ maximizers F) (hy : y ∈ maximizers F) (ha : x ≤ a) (hb : b ≤ y) :
    w b - w a = tieReadout a b m (k,beforeCut a w,afterCut b w) := by
  have h₁ := cutMaximum_eq (r := fun z => min z a) (w := beforeCut a w)
    (c := w a) (by fun_prop) hc he (fun z => by simp [beforeCut]) hx (min_eq_left ha)
  have h₂ := cutMaximum_eq (r := fun z => max z b) (w := afterCut b w)
    (c := w b) (by fun_prop) hc he (fun z => by simp [afterCut]) hy (max_eq_left hb)
  unfold tieReadout
  dsimp only
  rw [h₁,h₂,le_antisymm (hy x) (hx y)]
  apply (eq_div_iff (by positivity : √2 ≠ 0)).mpr
  ring

/-- Adding independent Brownian noise with drift makes an attained
maximum unique. No differentiability of the background is needed. -/
theorem unique_brownian_max (h : IsTwoSidedBrownianReal B P)
    (hm : Measurable L) (hm' : Measurable (fun ω x => B ω x))
    (hi : IndepFun L (fun ω x => B ω x) P) (m : ℝ) :
    ∀ᵐ ω ∂P, ∀ F : ℝ → ℝ, Continuous F →
      (∀ x, F x = L ω x + √2*B ω x + m*x) → (maximizers F).Subsingleton := by
  have aux (a b : ℚ) : ∀ᵐ ω ∂P, (a:ℝ) < b →
      B ω b - B ω a ≠ tieReadout a b m (L ω,beforeCut a (B ω),afterCut b (B ω)) := by
    by_cases hab : (a:ℝ) < b
    · obtain ⟨hu,hv,hz⟩ := brownian_split h hab
      have ht : Measurable (fun w : ℝ → ℝ => w b - w a) :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      have mp := (before_measurable a).prodMk ((after_measurable b).prodMk ht)
      have hw := avoid_graph hm ((before_measurable a).comp hm')
        ((after_measurable b).comp hm') (ht.comp hm')
        (hi.comp measurable_id mp) hu hv hz (measurable_tieReadout a b m)
      exact hw.mono fun _ hh _ => hh
    exact .of_forall fun _ hh => (hab hh).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (aux a)] with ω hw
  intro F hc he
  have hn (x y : ℝ) (hx : x ∈ maximizers F) (hy : y ∈ maximizers F) (hxy : x < y) : False := by
    obtain ⟨a,hxa,hay⟩ := exists_rat_btwn hxy
    obtain ⟨b,hab,hby⟩ := exists_rat_btwn hay
    exact hw a b hab (tieReadout_eq hc he hx hy hxa.le hby.le)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (hn _ _ hy hx)) (le_of_not_gt (hn _ _ hx hy))

end
end StationaryHorizon
