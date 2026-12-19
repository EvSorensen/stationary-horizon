import StationaryHorizon.IntervalReadout

open PathLaws MeasureTheory ProbabilityTheory Real Set

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)} {L : Ω → ℝ → ℝ}

/-- The same independent Gaussian increment argument works on every
rational interval simultaneously, including either endpoint. -/
theorem unique_interval_max (h : IsTwoSidedBrownianReal B P)
    (hm : Measurable L) (hm' : Measurable (fun ω x => B ω x))
    (hi : IndepFun L (fun ω x => B ω x) P) (m : ℝ) :
    ∀ᵐ ω ∂P, ∀ F : ℝ → ℝ, Continuous F →
      (∀ x, F x = L ω x + √2*B ω x + m*x) → UniqueIntervalMax F := by
  have aux (u v a b : ℚ) : ∀ᵐ ω ∂P, (a:ℝ) < b →
      B ω b - B ω a ≠ intervalReadout u v a b m (L ω,beforeCut a (B ω),afterCut b (B ω)) := by
    by_cases hab : (a:ℝ) < b
    · obtain ⟨hu,hv,hz⟩ := brownian_split h hab
      have ht : Measurable (fun w : ℝ → ℝ => w b - w a) :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      have mp := (before_measurable a).prodMk ((after_measurable b).prodMk ht)
      have hw := avoid_graph hm ((before_measurable a).comp hm')
        ((after_measurable b).comp hm') (ht.comp hm')
        (hi.comp measurable_id mp) hu hv hz (measurable_intervalReadout u v a b m)
      exact hw.mono fun _ hh _ => hh
    exact .of_forall fun _ hh => (hab hh).elim
  filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr fun v =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr (aux u v a)] with ω hw
  intro F hc he u v
  let S := {x | x ∈ Icc (u:ℝ) (v:ℝ) ∧ ∀ y ∈ Icc (u:ℝ) (v:ℝ), F y ≤ F x}
  have hn (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
    obtain ⟨a,hxa,hay⟩ := exists_rat_btwn hxy
    obtain ⟨b,hab,hby⟩ := exists_rat_btwn hay
    exact hw u v a b hab (intervalReadout_eq hc he hx.1 hy.1 hx.2 hy.2 hxa.le hab.le hby.le)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (hn _ _ hy hx)) (le_of_not_gt (hn _ _ hx hy))

end StationaryHorizon
