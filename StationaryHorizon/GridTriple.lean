import StationaryHorizon.GridInterchange
import StationaryHorizon.GridBurke

open ProbabilityTheory MeasureTheory MeasureTheory.Measure

namespace StationaryHorizon

noncomputable section

variable {ρ α τ : ℝ}

/-- Here the service row is listed first, as in C.7. -/
def gridCross (p : GridPair) : GridPair := gridTransform p.swap

theorem exp_cross (hp : 0 < ρ) (ht : ρ < τ) :
    MeasurePreserving gridCross (gridPairLaw τ ρ) (gridPairLaw ρ τ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  exact (exp_burke_pair hp ht).comp measurePreserving_swap

theorem exp_departure (hp : 0 < ρ) (ht : ρ < τ) :
    MeasurePreserving (fun p : GridPair => gridD p.1 p.2) (gridPairLaw τ ρ) (expGrid ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  exact measurePreserving_fst.comp (exp_cross hp ht)

variable {X : Type} [MeasurableSpace X]

def crossHead (p : GridRow × GridRow × X) : GridRow × GridRow × X :=
  (gridD p.1 p.2.1, gridR p.1 p.2.1, p.2.2)

theorem exp_cross_head (hp : 0 < α) (ht : α < τ) (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving crossHead ((expGrid τ).prod ((expGrid α).prod ν))
      ((expGrid α).prod ((expGrid τ).prod ν)) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  exact (measurePreserving_prodAssoc _ _ _).comp
    (((exp_cross hp ht).prod (MeasurePreserving.id ν)).comp
      (measurePreserving_prodAssoc _ _ _).symm)

theorem exp_interchange (hp : 0 < ρ) (ha : ρ < α) (ht : α < τ) :
    ∀ᵐ p : GridRow × GridRow × GridRow ∂(expGrid τ).prod (gridPairLaw α ρ),
      gridD p.1 (gridD p.2.1 p.2.2) =
        gridD (gridD p.1 p.2.1) (gridD (gridR p.1 p.2.1) p.2.2) := by
  have hα := hp.trans ha
  have hτ := hα.trans ht
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure hα
  have := isProbabilityMeasure_expMeasure hτ
  have hc := exp_cross_head hα ht (expGrid ρ)
  have hm {a b : ℝ} (hb : 0 < b) (hab : b < a) :
      ∀ᵐ q : GridPair ∂gridPairLaw a b,
        GridMean q.1 a ∧ GridMean q.2 b ∧ GridMean (gridD q.1 q.2) b := by
    have := isProbabilityMeasure_expMeasure hb
    have := isProbabilityMeasure_expMeasure (hb.trans hab)
    exact (measurePreserving_fst.quasiMeasurePreserving.ae (exp_grid_mean (hb.trans hab))).and
      ((measurePreserving_snd.quasiMeasurePreserving.ae (exp_grid_mean hb)).and
        ((exp_departure hb hab).quasiMeasurePreserving.ae (exp_grid_mean hb)))
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (exp_grid_mean hτ),
    measurePreserving_snd.quasiMeasurePreserving.ae (hm hp ha),
    (measurePreserving_fst.comp hc).quasiMeasurePreserving.ae (exp_grid_mean hα),
    (measurePreserving_snd.comp hc).quasiMeasurePreserving.ae (hm hp (ha.trans ht))]
    with p hs ⟨hu,hi,hui⟩ hd ⟨hr,_,hri⟩
  exact grid_interchange (grid_stable_of_mean hα ht hu hs)
    (grid_stable_of_mean hp ha hi hu) (grid_stable_of_mean hp (ha.trans ht) hui hs)
    (grid_stable_of_mean hp (ha.trans ht) hi hr) (grid_stable_of_mean hp ha hri hd)

end

end StationaryHorizon
