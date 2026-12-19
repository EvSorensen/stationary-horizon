import StationaryHorizon.History

open MeasureTheory ProbabilityTheory PathLaws.DL

namespace StationaryHorizon

noncomputable section

variable {n : ℕ} {τ : Fin (n+2) → ℝ}

def extendHistory (w : (Fin (n+1) → YState) × SheetField) :=
  (w.1, updateY (w.1 (Fin.last n),w.2))

theorem measurable_extendHistory : Measurable (extendHistory (n := n)) :=
  measurable_fst.prodMk (measurable_updateY.comp
    (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd))

/-- Finite-time Markov identity on Y. The joint law of the whole history
and the next state is obtained by sampling an independent sheet of the
elapsed duration and applying the transition to the last observed state. -/
theorem markov_history {P : ProbabilityMeasure LandscapeField}
    {σ : ProbabilityMeasure SheetField} (hp : IsContinuumLandscapeLaw σ P)
    (hr : ∀ᵐ g ∂P.toMeasure, RegularLandscape g)
    (ht : StrictMono τ) (u : YState) :
    P.toMeasure.map (fun g => (yHistory τ u g, yFlow g u (τ 0) (τ (Fin.last n).succ))) =
      ((P.toMeasure.map (yHistory τ u)).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet
          (τ (Fin.last n).succ - τ (Fin.last n).castSucc)
          (sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr (le_refl (Fin.last n)))))))).map extendHistory := by
  let i := Fin.last n
  have he := independent_next_slab hp hr ht u
  have hm : Measurable (adjacentSlab ht i) := measurable_slab _
  have hh := measurable_yHistory τ u
  have h₁ := he.map_prod_eq_prod_map_map hh.aemeasurable hm.aemeasurable
  have h₂ : P.toMeasure.map (adjacentSlab ht i) = _ :=
    hp.1 _ _ (ht (Fin.castSucc_lt_succ_iff.mpr (le_refl i)))
  rw [← h₂,← h₁,Measure.map_map measurable_extendHistory (hh.prodMk hm)]
  apply Measure.map_congr
  filter_upwards [hr] with g hg
  have hst := ht (Fin.castSucc_lt_succ_iff.mpr (le_refl i))
  have h := hg.flow u (ht.monotone (Fin.zero_le i.castSucc)) hst.le
  rw [yFlow,dite_eq_left hst] at h
  exact Prod.ext rfl h.symm

end
end StationaryHorizon
