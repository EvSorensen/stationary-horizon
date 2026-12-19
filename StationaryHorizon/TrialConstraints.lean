import StationaryHorizon.RecordWedge
import StationaryHorizon.CellRadius
import StationaryHorizon.CellTrial

open MeasureTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

variable {j : Bool} {n : ℕ}

theorem trial_constraints {c p q : FourW} (hq₁ : q.1.1 0 = 0) (hq₂ : q.2.1 0 = 0)
    (h : trialMap (c,p,q) ∈ cellTrial n j) :
    wedgePair j p ∈ wedge (cellRadius c) 2 n ∧ rightPath q ∈ survives n (cellRadius c) := by
  obtain ⟨t,ht⟩ := h
  have he (v : ℝ≥0) (hv : v ≤ n) :
      p.1.1 v - p.1.2 v ≤ c.1.2 t - c.1.1 t ∧
      -p.1.2 v - pickLine j p.2 v ≤ c.1.2 t + pickLine j c.2 t ∧
      (c.1.1 1 + q.1.1 v) + (c.2.1 1 + q.2.1 v) ≤ c.1.1 t + c.2.1 t := by
    cases j <;> simpa only [pickLine,Bool.false_eq_true,↓reduceIte,trialMap,quadRestart,
      pairRestart,restart_below t.property.2,restart_above _ _ _ hq₁,
      restart_above _ _ _ hq₂] using ht v hv
  have hb (w : WienerPath) := abs_le.mp (unitSize_abs w t.property.2)
  have h₁ := unitSize_nonneg c.1.1
  have h₂ := unitSize_nonneg c.1.2
  have h₃ := unitSize_nonneg c.2.1
  have h₄ := unitSize_nonneg c.2.2
  refine ⟨wedgePair_mem (cellRadius_pos c) ?_ ?_,rightPath_mem (cellRadius_pos c) ?_⟩
  · intro v hv
    apply (he v hv).1.trans
    unfold cellRadius
    linarith only [h₁,h₂,h₃,h₄,(hb c.1.2).2,(hb c.1.1).1]
  · intro v hv
    apply (he v hv).2.1.trans
    unfold cellRadius
    cases j <;> simp [pickLine] <;>
      linarith only [h₁,h₂,h₃,h₄,(hb c.1.2).2,(hb c.2.1).2,(hb c.2.2).2]
  · intro v hv
    unfold cellRadius
    linarith only [(he v hv).2.2,h₁,h₂,h₃,h₄,(hb c.1.1).2,(hb c.2.1).2,
      (abs_le.mp (unitSize_abs c.1.1 le_rfl)).1,(abs_le.mp (unitSize_abs c.2.1 le_rfl)).1]

theorem trial_constraints_ae (c : FourW) (n : ℕ) (j : Bool) :
    ∀ᵐ p ∂(quadLaw wiener).prod (quadLaw wiener), trialMap (c,p) ∈ cellTrial n j →
      (wedgePair j p.1,rightPath p.2) ∈
        (wedge (cellRadius c) 2 n) ×ˢ (survives n (cellRadius c)) := by
  have hz : ∀ᵐ p ∂doubleWiener, p.1 0 = 0 :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have hw : ∀ᵐ q ∂quadLaw wiener, q.1.1 0 = 0 ∧ q.2.1 0 = 0 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae hz).and
      (measurePreserving_snd.quasiMeasurePreserving.ae hz)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hw] with p hp
  exact trial_constraints hp.1 hp.2

end StationaryHorizon
