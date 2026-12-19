import StationaryHorizon.WienerRotation
import StationaryHorizon.FourPaths

open MeasureTheory MeasureTheory.Measure Real

namespace StationaryHorizon

noncomputable section

def pickLine {α : Type} (j : Bool) (p : α × α) := if j then p.2 else p.1

def diagPair (p : WienerPair) : WienerPair :=
  (wienerLine (√2)⁻¹ (-(√2)⁻¹) p,wienerLine (√2)⁻¹ (√2)⁻¹ p)

def wedgePair (j : Bool) (p : Quad WienerPath) : WienerPair :=
  let q := diagPair (p.1.1,pickLine j p.2)
  (wienerLine (√2/√6) (-2/√6) (q.1,p.1.2),q.2)

def rightPath (p : Quad WienerPath) : WienerPath := (diagPair (p.1.1,p.2.1)).2

theorem diagPair_law : MeasurePreserving diagPair doubleWiener doubleWiener := by
  have h : ((√2)⁻¹)^2 + ((√2)⁻¹)^2 = 1 := by
    rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact wiener_rotation (by rw [neg_sq]; exact h) h (by ring)

theorem rightPath_law : MeasurePreserving rightPath (quadLaw wiener) wiener :=
  (measurePreserving_snd (μ := wiener) (ν := wiener)).comp
    (diagPair_law.comp ((measurePreserving_fst (μ := doubleWiener) (ν := doubleWiener)).comp
      (crossSwap_law wiener wiener wiener wiener)))

theorem wedgePair_law (j : Bool) :
    MeasurePreserving (wedgePair j) (quadLaw wiener) doubleWiener := by
  have hp : MeasurePreserving (pickLine j) doubleWiener wiener := by
    cases j
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hx := (MeasurePreserving.id doubleWiener).prod hp
  have k := measurePreserving_prodAssoc wiener wiener wiener
  have tr := k.symm.comp (((MeasurePreserving.id wiener).prod
    (measurePreserving_swap (μ := wiener) (ν := wiener))).comp k)
  have hw : (√2/√6)^2 + (-2/√6)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  exact ((wienerLine_law hw).prod (MeasurePreserving.id wiener)).comp
    (tr.comp ((diagPair_law.prod (MeasurePreserving.id wiener)).comp (tr.comp hx)))

end
end StationaryHorizon
