import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic

open Set MeasureTheory
open scoped Topology

namespace StationaryHorizon

/-- The support of the Stieltjes measure is the set of local
variation. Half-open intervals also work when the function has jumps. -/
theorem stieltjes_support (f : StieltjesFunction ℝ) :
    f.measure.support = {x | ∀ ε > 0, f (x-ε) < f (x+ε)} := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hh ε hε
    have hp := hh (Ioc (x-ε) (x+ε))
      (Ioc_mem_nhds (sub_lt_self x hε) (lt_add_of_pos_right x hε))
    rwa [f.measure_Ioc,ENNReal.ofReal_pos,sub_pos] at hp
  · intro hh U hU
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
    have hs : Ioc (x-ε/2) (x+ε/2) ⊆ U := by
      apply Subset.trans _ he
      rw [Real.ball_eq_Ioo]
      rintro y ⟨hy,hz⟩
      constructor <;> linarith
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [f.measure_Ioc,ENNReal.ofReal_pos,sub_pos]
    exact hh _ (half_pos hε)

end StationaryHorizon
