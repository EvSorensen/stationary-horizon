import StationaryHorizon.SignIntegral
import StationaryHorizon.CrossingUniform
import StationaryHorizon.Law

open PathLaws MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace StationaryHorizon

noncomputable section

def localRestriction (T : ℝ≥0) (w : WienerPath) : C(Iic T, ℝ) :=
  ⟨fun u => w u.val,w.continuous.comp continuous_subtype_val⟩

theorem localRestriction_measurable (T : ℝ≥0) : Measurable (localRestriction T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

/-- Tanaka normalization. On every compact time interval the law
is that of twice the symmetric local time at zero of a standard
Brownian motion. The negative sign is included in the integral. -/
def NormalizedLocalTimeLaw (μ : Measure WienerPath) : Prop :=
  ∀ T : ℝ≥0, ∃ I : Iic T → WienerPath → ℝ, IsSignIntegral T I ∧
    ∃ L : WienerPath → C(Iic T, ℝ), HasLaw L (μ.map (localRestriction T)) wiener ∧
      ∀ᵐ w ∂wiener, ∀ u : Iic T, L w u = 2 * (|w u| + I u w)

theorem tanaka_record_limit {T : ℝ≥0} {w : WienerPath} (hw : w 0 = 0)
    (I : Iic T → ℝ) (L : C(Iic T, ℝ)) (hl : ∀ u : Iic T, L u = 2*(|w u|+I u))
    (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (hi : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ u : Iic T,
      ‖signPath (p n) w u - I u‖ < ε) :
    Tendsto (fun n => localRestriction T (recordPath (driftDriver 0 (signPath (p n) w))))
      atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : 0 < ε/8 := by positivity
  filter_upwards [hi _ hs,crossingSum_uniform p hp w hw _ hs] with n hn hc
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε/2 by positivity)).mpr ?_)
    (half_lt_self hε)
  intro u
  change dist (recordPath (driftDriver 0 (signPath (p n) w)) u) (L u) ≤ _
  rw [Real.dist_eq,double_record,hl]
  have he := hn u
  rw [Real.norm_eq_abs,abs_lt] at he
  have hd := abs_le.mp (hc u)
  unfold crossingSum at hd
  rw [abs_le]
  constructor <;> linarith

end
end StationaryHorizon
