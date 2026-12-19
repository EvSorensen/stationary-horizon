import StationaryHorizon.CrossingClose
import PathLaws.StochasticIntegral.Ito.DeterministicLimits

open PathLaws Set Filter
open scoped NNReal Topology

namespace StationaryHorizon

theorem crossingSum_uniform {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (w : WienerPath) (hw : w 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Iic T,
      |crossingSum (p n) w u - recordValue (signPath (p n) w) u| ≤ ε := by
  have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous w.continuous.continuousOn) ε hε
  have hh : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hp
  filter_upwards [hh.eventually_lt_const hδ] with n hn
  refine crossingSum_close hw hε.le ?_
  intro k v hv
  let l := ((p n).point k.castSucc).val
  let r := ((p n).point k.succ).val
  have hl : l ≤ v := hv.1
  have hr : v ≤ r := hv.2
  have hle : v-l ≤ (p n).mesh :=
    (tsub_le_tsub_right hr l).trans (Finset.le_sup (s := Finset.univ)
      (f := fun i : Fin (p n).count =>
        ((p n).point i.succ).val - ((p n).point i.castSucc).val) (Finset.mem_univ k))
  have hh' := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_sub hl] at hh'
  have hd' : dist v l < δ := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hl))]
    exact hh'.trans_lt hn
  have hdist := hd v (show v ∈ Iic T from
    hr.trans ((p n).point k.succ).property) l ((p n).point k.castSucc).property hd'
  rw [Real.dist_eq] at hdist
  exact hdist.le

theorem double_record (w : WienerPath) (u : ℝ≥0) :
    recordPath (driftDriver 0 w) u = 2 * recordValue w u := by
  change recordValue (driftDriver 0 w) u = _
  apply le_antisymm
  · apply (recordValue_le _ _ _).mpr
    intro t ht
    change 2 * w t + 0 * (t:ℝ) ≤ _
    linarith only [le_recordValue w ht]
  · have he : recordValue w u ≤ recordValue (driftDriver 0 w) u / 2 := by
      apply (recordValue_le _ _ _).mpr
      intro t ht
      have hh := le_recordValue (driftDriver 0 w) ht
      change 2 * w t + 0 * (t:ℝ) ≤ _ at hh
      linarith only [hh]
    linarith only [he]

end StationaryHorizon
