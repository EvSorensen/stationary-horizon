import StationaryHorizon.MarkTest

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace StationaryHorizon

theorem record_drift_mono (w : WienerPath) {a b : ℝ} (hab : a ≤ b) (t : ℝ≥0) :
    recordPath (driftDriver a w) t ≤ recordPath (driftDriver b w) t := by
  apply (recordValue_le _ _ _).mpr
  intro u hu
  refine le_trans ?_ (le_recordValue (driftDriver b w) hu)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hab u.2)

theorem MarkTest.lower {A : Set WienerPath} (h : MarkTest A) {v w : WienerPath}
    (he : ∀ t, v t ≤ w t) (hw : w ∈ A) : v ∈ A := by
  induction h with
  | all => trivial
  | threshold t _ => exact (he t).trans_lt hw
  | inter _ _ h₁ h₂ => exact ⟨h₁ hw.1,h₂ hw.2⟩

theorem MarkTest.drift_eventually {A : Set WienerPath} (h : MarkTest A)
    (w : WienerPath) {α : ℕ → ℝ} (ha : Tendsto α atTop (𝓝 0)) (hp : ∀ n, 0 ≤ α n)
    (hw : recordPath (driftDriver 0 w) ∈ A) :
    ∀ᶠ n in atTop, recordPath (driftDriver (α n) w) ∈ A := by
  induction h with
  | all => exact .of_forall fun n => mem_univ _
  | inter _ _ h₁ h₂ => exact (h₁ hw.1).and (h₂ hw.2)
  | threshold t z =>
    have ht : Tendsto (fun n => recordValue (driftDriver 0 w) t + α n * (t:ℝ)) atTop
        (𝓝 (recordValue (driftDriver 0 w) t)) := by
      simpa using (tendsto_const_nhds (x := recordValue (driftDriver 0 w) t)).add
        (ha.mul_const (t:ℝ))
    have hl : recordValue (driftDriver 0 w) t < z := hw
    filter_upwards [ht.eventually (gt_mem_nhds hl)] with n hn
    apply lt_of_le_of_lt _ hn
    apply (recordValue_le _ _ _).mpr
    intro s hs
    have hb := le_recordValue (driftDriver 0 w) hs
    change 2*w s + 0*(s:ℝ) ≤ _ at hb
    change 2*w s + α n*(s:ℝ) ≤ _
    linarith only [hb,mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (hp n)]

theorem MarkTest.restart_limit {A : Set WienerPath} (h : MarkTest A)
    {α : ℕ → ℝ} (ha : Tendsto α atTop (𝓝 0)) (hm : Antitone α) (hp : ∀ n, 0 ≤ α n) :
    Tendsto (fun n => restartLaw (α n) A) atTop (𝓝 (restartLaw 0 A)) := by
  let F := fun a => (recordPath ∘ driftDriver a) ⁻¹' A
  have he (a : ℝ) : restartLaw a A = wiener (F a) :=
    Measure.map_apply (recordPath_measurable.comp (measurable_driftDriver _)) h.measurable
  have hmono : Monotone (fun n => F (α n)) :=
    fun _ _ hij w hw => h.lower (record_drift_mono w (hm hij)) hw
  have hu : ⋃ n, F (α n) = F 0 := by
    ext w
    rw [mem_iUnion]
    exact ⟨fun ⟨n,hn⟩ => h.lower (record_drift_mono w (hp n)) hn,
      fun hw => (h.drift_eventually w ha hp hw).exists⟩
  simp_rw [he]
  rw [← hu]
  exact tendsto_measure_iUnion_atTop hmono

end StationaryHorizon
