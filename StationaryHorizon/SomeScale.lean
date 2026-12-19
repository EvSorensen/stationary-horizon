import StationaryHorizon.ExpectedJumps
import StationaryHorizon.Divergence

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- If each bad event dominates the probability of a fixed failure and
the bad events eventually cease almost surely, that failure is null. -/
theorem null_of_eventually_absent {E : Set Ω} {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hp : ∀ n, P E ≤ P (A n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) : P E = 0 := by
  let B (n : ℕ) := ⋃ m ≥ n, A m
  have hb (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hm m
  have ha : Antitone B := fun _ _ h _ hw => by
    obtain ⟨m,hm,hw⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨m,h.trans hm,hw⟩
  have hn : P (⋂ n, B n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp he)
    intro ω hw hω
    obtain ⟨n,hn⟩ := eventually_atTop.1 hω
    obtain ⟨m,hmm,hm'⟩ := mem_iUnion₂.mp (mem_iInter.mp hw n)
    exact hn m hmm hm'
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hb n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hn] at ht
  refine le_antisymm (ge_of_tendsto ht (.of_forall fun n => (hp n).trans (measure_mono ?_))) zero_le
  exact fun _ h => mem_iUnion₂.mpr ⟨n,le_rfl,h⟩

variable (h : HorizonLaws P G) (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))

include h hm hd

/-- A statement about shrinking or growing direction intervals at fixed
spatial scale gives a statement at some spatial scale for fixed directions. -/
theorem HorizonLaws.some_scale {a b : ℝ} (hab : a < b) (x y : ℝ) {S : Set ℝ}
    (hs : MeasurableSet S) (hi : ∀ c z : ℝ, 0 < c → c*z ∈ S → z ∈ S)
    {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, directionIncrement G x y ω (v n) -
      directionIncrement G x y ω 0 ∈ S) :
    ∀ᵐ ω ∂P, ∃ r : ℝ, 0 < r ∧ directionIncrement G (r*x) (r*y) ω b -
      directionIncrement G (r*x) (r*y) ω a ∈ S := by
  let A (n : ℕ) := {ω | directionIncrement G x y ω (v n) -
    directionIncrement G x y ω 0 ∈ S}ᶜ
  have ha (n : ℕ) : MeasurableSet (A n) := (((measurable_directionIncrement hm x y (v n)).sub
    (measurable_directionIncrement hm x y 0)) hs).compl
  refine ae_iff.mpr (null_of_eventually_absent ha (fun n => ?_) ?_)
  · let c := (b-a)/v n
    have hc : 0 < c := div_pos (sub_pos.mpr hab) (hv n)
    obtain ⟨Y, _, hl, hy⟩ := h.scaling hm hd hc (a/c)
    have hev (t z : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val t z) :=
      (ContinuousMap.measurable_eval _).comp (measurable_eval t)
    have hr := (hl.comp (((hev (v n) y).sub (hev (v n) x)).sub
      ((hev 0 y).sub (hev 0 x)))).measure_mem_eq hs.compl
    change P {ω | ((Y ω).val (v n) y - (Y ω).val (v n) x) -
      ((Y ω).val 0 y - (Y ω).val 0 x) ∉ S} = P (A n) at hr
    rw [← hr]
    apply measure_mono
    intro ω hw hω
    have h₀ : c*(0+a/c) = a := by rw [zero_add, mul_div_cancel₀ _ hc.ne']
    have h₁ : c*(v n+a/c) = b := by
      rw [mul_add, mul_div_cancel₀ _ hc.ne', show c*v n = b-a from div_mul_cancel₀ _ (hv n).ne']
      ring
    refine hw ⟨(c^2)⁻¹, by positivity, hi c _ hc ?_⟩
    simp only [hy,h₀,h₁] at hω
    unfold directionIncrement
    convert hω using 1
    ring
  · filter_upwards [he] with ω hω
    exact hω.mono fun _ hn hh => hh hn

end
end StationaryHorizon
