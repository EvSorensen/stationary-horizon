module

public import StationaryHorizon.ProfileScaling
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues Filter Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ → PinnedPath}

/-- The finite-dimensional Brownian queue prescription, with the paper's
drift and variance normalization. -/
def HorizonLaws (P : Measure Ω) (G : Ω → ℝ → PinnedPath) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), StrictMono a →
    ∃ ν : Fin n → Measure PinnedPath, (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i)) ∧
      HasLaw (fun ω i => G ω (a i)) (profileLaw ν) P

theorem profileLaw_order {n : ℕ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)] {a : Fin n → ℝ} (ha : StrictMono a)
    (hb : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    {i j : Fin n} (hij : i < j) :
    ∀ᵐ p ∂profileLaw ν, ∀ x y : ℝ, x ≤ y → p i y - p i x ≤ p j y - p j x := by
  have hm : MeasurableSet {p : Fin n → PinnedPath |
      ∀ x y : ℝ, x ≤ y → p i y - p i x ≤ p j y - p j x} := by
    have he (k : Fin n) (z : ℝ) : Continuous (fun p : Fin n → PinnedPath => p k z) :=
      (continuous_eval_const z).comp (continuous_subtype_val.comp (continuous_apply k))
    simp only [ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le ((he i y).sub (he i x)) ((he j y).sub (he j x))).measurableSet
  have hsl : ∀ᵐ p ∂Measure.pi ν, ∀ i, has_left_slope (p i) (2*a i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval ν i).quasiMeasurePreserving.ae
      (brownian_slope (hb i))
  refine (ae_map_iff (measurable_horizon n).aemeasurable hm).mpr ?_
  filter_upwards [hsl] with p hp
  have hmono : StrictMono (fun i => 2*a i) := fun _ _ h => mul_lt_mul_of_pos_left (ha h) two_pos
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  · exact (horizon_order hmono hp).2 i j hij x y hxy

theorem HorizonLaws.pair_order (h : HorizonLaws P G) {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ, x ≤ y → G ω s y - G ω s x ≤ G ω t y - G ω t x := by
  let a : Fin 2 → ℝ := ![s,t]
  have ha : StrictMono a := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    rw [hi, hj]
    exact hst
  obtain ⟨ν, hp, hb, hl⟩ := h 2 a ha
  let _ (i : Fin 2) := hp i
  have ho := profileLaw_order ha hb (show (0 : Fin 2) < 1 by decide)
  have hx := hl.map_eq
  rw [← hx] at ho
  exact ae_of_ae_map hl.aemeasurable ho

/-- Pairwise order holds simultaneously for the uncountable family by
right continuity from the rational directions. -/
theorem HorizonLaws.order (h : HorizonLaws P G)
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y →
      G ω s y - G ω s x ≤ G ω t y - G ω t x := by
  have hrat : ∀ᵐ ω ∂P, ∀ s t : ℚ, (s : ℝ) < t → ∀ x y : ℝ, x ≤ y →
      G ω s y - G ω s x ≤ G ω t y - G ω t x := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ?_
    by_cases hst : (s : ℝ) < t
    · exact (h.pair_order hst).mono fun _ hw _ => hw
    · exact .of_forall fun _ hs => (hst hs).elim
  filter_upwards [hrat] with ω hw
  intro s t hst x y hxy
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have seq (v : ℝ) := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) v
  obtain ⟨u, _, hu, htu⟩ := seq s
  obtain ⟨v, _, hv, htv⟩ := seq t
  have ht (z : ℝ) (w : ℕ → ℚ) (hw : ∀ k, z < (w k : ℝ))
      (htw : Tendsto (fun k => (w k : ℝ)) atTop (𝓝 z)) :
      Tendsto (fun k => G ω (w k) y - G ω (w k) x) atTop (𝓝 (G ω z y - G ω z x)) := by
    have hp := ((hc ω).isRightContinuous z).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htw, .of_forall hw⟩)
    exact (((continuous_eval_const y).tendsto _).comp hp).sub
      (((continuous_eval_const x).tendsto _).comp hp)
  refine le_of_tendsto_of_tendsto (ht s u hu htu) (ht t v hv htv) ?_
  filter_upwards [htu.eventually (gt_mem_nhds hst)] with k hk
  exact hw (u k) (v k) (lt_trans hk (hv k)) x y hxy

end StationaryHorizon
