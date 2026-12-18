import StationaryHorizon.Projective
import Mathlib.MeasureTheory.Measure.Continuity

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Equal laws of the centered variables forbid an upper bound on
any event of positive probability even when the variables are highly dependent. -/
theorem unbounded_of_shift {X : ℝ → Ω → ℝ} {Y : Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ t, IdentDistrib (fun ω => X t ω - t*d) Y P P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t, (n : ℝ) ≤ X t ω := by
  let A (m : ℕ) := Y ⁻¹' Iic (-(m:ℝ))
  have hm : Antitone A := by
    intro i j hij ω hω
    change Y ω ≤ -(j:ℝ) at hω
    exact hω.trans (neg_le_neg (Nat.cast_le.mpr hij))
  have he : (⋂ m, A m) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω hω
    obtain ⟨m, hm'⟩ := exists_nat_gt (-Y ω)
    have hx : Y ω ≤ -(m:ℝ) := mem_iInter.mp hω m
    linarith
  have hc := tendsto_measure_iInter_atTop
    (fun m => (h 0).aemeasurable_snd.nullMeasurableSet_preimage measurableSet_Iic)
    hm ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at hc
  refine ae_all_iff.mpr fun n => ae_iff.mpr (le_antisymm ?_ zero_le)
  refine ge_of_tendsto hc (.of_forall fun m => ?_)
  let t := ((n:ℝ) + m)/d
  change _ ≤ P (Y ⁻¹' Iic (-(m:ℝ)))
  rw [← (h t).measure_mem_eq measurableSet_Iic]
  apply measure_mono
  intro ω hw
  change X t ω - t*d ≤ -(m:ℝ)
  rw [show t*d = (n:ℝ)+m from div_mul_cancel₀ _ hd.ne']
  have hlt : X t ω < n := lt_of_not_ge fun h' => hw ⟨t,h'⟩
  linarith

omit [IsProbabilityMeasure P] in
theorem HorizonLaws.centered_increment (h : HorizonLaws P G) (x y t : ℝ) :
    IdentDistrib (fun ω => G ω t y - G ω t x - t*(2*(y-x)))
      (fun ω => G ω 0 y - G ω 0 x) P P := by
  obtain ⟨μ, _, hb, hu⟩ := h.marginal t
  obtain ⟨ν, _, hc, hv⟩ := h.marginal 0
  have hc' : is_two_sided_brownian_with_drift Subtype.val ν
      ((1:ℝ)^2*1*2) (1*1*(2*t)+ -(2*t)) := by simpa using hc
  have hp := affine_preserving one_pos one_pos 0 _ hb hc'
  have he (a : ℝ) : Measurable (fun f : PinnedPath => f a) :=
    (ContinuousMap.measurable_eval a).comp measurable_subtype_coe
  have hi := ((hp.hasLaw.comp hu).identDistrib hv).comp ((he y).sub (he x))
  refine (IdentDistrib.of_ae_eq hi.aemeasurable_fst ?_).symm.trans hi
  filter_upwards with ω
  change affinePath 1 1 0 (-(2*t)) (G ω t) y -
    affinePath 1 1 0 (-(2*t)) (G ω t) x = G ω t y - G ω t x - t*(2*(y-x))
  rw [affinePath_apply, affinePath_apply, one_mul, one_mul, add_zero, add_zero]
  ring_nf

theorem HorizonLaws.increment_limits (h : HorizonLaws P G)
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val)) {x y : ℝ} (hxy : x < y) :
    ∀ᵐ ω ∂P, Tendsto (fun t => G ω t y - G ω t x) atTop atTop ∧
      Tendsto (fun t => G ω t y - G ω t x) atBot atBot := by
  let d := 2*(y-x)
  have hd : 0 < d := by unfold d; linarith
  have ht := unbounded_of_shift (X := fun t ω => G ω t y - G ω t x) hd
    (h.centered_increment x y)
  have hb := unbounded_of_shift (P := P) (X := fun t ω => -(G ω (-t) y - G ω (-t) x))
    (Y := fun ω => -(G ω 0 y - G ω 0 x)) hd (fun t => by
      have hi := (h.centered_increment x y (-t)).comp measurable_neg
      refine (IdentDistrib.of_ae_eq hi.aemeasurable_fst ?_).symm.trans hi
      filter_upwards with ω
      change -(G ω (-t) y - G ω (-t) x - -t*d) = -(G ω (-t) y - G ω (-t) x) - t*d
      ring)
  filter_upwards [ht, hb, h.order hc] with ω h₁ h₂ ho
  constructor
  · refine tendsto_atTop.mpr fun z => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt z
    obtain ⟨t, htn⟩ := h₁ n
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hn.le.trans (htn.trans (ho _ _ hu x y hxy.le))
  · refine tendsto_atBot.mpr fun z => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-z)
    obtain ⟨t, htn⟩ := h₂ n
    filter_upwards [eventually_le_atBot (-t)] with u hu
    exact (ho _ _ hu x y hxy.le).trans (by linarith only [hn, htn])

/-- The divergence part of Theorem D.5(vii) on a single event. Increments
of the difference with direction zero are ordered under interval inclusion
for positive directions, with the order reversed for negative directions. -/
theorem HorizonLaws.all_increment_limits (h : HorizonLaws P G)
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ, x < y →
      Monotone (fun t => G ω t y - G ω t x) ∧
      Tendsto (fun t => G ω t y - G ω t x) atTop atTop ∧
      Tendsto (fun t => G ω t y - G ω t x) atBot atBot := by
  have hr : ∀ᵐ ω ∂P, ∀ a b : ℚ, (a : ℝ) < b →
      Tendsto (fun t => G ω t b - G ω t a) atTop atTop ∧
      Tendsto (fun t => G ω t b - G ω t a) atBot atBot := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : (a : ℝ) < b
    · exact (h.increment_limits hc hab).mono fun _ hw _ => hw
    · exact .of_forall fun _ he => (hab he).elim
  filter_upwards [hr, h.order hc] with ω hw ho
  intro x y hxy
  obtain ⟨a, ha, hay⟩ := exists_rat_btwn hxy
  obtain ⟨b, hab, hb⟩ := exists_rat_btwn hay
  obtain ⟨ht, hu⟩ := hw a b hab
  let C := G ω 0 y - G ω 0 b + (G ω 0 a - G ω 0 x)
  refine ⟨fun _ _ he => ho _ _ he _ _ hxy.le, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun z => ?_
    filter_upwards [eventually_ge_atTop 0, ht.eventually (eventually_ge_atTop (z-C))] with t ht' hz
    dsimp only [C] at hz
    linarith only [hz, ho _ _ ht' x a ha.le, ho _ _ ht' b y hb.le]
  · refine tendsto_atBot.mpr fun z => ?_
    filter_upwards [eventually_le_atBot 0, hu.eventually (eventually_le_atBot (z-C))] with t ht' hz
    dsimp only [C] at hz
    linarith only [hz, ho _ _ ht' x a ha.le, ho _ _ ht' b y hb.le]

end StationaryHorizon
