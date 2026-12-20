module

public import StationaryHorizon.SheetDirection
public import PathLaws.Frozen.KH.Cadlag.IsCadlagOfPointwiseOneSidedLimits
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.EqOfRationalFiniteEvalMapEq
public import PathLaws.Frozen.KH.Cadlag.MeasurableIffEval
public import PathLaws.Frozen.KH.Cadlag.MeasurableEval

@[expose] public section

open Filter Set PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon.OrderedFamily

variable {L : C(ℝ × ℝ, ℝ)} {G : ℝ → PinnedPath}

/-- Evolution preserves càdlàg dependence on the direction. The exceptional
directions need no separate conditioning, since the same two outer profiles
work throughout a direction interval. -/
theorem output_cadlag (h : OrderedFamily L G) (hc : IsCadlag (fun t => (G t).val)) :
    IsCadlag h.output := by
  have hleft (t : ℝ) : ∃ H : C(ℝ, ℝ), ∀ x, Tendsto (fun u => h.output u x)
      (𝓝[<] t) (𝓝 (H x)) := by
    obtain ⟨g, hg⟩ := hc.tendsto_nhdsLT t
    have hg0 : g 0 = 0 := by
      have h₀ : Tendsto (fun u => G u 0) (𝓝[<] t) (𝓝 (g 0)) :=
        ((continuous_eval_const 0).tendsto _).comp hg
      rw [show (fun u => G u 0) = fun _ => (0:ℝ) from funext fun u => (G u).2] at h₀
      exact tendsto_nhds_unique h₀ tendsto_const_nhds
    obtain ⟨hp, ht⟩ := h.output_limit (t := t) (p := ⟨g,hg0⟩) nhdsWithin_le_nhds hg
    exact ⟨hp.evolve h.kernel, ht⟩
  choose H hH using hleft
  refine (isCadlag_of_pointwise_one_sided_limits h.output H ?_ ?_ ?_ hH).1
  · intro i
    exact sub_self (sheetHeight L (G i) 0)
  · exact fun _ _ hij => h.output_mono hij
  · intro t x
    exact (h.output_limit (t := t) (p := G t) nhdsWithin_le_nhds
      (hc.isRightContinuous t)).2 x

end StationaryHorizon.OrderedFamily

open Filter Set MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cadlag path laws are determined by the finite lists of strictly
increasing directions used in the Brownian queue definition. -/
theorem cadlag_law {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : Ω → CadlagPath C(ℝ, ℝ)} {Y : Ω' → CadlagPath C(ℝ, ℝ)}
    (hx : Measurable X) (hy : Measurable Y)
    (hf : ∀ (n : ℕ) (a : Fin n → ℝ), StrictMono a →
      IdentDistrib (fun ω i => (X ω).val (a i)) (fun ω i => (Y ω).val (a i)) P Q) :
    IdentDistrib X Y P Q := by
  refine ⟨hx.aemeasurable, hy.aemeasurable, ?_⟩
  apply eq_of_rationalFiniteEval_map_eq
  intro A
  let e := A.orderIsoOfFin rfl
  let a (i : Fin A.card) := ((e i).val : ℝ)
  have ha : StrictMono a := by
    intro i j hij
    exact Rat.cast_lt.mpr (show (e i).val < (e j).val from e.strictMono hij)
  have hr := (hf _ a ha).comp (Measurable.of_eval fun q : A => measurable_pi_apply (e.symm q))
  have hm : Measurable (rationalFiniteEval (E := C(ℝ, ℝ)) A) :=
    Measurable.of_eval fun q => measurable_eval (q.val : ℝ)
  rw [Measure.map_map hm hx, Measure.map_map hm hy]
  have he := hr.map_eq
  simp only [Function.comp_def, a, OrderIso.apply_symm_apply] at he
  exact he

end StationaryHorizon

open Filter Set MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → C(ℝ × ℝ, ℝ)} {G : Ω → ℝ → PinnedPath}

omit [IsProbabilityMeasure P] in
/-- Finite stationarity provides one common event for the whole family.
Only the single-direction instance at each integer is used here. -/
theorem orderedFamily_ae
    (hq : ∀ᵐ ω ∂P, OrderedSheet (L ω))
    (ho : ∀ᵐ ω ∂P, ∀ i j : ℝ, i ≤ j → ∀ v w : ℝ, v ≤ w →
      G ω i w - G ω i v ≤ G ω j w - G ω j v)
    (hs : ∀ (n : ℕ) (a : Fin n → ℝ), StrictMono a →
      SheetStationary P (fun ω => (L ω, fun i => G ω (a i)))) :
    ∀ᵐ ω ∂P, OrderedFamily (L ω) (G ω) := by
  have he (t : ℝ) : ∀ᵐ ω ∂P, HasSheetMax (L ω) (G ω t) := by
    obtain ⟨_, _, hu⟩ := hs 1 (fun _ => t) (by intro i j hij; omega)
    filter_upwards [hu] with ω hw
    exact fun x => (hw 0 x).1
  filter_upwards [hq, ho, ae_all_iff.mpr (fun m : ℕ => he (-(m:ℝ))),
    ae_all_iff.mpr (fun m : ℕ => he m)] with ω hw hω hl hr
  exact ⟨hw, hω, hl, hr⟩

set_option maxHeartbeats 1000000 in
/-- Equality of the laws in the space of càdlàg paths with continuous
spatial profiles. The variational identities hold simultaneously at every
direction and spatial point. -/
theorem cadlag_stationary (hL : Measurable L) (hG : ∀ t, Measurable (fun ω => G ω t))
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (hq : ∀ᵐ ω ∂P, OrderedSheet (L ω))
    (ho : ∀ᵐ ω ∂P, ∀ i j : ℝ, i ≤ j → ∀ v w : ℝ, v ≤ w →
      G ω i w - G ω i v ≤ G ω j w - G ω j v)
    (hs : ∀ (n : ℕ) (a : Fin n → ℝ), StrictMono a →
      SheetStationary P (fun ω => (L ω, fun i => G ω (a i)))) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun t => (G ω t).val, hc ω⟩) P P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, HasSheetMax (L ω) (G ω t) ∧
        ∀ x : ℝ, (Y ω).val t x = sheetHeight (L ω) (G ω t) x - sheetHeight (L ω) (G ω t) 0 := by
  classical
  let F (ω : Ω) : CadlagPath C(ℝ, ℝ) := ⟨fun t => (G ω t).val, hc ω⟩
  have hf : Measurable F := (measurable_iff_eval _).mpr fun t =>
    measurable_subtype_coe.comp (hG t)
  obtain ⟨s, hsub, hm, hz⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (orderedFamily_ae hq ho hs))
  have he (ω : Ω) (hw : ω ∉ s) : OrderedFamily (L ω) (G ω) :=
    by_contra fun h => hw (hsub h)
  let Y (ω : Ω) : CadlagPath C(ℝ, ℝ) := if hw : ω ∈ s then F ω else
    ⟨(he ω hw).output, (he ω hw).output_cadlag (hc ω)⟩
  have hy : Measurable Y := by
    apply (measurable_iff_eval _).mpr
    intro t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have hm' (z : ℝ) : Measurable (fun ω => sheetHeight (L ω) (G ω t) z) :=
      (measurable_sheetHeight (0 : Fin 1) z).comp
        (hL.prodMk (Measurable.of_eval fun _ : Fin 1 => hG t))
    have hfun : (fun ω => eval t (Y ω) x) =
        s.piecewise (fun ω => G ω t x)
          (fun ω => sheetHeight (L ω) (G ω t) x - sheetHeight (L ω) (G ω t) 0) := by
      funext ω
      by_cases hw : ω ∈ s
      · simp only [Y, dite_eq_left hw, piecewise_eq_of_mem _ _ _ hw]; rfl
      · simp only [Y, dite_eq_right hw, piecewise_eq_of_notMem _ _ _ hw]; rfl
    rw [hfun]
    exact ((ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp (hG t))).piecewise hm ((hm' x).sub (hm' 0))
  have hgood : ∀ᵐ ω ∂P, ω ∉ s := by simpa [ae_iff] using hz
  refine ⟨Y, hy, cadlag_law hy hf ?_, ?_⟩
  · intro n a ha
    obtain ⟨U, hU, hu⟩ := hs n a ha
    have hd := hU.comp (Measurable.of_eval fun i =>
      measurable_subtype_coe.comp (measurable_pi_apply i))
    refine (IdentDistrib.of_ae_eq hd.aemeasurable_fst ?_).symm.trans hd
    filter_upwards [hgood, hu] with ω hw hω
    funext i
    apply ContinuousMap.ext
    intro x
    simp only [Y, dite_eq_right hw]
    exact (hω i x).2
  · filter_upwards [hgood] with ω hw
    intro t
    refine ⟨(he ω hw).attained t, fun x => ?_⟩
    simp only [Y, dite_eq_right hw]
    rfl

end StationaryHorizon
