import StationaryHorizon.UCVector
import StationaryHorizon.PathConvergence

open Set TopologicalSpace MeasureTheory ProbabilityTheory Metric Filter

namespace StationaryHorizon

noncomputable section

variable {k : ℕ}

theorem eval_via_graph (f : Fin k → C(ℝ, ℝ)) (i : Fin k) (x a : ℝ) :
    a ≤ f i x ↔ (x,Real.exp a) ∈ continuousHypographs f i
      ⟨max 1 |x|,show 1 ≤ max 1 |x| from le_max_left _ _⟩ := by
  have hc : IsClosed (expHypo (f i) (max 1 |x|)) :=
    (isClosed_le (continuous_fst (X := ℝ) (Y := ℝ)).abs (continuous_const (y := max 1 |x|))).inter
      ((isClosed_le (continuous_const (y := (0:ℝ))) continuous_snd).inter
        (isClosed_le continuous_snd (Real.continuous_exp.comp ((f i).continuous.comp continuous_fst))))
  change _ ↔ (x, Real.exp a) ∈ closure (expHypo (f i) (max 1 |x|))
  rw [hc.closure_eq]
  simp [expHypo,(Real.exp_pos _).le]

theorem path_event {B : Set (Fin k → C(ℝ, ℝ))} (hb : MeasurableSet B) :
    ∃ A, MeasurableSet[borel (Fin k → Ici (1:ℝ) → Closeds (ℝ × ℝ))] A ∧
      continuousHypographs ⁻¹' A = B := by
  let m := MeasurableSpace.comap (continuousHypographs (k := k))
    (borel (Fin k → Ici (1:ℝ) → Closeds (ℝ × ℝ)))
  have hm : @Measurable _ _ m MeasurableSpace.pi (id : (Fin k → C(ℝ, ℝ)) → Fin k → C(ℝ, ℝ)) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    apply measurable_of_Iio
    intro a
    apply MeasurableSet.of_compl
    let M : Ici (1:ℝ) := ⟨max 1 |x|,show 1 ≤ max 1 |x| from le_max_left _ _⟩
    let q := (x,Real.exp a)
    let T := Fin k → Ici (1:ℝ) → Closeds (ℝ × ℝ)
    have hc : Continuous (fun g : T => infEDist q (g i M)) :=
      Closeds.continuous_infEDist.comp (continuous_const.prodMk
        ((continuous_apply M).comp (continuous_apply i)))
    let _ : MeasurableSpace T := borel T
    have : BorelSpace T := ⟨rfl⟩
    refine ⟨{g : T | infEDist q (g i M) = 0}, (isClosed_eq hc continuous_const).measurableSet,?_⟩
    ext f
    change infEDist q (continuousHypographs f i M) = 0 ↔ ¬ f i x < a
    rw [← mem_iff_infEDist_zero_of_closed (continuousHypographs f i M).isClosed,not_lt]
    exact (eval_via_graph f i x a).symm
  exact hm hb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → UCVector k} {X Z : Ω → Fin k → C(ℝ, ℝ)}

/-- On continuous versions the two notions of equality in law coincide.
Only Borel sets are involved, even though the topologies differ. -/
theorem UCVector.map_equiv (hu : Measurable U) (hv : Measurable V)
    (hx : Measurable X) (hz : Measurable Z)
    (he : ∀ᵐ ω ∂P, ∀ i x, (U ω).val i x = (X ω i x : EReal))
    (he' : ∀ᵐ ω ∂P, ∀ i x, (V ω).val i x = (Z ω i x : EReal)) :
    P.map U = P.map V ↔ P.map X = P.map Z := by
  let T := Fin k → Ici (1:ℝ) → Closeds (ℝ × ℝ)
  let H : UCVector k → T := fun u => localHypographs u.val
  have hm : (inferInstance : MeasurableSpace (UCVector k)) =
      MeasurableSpace.comap H (borel T) := borel_comap (f := H)
  have hE (A : Set T) (u : Ω → UCVector k) (f : Ω → Fin k → C(ℝ, ℝ))
      (heq : ∀ᵐ ω ∂P, ∀ i x, (u ω).val i x = (f ω i x : EReal)) :
      P (u ⁻¹' H ⁻¹' A) = P (f ⁻¹' continuousHypographs ⁻¹' A) := by
    apply measure_congr
    filter_upwards [heq] with ω hw
    exact propext (show localHypographs (u ω).val ∈ A ↔ continuousHypographs (f ω) ∈ A
      by rw [UCVector.hypographs_eq hw])
  constructor
  · intro h
    ext B hb
    obtain ⟨A,ha,rfl⟩ := path_event hb
    have ham : MeasurableSet (H ⁻¹' A) :=
      Eq.mpr (congrArg (fun m => MeasurableSet[m] (H ⁻¹' A)) hm) ⟨A,ha,rfl⟩
    rw [Measure.map_apply hx hb,Measure.map_apply hz hb,← hE A U X he,← hE A V Z he',
      ← Measure.map_apply hu ham,← Measure.map_apply hv ham,h]
  · intro h
    ext B hb
    have hb' := Eq.mp (congrArg (fun m => MeasurableSet[m] B) hm) hb

    obtain ⟨A,ha,rfl⟩ := hb'
    let _ : MeasurableSpace T := borel T
    have : BorelSpace T := ⟨rfl⟩
    have ham : MeasurableSet ((continuousHypographs (k := k)) ⁻¹' A) :=
      OpensMeasurableSpace.borel_le _ ((continuous_local_hypographs (k := k)).borel_measurable ha)
    rw [Measure.map_apply hu hb,Measure.map_apply hv hb,hE A U X he,hE A V Z he',
      ← Measure.map_apply hx ham,← Measure.map_apply hz ham,h]

end
end StationaryHorizon
