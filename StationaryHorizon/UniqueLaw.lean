import StationaryHorizon.FlowComparison
import StationaryHorizon.PathEvent

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath} {k : ℕ} {F : Ω → UCVector k} {d : Fin k → ℝ}
    {X : ℝ → Ω → Fin k → C(ℝ, ℝ)} {U : ℝ → Ω → UCVector k}

/-- Stationarity of the recentered tuple. This definition even allows
dependence between the initial tuple and the driving field. -/
def InvariantUC (Q : Measure Ω) (L : Ω → LandscapeField) (F : Ω → UCVector k) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ V : Ω → UCVector k, Measurable V ∧ Q.map V = Q.map F ∧
    ∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (centeredEvolution (L ω) (F ω) t i x : EReal)

omit [IsProbabilityMeasure Q] in
theorem EvolutionVersions.invariant (h : EvolutionVersions Q L F X U) (hi : InvariantUC Q L F)
    {t : ℝ} (ht : 0 < t) : Q.map (U t) = Q.map F := by
  obtain ⟨V,_,hv,he⟩ := hi t ht
  refine Eq.trans (Measure.map_congr ?_) hv
  filter_upwards [h.agree t,h.formula t ht,he] with ω ha hb hc
  have hu : (U t ω).val = (V ω).val := by
    funext i x
    rw [ha,hb,hc]
  exact (show ∀ a b : UCVector k, a.val = b.val → a = b by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl) _ _ hu

theorem EvolutionVersions.unique (h : EvolutionVersions Q L F X U)
    {Z : Ω → Fin k → C(ℝ, ℝ)} {V : Ω → UCVector k}
    (hz : Measurable Z) (hv : Measurable V)
    (he : ∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (Z ω i x : EReal))
    (ht : TendstoInDistribution X atTop Z (fun _ => Q) Q)
    (hi : InvariantUC Q L F) : Q.map F = Q.map V := by
  have hs : ∀ t : ℝ, 0 < t → IdentDistrib (X t) (X 1) Q Q := by
    intro t hp
    refine ⟨(h.paths t).aemeasurable,(h.paths 1).aemeasurable,?_⟩
    exact (UCVector.map_equiv (h.profiles t) (h.profiles 1) (h.paths t) (h.paths 1)
      (h.agree t) (h.agree 1)).mp ((h.invariant hi hp).trans (h.invariant hi one_pos).symm)
  rw [← h.invariant hi one_pos]
  exact (UCVector.map_equiv (h.profiles 1) hv (h.paths 1) hz (h.agree 1) he).mpr
    (invariant_path_law ht hs).map_eq

theorem landscape_attraction (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (ha : HorizonLaws Q G)
    (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C)
    (hmf : Measurable F)
    (hf : ∀ᵐ ω ∂Q, ∀ i, PrescribedDrift ((F ω).val i) (d i)) :
    (∀ a : ℝ, 0 < a → Tendsto (fun t => Q {ω | ∀ i, ∀ x ∈ Icc (-a) a,
      centeredEvolution (L ω) (F ω) t i x = horizonFlow (landscapeValue ∘ L) G ω t (d i) x -
        horizonFlow (landscapeValue ∘ L) G ω t (d i) 0}) atTop (𝓝 1)) ∧
    ∃ X U, ∃ V : Ω → UCVector k, EvolutionVersions Q L F X U ∧ Measurable V ∧
      (∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (G ω (d i) x : EReal)) ∧
      TendstoInDistribution X atTop (fun ω i => (G ω (d i)).val) (fun _ => Q) Q ∧
      TendstoInDistribution U atTop V (fun _ => Q) Q ∧
      (InvariantUC Q L F → Q.map F = Q.map V) := by
  obtain ⟨hc,hs⟩ := landscape_comparison_inputs hp hl hm hg hd ha hi hb
  have hu : ∀ᵐ ω ∂Q, ∀ i, IsUC ((F ω).val i) ∧ PrescribedDrift ((F ω).val i) (d i) :=
    hf.mono fun ω hw i => ⟨(F ω).admissible i,hw i⟩
  refine ⟨fun _ h => ha.attractiveness hg hd hc hs hu h,?_⟩
  obtain ⟨X,U,h⟩ := evolution_versions hm hmf hb
  obtain ⟨V,hv,he⟩ := ha.profile_version hg hd d
  have ht := ha.path_convergence hg hd hc hs hu (fun t => (h.paths t).aemeasurable) h.formula
  have hz : Measurable (fun ω i => (G ω (d i)).val) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (hg (d i))
  exact ⟨X,U,V,h,hv,he,ht,weak_limit_UC ht (fun t => (h.profiles t).aemeasurable)
    hv.aemeasurable (.of_forall h.agree) he,h.unique hz hv he ht⟩

theorem horizon_invariant_UC (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (ha : HorizonLaws Q G)
    (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C)
    {V : Ω → UCVector k} (hv : Measurable V)
    (he : ∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (G ω (d i) x : EReal)) :
    (∀ᵐ ω ∂Q, ∀ i, PrescribedDrift ((V ω).val i) (d i)) ∧ InvariantUC Q L V := by
  have he' : ∀ᵐ ω ∂Q, ∀ i, (V ω).val i = extendedPath (G ω (d i)) :=
    he.mono fun _ hw i => funext (hw i)
  constructor
  · filter_upwards [he',ae_all_iff.mpr (fun i => ha.comparison_profile hd (d i))] with ω hw h i
    rw [hw]
    exact (h i).2.drift
  obtain ⟨X,U,h⟩ := evolution_versions hm hv hb
  have hs := (landscape_comparison_inputs hp hl hm hg hd ha hi hb).2
  intro t ht
  obtain ⟨Y,hy,hey⟩ := hs t ht
  let E := fun p : CadlagPath C(ℝ, ℝ) => fun i => p.val (d i)
  have hmE : Measurable E := Measurable.of_eval fun i => measurable_eval (d i)
  have hz : Measurable (fun ω i => (G ω (d i)).val) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (hg (d i))
  refine ⟨U t,h.profiles t,?_,?_⟩
  · apply (UCVector.map_equiv (h.profiles t) hv (h.paths t) hz (h.agree t) he).mpr
    refine Eq.trans (Measure.map_congr ?_) (hy.comp hmE).map_eq
    filter_upwards [h.formula t ht,he',hey] with ω hw hv' hy'
    funext i
    ext x
    rw [hw,centeredEvolution,hv']
    exact (hy' (d i) x).symm
  · filter_upwards [h.agree t,h.formula t ht] with ω hu hx i x
    rw [hu,hx]

end
end StationaryHorizon
