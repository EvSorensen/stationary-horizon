import StationaryHorizon.BrownianInputs
import StationaryHorizon.MeasurableSites
import StationaryHorizon.FamilyOrder

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws.Queues

namespace StationaryHorizon

noncomputable section

def sitesReadout (p : LinePair × LinePair) : C(ℝ,ℝ) × C(ℝ,ℝ) :=
  ((p.1 0).val + (p.2 0).val,(p.1 1).val + (p.2 1).val)

theorem measurable_sitesReadout : Measurable sitesReadout := by
  have h (i : Fin 2) : Measurable (fun q : LinePair => (q i).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  exact ((h 0).comp measurable_fst |>.add ((h 0).comp measurable_snd)).prodMk
    ((h 1).comp measurable_fst |>.add ((h 1).comp measurable_snd))

def FiniteReadout (R : ℝ) (p : LinePair × LinePair) :=
  (crossingSites R (sitesReadout p).1 (sitesReadout p).2).Finite

theorem measurable_finiteReadout (R : ℝ) :
    MeasurableSet {p | FiniteReadout R p} :=
  (measurable_finite_sites R).preimage measurable_sitesReadout

variable {μ ν : Fin 2 → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {d : Fin 2 → ℝ}

theorem RecordAvoidance.profile_pair (ha : RecordAvoidance) (hd : StrictMono d)
    (hμ : BrownianInputs μ d) (hν : BrownianInputs ν d) (R : ℝ) :
    ∀ᵐ p ∂(profileLaw μ).prod (profileLaw ν), FiniteReadout R p := by
  have h₁ : MeasurePreserving (horizon 2) (Measure.pi μ) (profileLaw μ) := ⟨measurable_horizon _,rfl⟩
  have h₂ : MeasurePreserving (horizon 2) (Measure.pi ν) (profileLaw ν) := ⟨measurable_horizon _,rfl⟩
  have hp := h₁.prod h₂
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable (measurable_finiteReadout R)]
  have h₃ : MeasurePreserving Prod.swap ((Measure.pi μ).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi μ)) := measurePreserving_swap
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (hμ.two_lines hd),
    measurePreserving_snd.quasiMeasurePreserving.ae (hν.two_lines hd),hν.unique_sum μ,
    ha μ ν d hd hμ hν,h₃.quasiMeasurePreserving.ae (ha ν μ d hd hν hμ)]
    with p hl hr hu hn hn'
  exact hl.finite_sites hr hu hn hn' R

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G H : Ω → ℝ → PinnedPath}

theorem RecordAvoidance.horizon_pair (ha : RecordAvoidance)
    (hg : HorizonLaws P G) (hh : HorizonLaws P H) (hi : IndepFun G H P)
    (mg : ∀ t, Measurable fun x => G x t) (mh : ∀ t, Measurable fun x => H x t)
    (hd : StrictMono d) (R : ℝ) :
    ∀ᵐ ω ∂P, FiniteReadout R ((fun i => G ω (d i)),(fun i => H ω (d i))) := by
  obtain ⟨μ,hμ,hb,hl⟩ := hg 2 d hd
  obtain ⟨ν,hν,hb',hl'⟩ := hh 2 d hd
  let T := fun w : ℝ → PinnedPath => fun i => w (d i)
  have mt : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hw := hi.comp mt mt
  have a : Measurable (T ∘ G) := Measurable.of_eval fun _ => mg _
  have b : Measurable (T ∘ H) := Measurable.of_eval fun _ => mh _
  apply ae_of_ae_map (a.prodMk b).aemeasurable (p := FiniteReadout R)
  rw [hw.map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable]
  have e₁ : P.map (T ∘ G) = profileLaw μ := hl.map_eq
  have e₂ : P.map (T ∘ H) = profileLaw ν := hl'.map_eq
  rw [e₁,e₂]
  exact ha.profile_pair hd hb hb' R

end
end StationaryHorizon
