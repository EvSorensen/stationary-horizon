import StationaryHorizon.BusemannShift

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

abbrev BusemannField := C(SpaceTimePoint × SpaceTimePoint, ℝ)

variable {P : ProbabilityMeasure LandscapeField}

theorem continuous_busemann_version (hp : IsDirectedLandscapeLaw P) :
    ∃ W : LandscapeField → ℝ → BusemannSide → BusemannField,
      (∀ d σ, Measurable (fun g => W g d σ)) ∧
      ∀ᵐ g ∂P.toMeasure, ∀ d σ p q, W g d σ (p,q) = busemann (landscapeValue g) d σ p q := by
  classical
  obtain ⟨S,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (busemann_event hp))
  have hg (g : LandscapeField) (h : g ∉ S) : BusemannEvent g :=
    by_contra fun hn => h (hs hn)
  let W := fun (g : LandscapeField) (d : ℝ) (σ : BusemannSide) =>
    if h : g ∈ S then (0 : BusemannField) else
      ⟨fun z => busemann (landscapeValue g) d σ z.1 z.2,(hg g h).continuous d σ⟩
  refine ⟨W,?_,?_⟩
  · intro d σ
    apply ContinuousMap.measurable_iff_eval.mpr
    intro z
    have he : (fun g => W g d σ z) =
        S.piecewise (fun _ => 0) (fun g => busemann (landscapeValue g) d σ z.1 z.2) := by
      funext g
      by_cases h : g ∈ S <;> simp [W,Set.piecewise,h]
    rw [he]
    exact measurable_const.piecewise hm (measurable_busemann _ _ _ _)
  · have he : ∀ᵐ g ∂P.toMeasure, g ∉ S := by simpa [ae_iff] using hz
    filter_upwards [he] with g hw
    intro d σ p q
    simp [W,hw]

/-- Stationarity in Theorem 5.3(ii) on the product of continuous
function spaces, for arbitrary families of signed directions. -/
theorem busemann_stationary (hp : IsDirectedLandscapeLaw P)
    {ι : Type*} (d : ι → ℝ) (σ : ι → BusemannSide) :
    ∃ W : LandscapeField → ι → BusemannField, Measurable W ∧
      (∀ᵐ g ∂P.toMeasure, ∀ i p q, W g i (p,q) =
        busemann (landscapeValue g) (d i) (σ i) p q) ∧
      ∀ r : SpaceTimePoint,
        IdentDistrib (fun g => (moveField r.1 r.2 0 g,W (moveField r.1 r.2 0 g)))
          (fun g => (g,W g)) P.toMeasure P.toMeasure ∧
        ∀ᵐ g ∂P.toMeasure, ∀ i p q, W (moveField r.1 r.2 0 g) i (p,q) =
          W g i (p+r,q+r) := by
  obtain ⟨B,hm,he⟩ := continuous_busemann_version hp
  let W := fun g i => B g (d i) (σ i)
  have hw : Measurable W := Measurable.of_eval fun i => hm _ _
  refine ⟨W,hw,he.mono (fun _ hg i => hg (d i) (σ i)),?_⟩
  intro r
  have ht := translate_preserving hp r
  refine ⟨?_,?_⟩
  · have hF : Measurable (fun g => (g,W g)) := measurable_id.prodMk hw
    exact (ht.hasLaw.identDistrib (MeasurePreserving.id P.toMeasure).hasLaw).comp hF
  · filter_upwards [he,ht.quasiMeasurePreserving.ae he,busemann_event hp] with g h₁ h₂ hg
    intro i p q
    exact (h₂ _ _ p q).trans ((hg.translate r (d i) (σ i) p q).trans (h₁ _ _ _ _).symm)

end
end StationaryHorizon
