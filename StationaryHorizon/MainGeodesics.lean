import StationaryHorizon.PlanarNull
import StationaryHorizon.EveryRay
import StationaryHorizon.Classification

open MeasureTheory Set Filter PathLaws.DL.Draft

namespace StationaryHorizon

/-- Theorem 2.5. The two families in exceptional directions are the
calibrated rays for the two signed cocycles. No exhaustiveness of these
families is assumed or asserted. -/
theorem semi_infinite_geodesics {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure,
      let D := {d | Exceptional (landscapeValue g) d}
      let N := {p : SpaceTimePoint | ∃ d σ, Nonunique g p d σ}
      D.Countable ∧ D.Infinite ∧ Dense D ∧ volume N = 0 ∧
      (∀ p f, SemiGeodesic g p f → ∃ d, DirectedRay g p d f) ∧
      (∀ p d σ, ∃ f, CalibratedRay g d σ p f ∧ DirectedRay g p d f) ∧
      (∀ d ∉ D, AllCoalesce g d ∧ ∀ p ∉ N, UniqueDirection g p d) ∧
      (∀ d σ p f, CalibratedRay g d σ p f → DirectedRay g p d f) ∧
      (∀ d σ p q f k, CalibratedRay g d σ p f → CalibratedRay g d σ q k → f =ᶠ[atTop] k) ∧
      (∀ d ∈ D, ∀ p q f k, CalibratedRay g d .left p f → CalibratedRay g d .right q k →
        ∀ᶠ t in atTop, f t ≠ k t) := by
  filter_upwards [ordered_event hp,exceptional_description hp,all_rays_directed hp] with g h hd hr
  refine ⟨hd.1,hd.2.1,hd.2.2.1,h.planar_null,hr,?_,?_,fun _ _ _ _ hf =>
    hf.directed h.toRayEvent,?_,fun _ he _ _ _ _ hf hk => h.opposite_separation he hf hk⟩
  · intro p d σ
    have hf := h.signed_calibrated d σ .left p
    exact ⟨_,hf,hf.directed h.toRayEvent⟩
  · intro d he
    exact ⟨h.regular_all he,fun p hn => h.regular_unique he fun e τ hh => hn ⟨e,τ,hh⟩⟩
  · intro d σ p q f k hf hk
    obtain ⟨T,_,_,he⟩ := h.coalescence hf hk
    exact (eventually_ge_atTop T).mono fun _ ht => he ht

end StationaryHorizon
