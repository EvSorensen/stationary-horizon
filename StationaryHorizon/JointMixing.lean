import StationaryHorizon.LandscapeTimeMixing
import StationaryHorizon.BusemannStationary

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField} {ι : Type*} {l : Filter ι}
    {r : ι → SpaceTimePoint}

def JointMixing (P : ProbabilityMeasure LandscapeField) (r : ι → SpaceTimePoint)
    (l : Filter ι) {κ : Type*} (W : LandscapeField → κ → BusemannField) : Prop :=
  ∀ A B : Set (LandscapeField × (κ → BusemannField)), MeasurableSet A → MeasurableSet B →
    Tendsto (fun i => P.toMeasure.real {g | (g,W g) ∈ A ∧
      (moveField (r i).1 (r i).2 0 g,W (moveField (r i).1 (r i).2 0 g)) ∈ B}) l
      (𝓝 (P.toMeasure.real {g | (g,W g) ∈ A} * P.toMeasure.real {g | (g,W g) ∈ B}))

theorem MixingAlong.joint (h : MixingAlong P.toMeasure (fun i => moveField (r i).1 (r i).2 0) l)
    {κ : Type*} {W : LandscapeField → κ → BusemannField} (hw : Measurable W) :
    JointMixing P r l W := by
  intro A B ha hb
  have hm : Measurable (fun g => (g,W g)) := measurable_id.prodMk hw
  exact h _ _ (hm ha) (hm hb)

/-- Theorem 5.3(ii) for all shifts escaping in time. Membership in
either event can depend on the entire landscape and the full signed family. -/
theorem busemann_time_mixing (hp : IsDirectedLandscapeLaw P)
    (hr : Tendsto (fun i => |(r i).2|) l atTop) {κ : Type*} (d : κ → ℝ) (σ : κ → BusemannSide) :
    ∃ W : LandscapeField → κ → BusemannField, Measurable W ∧
      (∀ᵐ g ∂P.toMeasure, ∀ j p q, W g j (p,q) =
        busemann (landscapeValue g) (d j) (σ j) p q) ∧
      (∀ a : SpaceTimePoint, ∀ᵐ g ∂P.toMeasure, ∀ j p q, W (moveField a.1 a.2 0 g) j (p,q) =
        W g j (p+a,q+a)) ∧ JointMixing P r l W := by
  obtain ⟨W,hm,he,hs⟩ := busemann_stationary hp d σ
  exact ⟨W,hm,he,fun a => (hs a).2,(landscape_time_mixing hp hr).joint hm⟩

end
end StationaryHorizon
