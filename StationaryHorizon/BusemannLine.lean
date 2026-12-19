import StationaryHorizon.RationalSteps
import StationaryHorizon.Uniqueness

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft PathLaws.Cadlag PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {t d : ℝ} {f : ℝ → ℝ}

theorem IsLineLimit.gap (h : IsLineLimit L t d f) (x : ℝ) :
    rayGap L d (x,t) (0,t) = f x := by
  obtain ⟨ε,he,hu⟩ := h (|x|+1) (by positivity)
  apply rayGap_eq
  filter_upwards [hu] with u hw
  exact hw d (by simpa using he.le) x (abs_le.mp (lt_add_one |x|).le)

/-- Simultaneous identification for both signs, including all random
jump directions at a prescribed time. -/
theorem busemann_line {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (t : ℝ) :
    ∃ G : LandscapeField → ℝ → PinnedPath,
      (∀ d, Measurable (fun g => G g d)) ∧
      (∀ g, IsCadlag (fun d => (G g d).val)) ∧ HorizonLaws P.toMeasure G ∧
      ∀ᵐ g ∂P.toMeasure, ∀ d x : ℝ,
        busemann (landscapeValue g) d .right (x,t) (0,t) = G g d x ∧
        busemann (landscapeValue g) d .left (x,t) (0,t) = leftProfile (G g) d x := by
  obtain ⟨G,hm,hc,hH,hr⟩ := ray_horizon_at hp t
  refine ⟨G,hm,hc,hH,?_⟩
  filter_upwards [ae_all_iff.mpr (fun r : ℚ => hr r),hH.all_window_steps hm hc] with g hg hs
  intro d x
  obtain ⟨ε,he,hl,hu⟩ := hs d {x} (isCompact_singleton)
  constructor
  · exact busemann_eq he (fun r h => ((hg r).gap x).trans (hu r h x rfl))
  · exact busemann_eq he (fun r h => ((hg r).gap x).trans (hl r h x rfl))

/-- Theorem 5.3(iii) as an equality of laws on the càdlàg path space. -/
theorem busemann_line_law {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (t : ℝ) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H : Ω → ℝ → PinnedPath} (h : HorizonLaws Q H)
    (hm : ∀ d, Measurable (fun ω => H ω d))
    (hc : ∀ ω, IsCadlag (fun d => (H ω d).val)) :
    ∃ Y : LandscapeField → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun d => (H ω d).val,hc ω⟩) P.toMeasure Q ∧
      ∀ᵐ g ∂P.toMeasure, ∀ d x : ℝ,
        (Y g).val d x = busemann (landscapeValue g) d .right (x,t) (0,t) := by
  obtain ⟨G,hG,hd,hH,he⟩ := busemann_line hp t
  refine ⟨(fun g => ⟨fun d => (G g d).val,hd g⟩),(measurable_iff_eval _).mpr (fun d => measurable_subtype_coe.comp (hG d)),
    hH.unique h hG hm hd hc,?_⟩
  filter_upwards [he] with g hg
  exact fun d x => (hg d x).1.symm

end
end StationaryHorizon
