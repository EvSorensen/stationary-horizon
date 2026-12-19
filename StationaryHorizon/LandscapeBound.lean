import StationaryHorizon.LandscapeStationarity
import StationaryHorizon.ParabolicCoordinates
import PathLaws.Provider.DL.Headline.DirectedLandscapeExistsUnique

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.BrownianBridgeGibbs Real

namespace StationaryHorizon

noncomputable section

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0))

theorem landscape_exists_unique :
    ∃! P : ProbabilityMeasure LandscapeField, IsDirectedLandscapeLaw P :=
  directedLandscape_exists_unique_provider

/-- Lemma B.2. Recover the random bound for the given landscape law by
uniqueness, starting from the dyadic extension used in the DOV construction. -/
theorem landscape_parabolic_bound {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) :
    ∃ C : LandscapeField → ℝ, Measurable C ∧
      ∀ᵐ g ∂P.toMeasure, GlobalParabolicBound (landscapeValue g) (C g) := by
  obtain ⟨σ,hσ,hP⟩ := hp
  obtain ⟨L,hL,_⟩ := rescaledMelon_actual_padded_path_limit paddedLaw (fun _ => rfl)
  have hs := (isAirySheet_iff_actual L hL σ).mp hσ
  have hc := (airySheet_actual_metric_law_of_deps airySheet_actual_exists_and_tendsto L hL σ hs).1
  obtain ⟨Q,hQ,_⟩ := existsUnique_dyadicLandscapeLaw σ hc
  have he := airySheet_actual_dyadic_edge_bounds L hL σ hs Q hQ
  obtain ⟨G,hG,hAgree⟩ := exists_continuumDyadicExtension_of_edge_bounds Q he
  have hbox := continuumDyadicExtension_zero_decay L hL σ hs Q hQ G hG hAgree he
  have hdecay := continuumLandscape_ae_distant_seam_of_box (Q.map G) hbox
  have hlaw := (continuumLandscapeLaw_of_dyadicExtension σ Q hQ G hG hAgree hdecay).1
  rw [continuumLandscapeLawInterface_unique σ P (Q.map G) hP hlaw]
  obtain ⟨A,a,hA,ha,hb⟩ := hbox
  obtain ⟨_,_,_,_,hu⟩ := continuum_landscape_global_parabolic_bound A a hA ha
  obtain ⟨C,hm,hn,_,hg⟩ := hu (Q.map G).toMeasure (fun g : LandscapeField => g) hb
  refine ⟨fun g => C g + 1,hm.add_const _,?_⟩
  filter_upwards [hg] with g hw
  exact parabolic_coordinates (hn g) hw

end
end StationaryHorizon
