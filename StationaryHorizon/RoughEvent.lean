import StationaryHorizon.RoughScore
import StationaryHorizon.GapFork

open PathLaws.DL.Draft MeasureTheory Set Filter
open scoped Topology

namespace StationaryHorizon

structure RoughEvent (g : LandscapeField) : Prop extends OrderedEvent g where
  rough : ∀ x s t d : ℚ, s < t → ∀ a b : ℝ, a < b →
    ¬ AntitoneOn (rayScore g (x,s) t d .right) (Ioo a b)

variable {P : ProbabilityMeasure LandscapeField} {g : LandscapeField}

theorem rough_event (hp : IsDirectedLandscapeLaw P) : ∀ᵐ g ∂P.toMeasure, RoughEvent g := by
  have aux (x s t d : ℚ) : ∀ᵐ g ∂P.toMeasure, s < t → ∀ a b : ℝ, a < b →
      ¬ AntitoneOn (rayScore g (x,s) t d .right) (Ioo a b) := by
    by_cases hs : s < t
    · have ht : (s:ℝ) < t := by exact_mod_cast hs
      exact (fixed_rough_score hp (p := (x,s)) ht d).mono fun _ hw _ => hw
    exact .of_forall fun _ hh => (hs hh).elim
  filter_upwards [ordered_event hp,ae_all_iff.mpr fun x => ae_all_iff.mpr fun s =>
    ae_all_iff.mpr fun t => ae_all_iff.mpr (aux x s t)] with g h hu
  exact ⟨h,hu⟩

theorem RoughEvent.score_rise (h : RoughEvent g) (x s t : ℚ) (hst : s < t)
    (d : ℝ) (σ : BusemannSide) {a b : ℝ} (hab : a < b) :
    ∃ y ∈ Ioo a b, ∃ z ∈ Ioo a b, y < z ∧
      rayScore g (x,s) t d σ y < rayScore g (x,s) t d σ z := by
  let f := fun z : ℝ => (((z,(t:ℝ)),(0,(t:ℝ))) : SpaceTimePoint × SpaceTimePoint)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨ε,he,hw⟩ := h.steps.compact_stick d (f '' Icc a b) (isCompact_Icc.image hc)
  obtain ⟨n,hn⟩ := (σ.eventually_mem d he).exists
  let q := σ.seq d n
  have eq (z : ℝ) (hz : z ∈ Ioo a b) :
      rayScore g (x,s) t q .right z = rayScore g (x,s) t d σ z := by
    unfold rayScore
    exact congrArg (fun w => landscapeValue g x s z t + w)
      (hw σ q hn .right (f z) ⟨z,Ioo_subset_Icc_self hz,rfl⟩)
  by_contra! ha
  apply h.rough x s t q hst a b hab
  intro y hy z hz hyz
  rw [eq y hy,eq z hz]
  rcases hyz.eq_or_lt with rfl|hyz
  · exact le_rfl
  exact ha y hy z hz hyz

end StationaryHorizon
