import StationaryHorizon.LandscapeSlab
import StationaryHorizon.UCVersion
import StationaryHorizon.MeasurableScore

open Filter MeasureTheory PathLaws PathLaws.DL Set

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {L : Ω → LandscapeField} {F : Ω → UCVector k} {t : ℝ}

def kernelAt (ht : 0 < t) (y : ℝ) (g : LandscapeField) : C(ℝ, ℝ) :=
  (continuumLandscapeSlab 0 t ht g).comp ⟨fun x => (x,y),by fun_prop⟩

theorem measurable_kernelAt (ht : 0 < t) (y : ℝ) : Measurable (kernelAt ht y) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (x,y)).comp (measurable_slab ht)

def centeredEvolution (g : LandscapeField) (u : UCVector k) (t : ℝ) (i : Fin k) (y : ℝ) :=
  evolve (landscapeValue g) (u.val i) 0 t y - evolve (landscapeValue g) (u.val i) 0 t 0

/-- Jointly measurable evaluation of the supremum on the event of B.2. -/
theorem score_version (hl : Measurable L) (hf : Measurable F)
    (ht : 0 < t) (i : Fin k) (y : ℝ) :
    ∃ X : Ω → ℝ, Measurable X ∧ ∀ ω, (∃ C, GlobalParabolicBound (landscapeValue (L ω)) C) →
      X ω = evolve (landscapeValue (L ω)) ((F ω).val i) 0 t y := by
  refine ⟨_,measurable_ereal_toReal.comp ((measurable_upperValue i).comp
    (hf.prodMk ((measurable_kernelAt ht y).comp hl))),?_⟩
  rintro ω ⟨C,hC⟩
  obtain ⟨x,hx⟩ := (hC.evolve_continuous ((F ω).admissible i)
    (landscape_slice_continuous _ 0)).2 t y ht
  have he : (fun x => landscapeValue (L ω) x 0 y t) = (kernelAt ht y (L ω) : ℝ → ℝ) :=
    funext fun x => landscapeValue_eq (L ω) ht x y
  unfold evolve
  rw [he] at hx ⊢
  exact upperValue_at_exit hx

/-- A single measurable version for all coordinates and spatial points. -/
theorem evolution_version (hl : Measurable L) (hf : Measurable F)
    (hb : ∀ᵐ ω ∂P, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C) (ht : 0 < t) :
    ∃ X : Ω → Fin k → C(ℝ, ℝ), Measurable X ∧
      ∀ᵐ ω ∂P, ∀ i, (∀ y, X ω i y = centeredEvolution (L ω) (F ω) t i y) ∧
        IsUC (fun y => (X ω i y : EReal)) := by
  classical
  obtain ⟨S,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hb)
  have hg (ω : Ω) (hw : ω ∉ S) : ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C :=
    by_contra fun h => hw (hs h)
  have hc (ω : Ω) (hw : ω ∉ S) (i : Fin k) :
      Continuous (centeredEvolution (L ω) (F ω) t i) ∧
      IsUC (fun y => (centeredEvolution (L ω) (F ω) t i y : EReal)) :=
    (hg ω hw).choose_spec.centered_uc (landscape_slice_continuous _ 0)
      ((F ω).admissible i) ht
  let X (ω : Ω) (i : Fin k) : C(ℝ, ℝ) := if hw : ω ∈ S then 0 else
    ⟨centeredEvolution (L ω) (F ω) t i,(hc ω hw i).1⟩
  refine ⟨X,Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun y => ?_,?_⟩
  · obtain ⟨A,hA,ha⟩ := score_version hl hf ht i y
    obtain ⟨B,hB,hb'⟩ := score_version hl hf ht i 0
    have he : (fun ω => X ω i y) = S.piecewise (fun _ => 0) (fun ω => A ω - B ω) := by
      funext ω
      by_cases hw : ω ∈ S
      · simp [X,hw]
      simp [X,hw,centeredEvolution,ha ω (hg ω hw),hb' ω (hg ω hw)]
    rw [he]
    exact measurable_const.piecewise hm (hA.sub hB)
  · filter_upwards [show ∀ᵐ ω ∂P, ω ∉ S by simpa [ae_iff] using hz] with ω hw i
    simp only [X,dite_eq_right hw]
    exact ⟨fun _ => rfl,(hc ω hw i).2⟩

end
end StationaryHorizon
