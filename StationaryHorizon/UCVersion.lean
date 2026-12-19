import StationaryHorizon.UCVector
import StationaryHorizon.Growth

open Filter Set TopologicalSpace MeasureTheory

namespace StationaryHorizon

noncomputable section

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem continuous_path_uc {f : C(ℝ, ℝ)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : ∀ x, f x ≤ a+b*|x|) :
    IsUC (fun x => (f x : EReal)) :=
  ⟨(EReal.continuous_coe_iff.mpr f.continuous).upperSemicontinuous,
    ⟨a,b,ha,hb,fun x => EReal.coe_le_coe_iff.mpr (h x)⟩,⟨0,EReal.bot_lt_coe _⟩⟩

theorem measurable_UCVector_of_continuous_paths {X : Ω → Fin k → C(ℝ, ℝ)}
    (hx : Measurable X) (hu : ∀ ω i, IsUC (fun x => (X ω i x : EReal))) :
    Measurable (fun ω => (⟨fun i x => (X ω i x : EReal),hu ω⟩ : UCVector k)) := by
  apply measurable_of_isOpen
  intro F hf
  obtain ⟨B,hB,rfl⟩ := (isOpen_induced_iff (f := fun u : UCVector k =>
    localHypographs u.val)).mp hf
  convert ((hB.preimage continuous_local_hypographs).measurableSet.preimage hx) using 1
  ext ω
  exact (show localHypographs (fun i x => (X ω i x : EReal)) ∈ B ↔
    continuousHypographs (X ω) ∈ B by
    rw [UCVector.hypographs_eq (u := ⟨_,hu ω⟩) (f := X ω) (fun _ _ => rfl)])

theorem UCVector.version {X : Ω → Fin k → C(ℝ, ℝ)} (hx : Measurable X)
    (hu : ∀ᵐ ω ∂P, ∀ i, IsUC (fun x => (X ω i x : EReal))) :
    ∃ U : Ω → UCVector k, Measurable U ∧
      ∀ᵐ ω ∂P, ∀ i x, (U ω).val i x = (X ω i x : EReal) := by
  classical
  obtain ⟨S,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  let Y : Ω → Fin k → C(ℝ, ℝ) := S.piecewise 0 X
  have hy : Measurable Y := measurable_const.piecewise hm hx
  have hv (ω : Ω) (i : Fin k) : IsUC (fun x => (Y ω i x : EReal)) := by
    by_cases hw : ω ∈ S
    · rw [show Y ω = 0 from piecewise_eq_of_mem _ _ _ hw]
      exact continuous_path_uc (f := 0) one_pos one_pos (by intro x; simp; positivity)
    · rw [show Y ω = X ω from piecewise_eq_of_notMem _ _ _ hw]
      exact (by_contra fun h => hw (hs h) : ∀ j, IsUC (fun x => (X ω j x : EReal))) i
  refine ⟨_,measurable_UCVector_of_continuous_paths hy hv,?_⟩
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ S by simpa [ae_iff] using hz] with ω hw i x
  rw [show Y ω = X ω from piecewise_eq_of_notMem _ _ _ hw]

theorem GlobalParabolicBound.centered_uc {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ}
    {f : ℝ → EReal} (h : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hf : IsUC f) (ht : s < t) :
    Continuous (fun y => evolve L f s t y - evolve L f s t 0) ∧
    IsUC (fun y => ((evolve L f s t y - evolve L f s t 0 : ℝ) : EReal)) := by
  have hc : Continuous (evolve L f s t) :=
    (h.evolve_continuous hf hl).1.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have he := hc.sub (continuous_const (y := evolve L f s t 0))
  obtain ⟨A,B,hA,hB,hu⟩ := h.growth hf hl (sub_pos.mpr ht) (sub_pos.mpr ht)
  refine ⟨he,continuous_path_uc (f := ⟨_,he⟩) (a := A+|evolve L f s t 0|)
    (by positivity) hB ?_⟩
  intro x
  change evolve L f s t x - evolve L f s t 0 ≤ _
  linarith only [hu x t le_rfl le_rfl,neg_le_abs (evolve L f s t 0)]

end
end StationaryHorizon
