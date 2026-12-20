module

public import StationaryHorizon.JointPath
public import StationaryHorizon.VariationalMeasurability

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set

namespace StationaryHorizon

variable {n : ℕ}

def OrderedSheet (L : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ a b x y : ℝ, a ≤ b → x ≤ y → L (a,y) + L (b,x) ≤ L (a,x) + L (b,y)

theorem measurableSet_orderedSheet : MeasurableSet {L | OrderedSheet L} := by
  have hc : IsClosed {L | OrderedSheet L} := by
    simp only [OrderedSheet, ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun x =>
      isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_eval_const _).add (continuous_eval_const _))
      ((continuous_eval_const _).add (continuous_eval_const _))
  exact hc.measurableSet

abbrev SheetInput (n : ℕ) := C(ℝ × ℝ, ℝ) × (Fin n → PinnedPath)

theorem sheet_competitor_continuous (i : Fin n) (x : ℝ) :
    Continuous (fun w : SheetInput n × ℝ => w.1.2 i w.2 + w.1.1 (w.2,x)) := by
  have hp : Continuous (fun w : SheetInput n × ℝ => (w.1.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  exact (continuous_eval.comp (hp.prodMk continuous_snd)).add
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)))

theorem measurable_sheetHeight (i : Fin n) (x : ℝ) :
    Measurable (fun w : SheetInput n => sheetHeight w.1 (w.2 i) x) :=
  measurable_variational_value (F := fun (w : SheetInput n) z => w.2 i z + w.1 (z,x))
    fun _ => (sheet_competitor_continuous i x).comp (continuous_id.prodMk continuous_const)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → SheetInput n} {Y : Ω' → SheetInput n}

/-- Joint path stationarity and attainment for a fixed finite set of directions. -/
def SheetStationary (P : Measure Ω) (X : Ω → SheetInput n) : Prop :=
  ∃ U : Ω → Fin n → PinnedPath, IdentDistrib U (fun ω => (X ω).2) P P ∧
    ∀ᵐ ω ∂P, ∀ (i : Fin n) (x : ℝ),
      (∃ z : ℝ, ∀ y : ℝ, (X ω).2 i y + (X ω).1 (y,x) ≤ (X ω).2 i z + (X ω).1 (z,x)) ∧
      U ω i x = sheetHeight (X ω).1 ((X ω).2 i) x - sheetHeight (X ω).1 ((X ω).2 i) 0

set_option maxHeartbeats 950000 in
/-- Remove the auxiliary row environments by transporting the variational
statement along equality in law of the input pair. -/
theorem SheetStationary.transfer [IsFiniteMeasure Q] (hs : SheetStationary P X)
    (hq : ∀ᵐ ω ∂P, OrderedSheet (X ω).1) (hl : IdentDistrib X Y P Q) :
    SheetStationary Q Y := by
  classical
  obtain ⟨U, hU, hu⟩ := hs
  have hq' := (hl.comp measurable_fst).ae_snd measurableSet_orderedSheet hq
  have hm (i : Fin n) (x : ℝ) : ∀ᵐ ω ∂Q, ∃ z : ℝ, ∀ y : ℝ,
      (Y ω).2 i y + (Y ω).1 (y,x) ≤ (Y ω).2 i z + (Y ω).1 (z,x) :=
    hl.ae_snd (measurable_attainment (F := fun (w : SheetInput n) z => w.2 i z + w.1 (z,x))
      (sheet_competitor_continuous i x)) (hu.mono fun _ h => (h i x).1)
  let H (w : SheetInput n) (i : Fin n) := sheetHeight w.1 (w.2 i)
  let V (ω : Ω') (i : Fin n) :=
    if hc : Continuous (H (Y ω) i) then pinPath ⟨H (Y ω) i, hc⟩ else (Y ω).2 i
  have hv : ∀ᵐ ω ∂Q, ∀ (i : Fin n) (x : ℝ),
      (∃ z : ℝ, ∀ y : ℝ, (Y ω).2 i y + (Y ω).1 (y,x) ≤ (Y ω).2 i z + (Y ω).1 (z,x)) ∧
      V ω i x = H (Y ω) i x - H (Y ω) i 0 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [hq', ae_all_iff.mpr (fun m : ℕ => hm i (-(m:ℝ))),
      ae_all_iff.mpr (fun m : ℕ => hm i m)] with ω hω ha hb
    obtain ⟨hc, hx⟩ := sheet_regular (p := (Y ω).2 i) (L := (Y ω).1) hω ha hb
    intro x
    refine ⟨hx x, ?_⟩
    unfold V
    rw [dite_eq_left (show Continuous (H (Y ω) i) from hc)]
    rfl
  refine ⟨V, joint_path_law ?_, hv⟩
  intro m i x
  have hval : Measurable (fun w : SheetInput n => fun j => H w (i j) (x j) - H w (i j) 0) :=
    Measurable.of_eval fun j => (measurable_sheetHeight (i j) _).sub (measurable_sheetHeight _ _)
  have htest : Measurable (fun p : Fin n → PinnedPath => fun j => p (i j) (x j)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).comp
      (measurable_subtype_coe.comp (measurable_pi_apply _))
  have hd := hl.comp hval
  have hv' := IdentDistrib.of_ae_eq hd.aemeasurable_snd
    (g := fun ω j => V ω (i j) (x j))
    (hv.mono fun ω h => funext fun j => (h (i j) (x j)).2.symm)
  have hu' := IdentDistrib.of_ae_eq hd.aemeasurable_fst
    (g := fun ω j => U ω (i j) (x j))
    (hu.mono fun ω h => funext fun j => (h (i j) (x j)).2.symm)
  exact hv'.symm.trans (hd.symm.trans (hu'.trans
    ((hU.trans (hl.comp measurable_snd)).comp htest)))

end StationaryHorizon
