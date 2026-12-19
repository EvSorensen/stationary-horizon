import StationaryHorizon.StateSpace

open Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

abbrev YState := {g : DirectionPath // InY g}
abbrev YInput := YState × C(ℝ × ℝ, ℝ)

def yProfile (g : YState) (d : ℝ) : PinnedPath :=
  ⟨g.val.val d,g.property.1.1 d⟩

theorem measurable_yProfile (d : ℝ) : Measurable (fun g : YState => yProfile g d) :=
  by apply Measurable.subtype_mk; exact (measurable_eval d).comp measurable_subtype_coe

def validInput (w : YInput) : Prop := OrderedFamily w.2 (yProfile w.1)

theorem measurableSet_validInput : MeasurableSet {w | validInput w} := by
  let good (d x : ℝ) := {w : YInput | ∃ z : ℝ, ∀ y : ℝ,
    yProfile w.1 d y + w.2 (y,x) ≤ yProfile w.1 d z + w.2 (z,x)}
  have hm (d x : ℝ) : MeasurableSet (good d x) :=
    (measurable_snd.prodMk (Measurable.of_eval fun _ : Fin 1 =>
      (measurable_yProfile d).comp measurable_fst))
      (measurable_attainment (F := fun (w : SheetInput 1) z => w.2 0 z + w.1 (z,x))
        (sheet_competitor_continuous 0 x))
  let A (d : ℝ) := ⋂ n : ℕ, good d (-(n:ℝ)) ∩ good d n
  have hA (d : ℝ) : MeasurableSet (A d) :=
    MeasurableSet.iInter fun _ => (hm _ _).inter (hm _ _)
  have he : {w | validInput w} = {w : YInput | OrderedSheet w.2} ∩
      ⋂ m : ℕ, A (-(m:ℝ)) ∩ A m := by
    ext w
    have ht {d : ℝ} (hq : OrderedSheet w.2) (hd : w ∈ A d) : HasSheetMax w.2 (yProfile w.1 d) :=
      (sheet_regular hq (fun n => (mem_iInter.mp hd n).1)
        (fun n => (mem_iInter.mp hd n).2)).2
    constructor
    · intro hw; change OrderedFamily w.2 (yProfile w.1) at hw
      exact ⟨hw.kernel,mem_iInter.mpr fun m =>
        ⟨mem_iInter.mpr fun n => ⟨hw.lower m _,hw.lower m _⟩,
          mem_iInter.mpr fun n => ⟨hw.upper m _,hw.upper m _⟩⟩⟩
    · rintro ⟨hq,hw⟩
      exact ⟨hq,w.1.property.1.2,fun m => ht hq (mem_iInter.mp hw m).1,
        fun m => ht hq (mem_iInter.mp hw m).2⟩
  rw [he]
  exact (measurable_snd measurableSet_orderedSheet).inter
    (MeasurableSet.iInter fun m => (hA _).inter (hA _))

open Classical in
def rawUpdate (w : YInput) : DirectionPath :=
  if h : OrderedFamily w.2 (yProfile w.1) then
    ⟨h.output,h.output_cadlag w.1.val.property⟩ else w.1.val

theorem measurable_rawUpdate : Measurable rawUpdate := by
  classical
  refine (measurable_iff_eval _).mpr fun d => ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  have hm (z : ℝ) : Measurable (fun w : YInput => sheetHeight w.2 (yProfile w.1 d) z) :=
    (measurable_sheetHeight (0 : Fin 1) z).comp (measurable_snd.prodMk
      (Measurable.of_eval fun _ : Fin 1 => (measurable_yProfile d).comp measurable_fst))
  have he : (fun w => eval d (rawUpdate w) x) = {w | validInput w}.piecewise
      (fun w => sheetHeight w.2 (yProfile w.1 d) x - sheetHeight w.2 (yProfile w.1 d) 0)
      (fun w => w.1.val.val d x) := by
    funext w
    by_cases hw : OrderedFamily w.2 (yProfile w.1)
    · simp only [rawUpdate,dite_eq_left hw,piecewise_eq_of_mem _ _ _ (show w ∈ {w | validInput w} from hw)]
      rfl
    · simp only [rawUpdate,dite_eq_right hw,piecewise_eq_of_notMem _ _ _ (show w ∉ {w | validInput w} from hw)]
      rfl
  rw [he]
  exact ((hm x).sub (hm 0)).piecewise measurableSet_validInput
    ((ContinuousMap.measurable_eval x).comp ((measurable_eval d).comp
      (measurable_subtype_coe.comp measurable_fst)))

open Classical in
def updateY (w : YInput) : YState :=
  if h : InY (rawUpdate w) then ⟨rawUpdate w,h⟩ else w.1

theorem measurable_updateY : Measurable updateY := by
  classical
  let S := rawUpdate ⁻¹' {g | InY g}
  have he : (fun w => (updateY w).val) = S.piecewise rawUpdate (fun w => w.1.val) := by
    funext w
    by_cases hw : InY (rawUpdate w) <;> simp [updateY,S,hw]
  apply Measurable.subtype_mk
  change Measurable (fun w => (updateY w).val)
  rw [he]
  exact measurable_rawUpdate.piecewise (measurable_rawUpdate measurableSet_Y)
    (measurable_subtype_coe.comp measurable_fst)

end
end StationaryHorizon
