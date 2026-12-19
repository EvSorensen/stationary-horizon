import StationaryHorizon.SheetCadlag
import StationaryHorizon.FamilyOrder

open Set Filter MeasureTheory PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

def IncLe (p q : C(ℝ, ℝ)) := ∀ x y : ℝ, x ≤ y → p y - p x ≤ q y - q x

theorem closed_incLe : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | IncLe p.1 p.2} := by
  simp only [IncLe,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

abbrev DirectionPath := CadlagPath C(ℝ, ℝ)

def OrderedDirections (g : DirectionPath) : Prop :=
  (∀ d, g.val d 0 = 0) ∧ ∀ a b, a ≤ b → IncLe (g.val a) (g.val b)

theorem OrderedDirections.rational_iff (g : DirectionPath) :
    OrderedDirections g ↔ (∀ d : ℚ, g.val d 0 = 0) ∧
      ∀ a b : ℚ, a < b → IncLe (g.val a) (g.val b) := by
  refine ⟨fun h => ⟨fun d => h.1 _,fun a b h' => h.2 _ _ (Rat.cast_le.mpr h'.le)⟩,?_⟩
  rintro ⟨hp,ho⟩
  have seq (v : ℝ) : ∃ u : ℕ → ℚ, (∀ k, v < (u k : ℝ)) ∧
      Tendsto (fun k => (u k : ℝ)) atTop (𝓝 v) ∧ Tendsto (fun k => g.val (u k)) atTop (𝓝 (g.val v)) := by
    obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
      (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) v
    exact ⟨u,hu,ht,(g.property.isRightContinuous v).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hu⟩)⟩
  constructor
  · intro d
    obtain ⟨u,_,_,h⟩ := seq d
    exact tendsto_nhds_unique (((continuous_eval_const 0).tendsto _).comp h)
      (tendsto_const_nhds.congr' (.of_forall fun n => (hp (u n)).symm))
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab
  · exact fun _ _ _ => le_rfl
  obtain ⟨u,_,ht,hu⟩ := seq a
  obtain ⟨v,hv,_,hv'⟩ := seq b
  refine closed_incLe.mem_of_tendsto (hu.prodMk_nhds hv') ?_
  filter_upwards [ht.eventually (gt_mem_nhds hab)] with n hn
  exact ho (u n) (v n) (Rat.cast_lt.mp (hn.trans (hv n)))

theorem measurableSet_orderedDirections : MeasurableSet {g | OrderedDirections g} := by
  simp only [OrderedDirections.rational_iff,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun d => ?_)
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp (measurable_eval _))
      measurable_const
  · exact ((measurable_eval _).prodMk (measurable_eval _)) closed_incLe.measurableSet

end
end StationaryHorizon
