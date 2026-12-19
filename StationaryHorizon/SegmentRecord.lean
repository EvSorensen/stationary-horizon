import StationaryHorizon.RecordWindow

open Set MeasureTheory
open scoped NNReal

namespace StationaryHorizon

noncomputable section

abbrev WindowPath := C(Icc (0:ℝ) 3,ℝ)

def windowValue (p : WindowPath) (t : ℝ) :=
  p (projIcc 0 3 (by norm_num : (0:ℝ) ≤ 3) t)

def segmentRecord (j : Bool) : Set (Quad WindowPath) :=
  {p | WindowRecord (windowValue p.1.1) (windowValue p.1.2)
    (windowValue p.2.1) (windowValue (pickLine j p.2))}

theorem windowRecord_iff (a b c k : ℝ → ℝ) :
    WindowRecord a b c k ↔ ∃ x : Icc (1:ℝ) 2, ∀ y : Icc (0:ℝ) 3,
      b (min y.val x.val) - a (min y.val x.val) ≤ b x - a x ∧
      b (min y.val x.val) + k (min y.val x.val) ≤ b x + k x ∧
      a (max y.val x.val) + c (max y.val x.val) ≤ a x + c x := by
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,hl,hr⟩
    refine ⟨⟨x,hx,hx'⟩,fun y => ?_⟩
    have hh := hl (min y.val x)
      ⟨le_min y.property.1 (zero_le_one.trans hx),min_le_right _ _⟩
    exact ⟨hh.1,hh.2,hr (max y.val x)
      ⟨le_max_right _ _,max_le y.property.2 (hx'.trans (by norm_num))⟩⟩
  rintro ⟨⟨x,hx,hx'⟩,h⟩
  refine ⟨x,⟨hx,hx'⟩,fun y hy => ?_,fun y hy => ?_⟩
  · have hh := h ⟨y,hy.1,hy.2.trans (hx'.trans (by norm_num))⟩
    simp only [min_eq_left hy.2] at hh
    exact ⟨hh.1,hh.2.1⟩
  · have hh := h ⟨y,(zero_le_one.trans hx).trans hy.1,hy.2⟩
    simpa only [max_eq_left hy.1] using hh.2.2

theorem segmentRecord_measurable (j : Bool) : MeasurableSet (segmentRecord j) := by
  apply IsClosed.measurableSet
  unfold segmentRecord
  simp only [windowRecord_iff]
  apply compact_witness_closed
  have hj : Continuous (pickLine (α := WindowPath) j) := by
    cases j
    · exact continuous_fst
    · exact continuous_snd
  simp only [ofPred_forall,ofPred_and,windowValue]
  apply isClosed_iInter
  intro y
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

end
end StationaryHorizon
