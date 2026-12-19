import StationaryHorizon.PairedArrivals
import StationaryHorizon.PairGrid
import StationaryHorizon.CellMatch

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal NNReal

namespace StationaryHorizon

noncomputable section

variable {g : ℝ → PinnedPath} {t k : ℝ≥0} {a b : ℝ} {A B : Set WienerPath}

/-- Matching left marks at the jumps identified by the right endpoint. -/
def LeftMatch (g : ℝ → PinnedPath) (t : ℝ≥0) (B : Set WienerPath) (a b : ℝ) : Prop :=
  ∀ ξ ∈ Ioc a b ∩ incrementJumps g 0 t,
    onsetMark (leftIncrement (g a) (g b)) ∈ B ↔ onsetMark (backwardJump g ξ) ∈ B

theorem LeftMatch.factor (hl : LeftMatch g t B a b)
    (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    (ht : 0 < t) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    pairedArrivals g (pairBox t a b B A) =
      B.indicator (fun _ => (1:ℝ≥0∞)) (onsetMark (leftIncrement (g a) (g b))) *
        markedArrivals g (markedBox t a b A) := by
  rw [pairBox_count hd ho ht hB hA,markedBox_count hd ho ht hA,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ξ
  by_cases hξ : ξ ∈ Ioc a b ∩ incrementJumps g 0 t
  · by_cases hb : onsetMark (backwardJump g ξ) ∈ B
    · have ha := (hl ξ hξ).mpr hb
      simp only [indicator,mem_ofPred_eq]
      split_ifs <;> simp_all only [one_mul] <;> tauto
    · have hn := mt (hl ξ hξ).mp hb
      simp [indicator,hξ,hb,hn]
  · simp [indicator,hξ]

theorem pairGrid_exact (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    (ht : 0 < t) (hw : ChangeWitness g t)
    (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hk : ∀ w v : WienerPath, (∀ s ≤ k, w s = v s) → (w ∈ A ↔ v ∈ A))
    (n : ℕ) (hab : a < b)
    (hm : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → v-u = (b-a)/2^n →
      CellMatch g t k u v ∧ LeftMatch g t B u v) :
    pairGrid g t B A n a b = pairedArrivals g (pairBox t a b B A) := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨hr,hl⟩ := hm a b le_rfl hab le_rfl (by simp)
    rw [pairGrid,pairCell_eq,hr.exact_count hd ho ht hab hw hA hk,hl.factor hd ho ht hB hA]
  | succ n ih =>
    have hl : a < (a+b)/2 := by linarith
    have hr : (a+b)/2 < b := by linarith
    rw [pairGrid,pairBox_split g t hB hA hl.le hr.le]
    refine congrArg₂ (· + ·) (ih hl ?_) (ih hr ?_)
    · intro u v hau huv hv h
      apply hm u v hau huv (hv.trans hr.le)
      rw [h,pow_succ]
      ring
    · intro u v hu huv hvb h
      apply hm u v (hl.le.trans hu) huv hvb
      rw [h,pow_succ]
      ring

end
end StationaryHorizon
