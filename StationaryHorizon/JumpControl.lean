import StationaryHorizon.DifferenceUpper

open PathLaws PathLaws.Queues PathLaws.Cadlag Set MeasureTheory
open scoped ENNReal

namespace StationaryHorizon

variable {g : ℝ → PinnedPath} {d a b : ℝ}

/-- All jumps in a direction window are controlled by the same
difference of the two endpoint profiles. -/
theorem jump_control (hd : IsCadlag (fun u => (g u).val))
    (ho : ∀ u v : ℝ, u ≤ v → ∀ x y : ℝ, x ≤ y → g u y - g u x ≤ g v y - g v x)
    (ht : d ∈ Ioc a b) {x y : ℝ} (hxy : x ≤ y) :
    jumpProfile g d y - jumpProfile g d x ≤
      profileDifference g a b y - profileDifference g a b x := by
  obtain ⟨h₁,_,h₂⟩ := jump_bounds hd ho ht hxy
  unfold jumpProfile profileDifference
  linarith only [h₁,h₂]

theorem jump_dist (hd : IsCadlag (fun u => (g u).val))
    (ho : ∀ u v : ℝ, u ≤ v → ∀ x y : ℝ, x ≤ y → g u y - g u x ≤ g v y - g v x)
    (ht : d ∈ Ioc a b) (x y : ℝ) :
    dist (jumpProfile g d x) (jumpProfile g d y) ≤ dist (g a x) (g a y) + dist (g b x) (g b y) := by
  have hh {s t : ℝ} (hst : s ≤ t) :
      dist (jumpProfile g d t) (jumpProfile g d s) ≤ dist (g a t) (g a s) + dist (g b t) (g b s) := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (jumpProfile_mono hd ho d hst)),
      Real.dist_eq,Real.dist_eq]
    refine (jump_control hd ho ht hst).trans ?_
    unfold profileDifference
    linarith only [neg_le_abs (g a t-g a s),le_abs_self (g b t-g b s)]
  rcases le_total y x with he|he
  · exact hh he
  rw [dist_comm,dist_comm (g a x),dist_comm (g b x)]
  exact hh he

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.jump_upper (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, dimH {x | ∀ ε > 0, jumpProfile (G ω) d (x-ε) <
      jumpProfile (G ω) d (x+ε)} ≤ (1/2:ℝ≥0∞) := by
  filter_upwards [h.order hd,ae_all_iff.mpr fun n : ℕ =>
    h.difference_upper hm hd (show -((n:ℝ)+1) < (n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]
    with ω ho hu
  intro d
  obtain ⟨n,hn⟩ := exists_nat_gt |d|
  have ht : d ∈ Ioc (-((n:ℝ)+1)) (n+1) :=
    ⟨by linarith [neg_le_abs d],by linarith [le_abs_self d]⟩
  refine le_trans (dimH_mono ?_) (hu n)
  intro x hx ε he
  exact sub_pos.mp ((sub_pos.mpr (hx ε he)).trans_le
    (jump_control (hd ω) ho ht (show x-ε ≤ x+ε by linarith)))

end StationaryHorizon
