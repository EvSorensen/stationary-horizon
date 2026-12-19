import StationaryHorizon.HorizonHolder
import StationaryHorizon.JumpControl
import StationaryHorizon.VariationImage

open PathLaws PathLaws.Queues PathLaws.Cadlag Set MeasureTheory Filter
open scoped ENNReal Topology

namespace StationaryHorizon

noncomputable section

def holderExponent (n : ℕ) : ℝ := 1/2 - 1/((n:ℝ)+3)

theorem holderExponent_range (n : ℕ) :
    holderExponent n ∈ Ioo 0 (((n:ℝ)+3-1)/(2*((n:ℝ)+3))) := by
  unfold holderExponent
  constructor
  · apply sub_pos.mpr
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · field_simp
    linarith

theorem holderExponent_limit :
    Tendsto (fun n => ENNReal.ofReal (holderExponent n)) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hl : Tendsto holderExponent atTop (𝓝 (1/2)) := by
    have hh := (tendsto_const_nhds (x := (1/2:ℝ))).sub ht
    rw [sub_zero] at hh
    exact hh
  simpa using ENNReal.tendsto_ofReal hl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.jump_holder (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ d x : ℝ, ∃ R : ℝ, |x| < R ∧ ∃ K : ℝ, ∀ y z : ℝ, |y| ≤ R → |z| ≤ R →
      dist (jumpProfile (G ω) d y) (jumpProfile (G ω) d z) ≤ K * dist y z ^ holderExponent n := by
  have hc (a : ℝ) := ae_all_iff.mpr fun j : ℕ =>
    h.window_holder hm a (show 0 < (j:ℝ)+1 by positivity)
      (show 1 < (n:ℝ)+3 by linarith [Nat.cast_nonneg (α := ℝ) n]) (holderExponent_range n)
  filter_upwards [h.order hd,ae_all_iff.mpr fun m : ℕ =>
    (hc (-((m:ℝ)+1))).and (hc (m+1))] with ω ho hu
  intro d x
  obtain ⟨m,hm'⟩ := exists_nat_gt |d|
  obtain ⟨j,hj⟩ := exists_nat_gt |x|
  have ht : d ∈ Ioc (-((m:ℝ)+1)) (m+1) :=
    ⟨by linarith [neg_le_abs d],by linarith [le_abs_self d]⟩
  obtain ⟨A,hA⟩ := (hu m).1 j
  obtain ⟨B,hB⟩ := (hu m).2 j
  refine ⟨(j:ℝ)+1,by linarith,A+B,fun y z hy hz => ?_⟩
  rw [add_mul]
  exact (jump_dist (hd ω) ho ht y z).trans (add_le_add (hA y z hy hz) (hB y z hy hz))

theorem HorizonLaws.jump_lower (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, Tendsto (jumpProfile (G ω) d) atTop atTop →
      Tendsto (jumpProfile (G ω) d) atBot atBot →
      (1/2:ℝ≥0∞) ≤ dimH {x | ∀ ε > 0, jumpProfile (G ω) d (x-ε) <
        jumpProfile (G ω) d (x+ε)} := by
  filter_upwards [h.order hd,ae_all_iff.mpr (h.jump_holder hm hd)] with ω ho hh
  intro d hp hn
  have hc : Continuous (jumpProfile (G ω) d) :=
    (G ω d).val.continuous.sub (leftProfile (G ω) d).continuous
  exact le_of_tendsto' holderExponent_limit fun n =>
    variation_lower hc (jumpProfile_mono (hd ω) ho d) hp hn (holderExponent_range n).1 (hh n d)

end
end StationaryHorizon
