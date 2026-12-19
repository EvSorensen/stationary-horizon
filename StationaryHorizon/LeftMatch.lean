import StationaryHorizon.PairMatch
import StationaryHorizon.FineCells

open MeasureTheory Filter PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal Topology

namespace StationaryHorizon

variable {g : ℝ → PinnedPath} {t : ℝ≥0} {B : Set WienerPath} {a b : ℝ}

theorem left_marks_match (hB : MarkTest B)
    (hf : (Ioc a b ∩ incrementJumps g 0 t).Finite)
    (hh : ∀ ξ ∈ Ioc a b ∩ incrementJumps g 0 t, (PositiveTimes (backwardJump g ξ)).Nonempty)
    (hs : ∀ ξ : ℝ, ∀ K : Set ℝ, IsCompact K →
      ∃ ε : ℝ, 0 < ε ∧ (∀ u ∈ Ioo (ξ-ε) ξ, ∀ x ∈ K, g u x = leftProfile g ξ x) ∧
        (∀ u ∈ Ioo ξ (ξ+ε), ∀ x ∈ K, g u x = g ξ x)) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      v-u = (b-a)/2^n → LeftMatch g t B u v := by
  obtain ⟨k,hk⟩ := hB.window
  have hlim : Tendsto (fun n : ℕ => (b-a)/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ Ioc a b ∩ incrementJumps g 0 t,
      ∀ u v : ℝ, ξ ∈ Ioc u v → v-u = (b-a)/2^n →
        (onsetMark (leftIncrement (g u) (g v)) ∈ B ↔ onsetMark (backwardJump g ξ) ∈ B) := by
    refine (eventually_all_finite hf).mpr fun ξ hξ => ?_
    obtain ⟨s,hs₀,hs₁⟩ := hh ξ hξ
    obtain ⟨ε,hε,hl,hr⟩ := hs ξ (Icc (-((s+k:ℝ≥0):ℝ)) 0) isCompact_Icc
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    rintro u v ⟨hu,hv⟩ he
    apply Iff.symm
    apply hk
    apply onsetMark_local (k := k) hs₀ hs₁
    intro x hx
    have hx' : -(x:ℝ) ∈ Icc (-((s+k:ℝ≥0):ℝ)) 0 :=
      ⟨neg_le_neg (NNReal.coe_le_coe.mpr hx),neg_nonpos.mpr x.2⟩
    change (b-a)/2^n < ε at hn
    have hv' : g v (-(x:ℝ)) = g ξ (-(x:ℝ)) := by
      rcases hv.eq_or_lt with rfl|hv
      · rfl
      exact hr v ⟨hv,by linarith⟩ _ hx'
    change -(g ξ (-(x:ℝ)) - leftProfile g ξ (-(x:ℝ))) = g u (-(x:ℝ)) - g v (-(x:ℝ))
    rw [hl u ⟨by linarith,hu⟩ _ hx',hv',neg_sub]
  filter_upwards [hp] with n hn
  intro u v hau _ hvb he ξ hξ
  exact hn ξ ⟨⟨hau.trans_lt hξ.1.1,hξ.1.2.trans hvb⟩,hξ.2⟩ u v hξ.1 he

end StationaryHorizon
