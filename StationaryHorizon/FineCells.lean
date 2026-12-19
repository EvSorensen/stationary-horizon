import StationaryHorizon.CellMatch

open MeasureTheory Filter PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped Topology NNReal

namespace StationaryHorizon

variable {g : ℝ → PinnedPath} {t k : ℝ≥0} {A : Set WienerPath} {a b : ℝ}

theorem grid_exact_of_match (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    (ht : 0 < t) (hw : ChangeWitness g t)
    (hA : MeasurableSet A) (hk : ∀ w v : WienerPath, (∀ s ≤ k, w s = v s) → (w ∈ A ↔ v ∈ A))
    (n : ℕ) (hab : a < b)
    (hm : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → v-u = (b-a)/2^n → CellMatch g t k u v) :
    markGrid g t A n a b = markedArrivals g (markedBox t a b A) := by
  induction n generalizing a b with
  | zero => exact (hm a b le_rfl hab le_rfl (by simp)).exact_count hd ho ht hab hw hA hk
  | succ n ih =>
    have hl : a < (a+b)/2 := by linarith
    have hr : (a+b)/2 < b := by linarith
    rw [markGrid,markedBox_split g t hA hl.le hr.le]
    refine congrArg₂ (· + ·) (ih hl ?_) (ih hr ?_)
    · intro u v hau huv hv h
      apply hm u v hau huv (hv.trans hr.le)
      rw [h,pow_succ]
      ring
    · intro u v hu huv hvb h
      apply hm u v (hl.le.trans hu) huv hvb
      rw [h,pow_succ]
      ring

theorem fine_cells_match (k : ℝ≥0)
    (hf : (Ioc a b ∩ incrementJumps g 0 t).Finite)
    (hs : ∀ ξ : ℝ, ∀ K : Set ℝ, IsCompact K →
      ∃ ε : ℝ, 0 < ε ∧ (∀ u ∈ Ioo (ξ-ε) ξ, ∀ x ∈ K, g u x = leftProfile g ξ x) ∧
        (∀ u ∈ Ioo ξ (ξ+ε), ∀ x ∈ K, g u x = g ξ x)) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      v-u = (b-a)/2^n → CellMatch g t k u v := by
  have hlim : Tendsto (fun n : ℕ => (b-a)/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ Ioc a b ∩ incrementJumps g 0 t,
      ∀ u v : ℝ, ξ ∈ Ioc u v → v-u = (b-a)/2^n →
        ∀ s : ℝ≥0, s ≤ t+k → g u s = leftProfile g ξ s ∧ g v s = g ξ s := by
    refine (eventually_all_finite hf).mpr fun ξ _ => ?_
    obtain ⟨ε,hε,hl,hr⟩ := hs ξ (Icc 0 ((t+k:ℝ≥0):ℝ)) isCompact_Icc
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    rintro u v ⟨hu,hv⟩ he s hst
    have hx : (s:ℝ) ∈ Icc 0 ((t+k:ℝ≥0):ℝ) := ⟨s.2,hst⟩
    change (b-a)/2^n < ε at hn
    refine ⟨hl u ⟨by linarith,hu⟩ _ hx,?_⟩
    rcases hv.eq_or_lt with rfl|hv
    · rfl
    exact hr v ⟨hv,by linarith⟩ _ hx
  filter_upwards [hp] with n hn
  intro u v hau _ hvb he ξ hξ
  exact hn ξ ⟨⟨hau.trans_lt hξ.1.1,hξ.1.2.trans hvb⟩,hξ.2⟩ u v hξ.1 he

end StationaryHorizon
