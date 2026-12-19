import StationaryHorizon.GridExpectation

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace StationaryHorizon

noncomputable section

/-- Sum increases along the dyadic grid, truncating each increase at M. -/
def cappedGrid (M : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => min M (f b - f a)
  | n+1, a, b => cappedGrid M f n a ((a+b)/2) + cappedGrid M f n ((a+b)/2) b

def cappedMass (M : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (cappedGrid M f n a b)

variable {M a b d δ ε : ℝ} {f g : ℝ → ℝ}

theorem measurable_cappedMass {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hm : ∀ t, Measurable fun ω => F ω t) (M a b : ℝ) :
    Measurable (fun ω => cappedMass M (F ω) a b) := by
  apply Measurable.iSup
  intro n
  apply Measurable.ennreal_ofReal
  induction n generalizing a b with
  | zero => exact measurable_const.min ((hm b).sub (hm a))
  | succ n ih => exact (ih a _).add (ih _ b)

theorem cappedMass_bound (hM : 0 ≤ M) (f : ℝ → ℝ) (a b : ℝ) :
    cappedMass M f a b ≤ ENNReal.ofReal M * totalChanges f a b := by
  apply iSup_le
  intro n
  refine le_trans ?_ (mul_le_mul_right (le_iSup (fun j => (gridChanges f j a b : ℝ≥0∞)) n) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hM]
  apply ENNReal.ofReal_le_ofReal
  induction n generalizing a b with
  | zero =>
    by_cases he : f a = f b
    · simp [gridChanges,cappedGrid,he,hM]
    · simp [gridChanges,cappedGrid,he]
  | succ n ih =>
    rw [gridChanges,cappedGrid,Nat.cast_add,mul_add]
    exact add_le_add (ih _ _) (ih _ _)

theorem cappedGrid_mono (hM : 0 ≤ M) (hf : Monotone f) (hab : a ≤ b) :
    Monotone (fun n => cappedGrid M f n a b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a b with
  | zero =>
    simp only [cappedGrid]
    have hx := hf (show a ≤ (a+b)/2 by linarith)
    have hy := hf (show (a+b)/2 ≤ b by linarith)
    · apply min_le_iff.mpr
      by_cases h : M ≤ f ((a+b)/2) - f a
      · left
        rw [min_eq_left h]
        exact le_add_of_nonneg_right (le_min hM (sub_nonneg.mpr hy))
      rw [min_eq_right (le_of_not_ge h)]
      by_cases h' : M ≤ f b - f ((a+b)/2)
      · left
        rw [min_eq_left h']
        exact le_add_of_nonneg_left (sub_nonneg.mpr hx)
      · right
        rw [min_eq_right (le_of_not_ge h')]
        linarith
  | succ n ih =>
    conv_lhs => rw [cappedGrid]
    conv_rhs => rw [cappedGrid]
    exact add_le_add (ih (by linarith)) (ih (by linarith))

theorem cappedGrid_compare (h : Monotone (fun t => f t - g t)) (M : ℝ)
    (n : ℕ) (hab : a ≤ b) : cappedGrid M g n a b ≤ cappedGrid M f n a b := by
  induction n generalizing a b with
  | zero => exact min_le_min le_rfl (by linarith [h hab])
  | succ n ih =>
    rw [cappedGrid,cappedGrid]
    exact add_le_add (ih (by linarith)) (ih (by linarith))

/-- A jump isolated at resolution ε contributes at least δ to the
difference whenever the cell containing it is fine enough. -/
theorem cappedGrid_witness (h : Monotone (fun t => f t - g t))
    (hw : ∀ u v, d-ε < u → u < d → d ≤ v → v < d+ε →
      min M (g v-g u) + δ ≤ min M (f v-f u))
    (n : ℕ) (had : a < d) (hdb : d ≤ b) (hn : (b-a)/2^n < ε) :
    cappedGrid M g n a b + δ ≤ cappedGrid M f n a b := by
  induction n generalizing a b with
  | zero =>
    simp only [pow_zero, div_one] at hn
    exact hw a b (by linarith) had hdb (by linarith)
  | succ n ih =>
    rw [cappedGrid,cappedGrid]
    rw [pow_succ, ← div_div] at hn
    have hm : a ≤ (a+b)/2 := by linarith
    have hp : (a+b)/2 ≤ b := by linarith
    by_cases hd : d ≤ (a+b)/2
    · have hl := ih had hd (by rw [show (a+b)/2-a = (b-a)/2 by ring, div_right_comm]; exact hn)
      linarith only [hl,cappedGrid_compare h M n hp]
    · have hr := ih (lt_of_not_ge hd) hdb
        (by rw [show b-(a+b)/2 = (b-a)/2 by ring, div_right_comm]; exact hn)
      linarith only [hr,cappedGrid_compare h M n hm]

theorem cappedMass_compare (h : Monotone (fun t => f t - g t)) (M : ℝ)
    (hab : a ≤ b) : cappedMass M g a b ≤ cappedMass M f a b :=
  iSup_mono fun n => ENNReal.ofReal_le_ofReal (cappedGrid_compare h M n hab)

/-- In a sufficiently fine grid, a fixed jump contributes its entire
extra height provided the larger jump lies below the cap. -/
theorem cappedMass_witness (hg : Monotone g) (h : Monotone (fun t => f t - g t))
    (hM : 0 ≤ M) (had : a < d) (hdb : d ≤ b) (he : 0 < ε) (hδ : 0 ≤ δ)
    (hw : ∀ u v, d-ε < u → u < d → d ≤ v → v < d+ε →
      g v - g u + δ ≤ f v - f u ∧ f v - f u ≤ M) :
    cappedMass M g a b + ENNReal.ofReal δ ≤ cappedMass M f a b := by
  have ht : Tendsto (fun n : ℕ => (b-a)/2^n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  unfold cappedMass
  rw [ENNReal.iSup_add]
  apply iSup_le
  intro k
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop k).and (ht.eventually (gt_mem_nhds he))).exists
  have hg' : 0 ≤ cappedGrid M g k a b := by
    have hh := cappedGrid_mono (M := M) hM hg (had.le.trans hdb) (Nat.zero_le k)
    exact (le_min hM (sub_nonneg.mpr (hg (had.le.trans hdb)))).trans hh
  apply le_iSup_of_le n
  rw [← ENNReal.ofReal_add hg' hδ]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add_left (cappedGrid_mono hM hg (had.le.trans hdb) hn) δ).trans
    (cappedGrid_witness h ?_ n had hdb hn')
  intro u v h₁ h₂ h₃ h₄
  obtain ⟨hl,hu⟩ := hw u v h₁ h₂ h₃ h₄
  rw [min_eq_right hu]
  exact (add_le_add_left (min_le_right _ _) _).trans hl

end
end StationaryHorizon
