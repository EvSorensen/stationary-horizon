import Mathlib.Tactic

open Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def gridStart (δ : ℝ≥0) (i : ℕ) : ℝ := 1 + (i:ℝ) * δ

theorem grid_cover {δ : ℝ≥0} {x : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : x ∈ Icc 1 (gridStart δ n)) :
    ∃ i : Fin n, x ∈ Icc (gridStart δ i) (gridStart δ i + δ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he : gridStart δ (n+1) = gridStart δ n + δ := by
      simp only [gridStart,Nat.cast_succ]; ring
    by_cases hl : gridStart δ n ≤ x
    · exact ⟨⟨n,by omega⟩,hl,he ▸ hx.2⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by
      intro h
      subst n
      exact hl (by simpa [gridStart] using hx.1))
    obtain ⟨i,hi⟩ := ih hn' ⟨hx.1,le_of_not_ge hl⟩
    exact ⟨i.castSucc,hi⟩

theorem grid_location {δ : ℝ≥0} {x : ℝ} {n : ℕ}
    (hn : (n:ℝ) * δ = 1) (hx : x ∈ Icc 1 2) :
    ∃ (i : Fin n) (t : Icc (0:ℝ≥0) 1), x = gridStart δ i + (δ:ℝ)*t := by
  have hp : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
  have hd : 0 < (δ:ℝ) := lt_of_le_of_ne δ.2 (by intro e; rw [← e,mul_zero] at hn; norm_num at hn)
  have he : gridStart δ n = 2 := by unfold gridStart; rw [hn]; norm_num
  obtain ⟨i,hi,hj⟩ := grid_cover (δ := δ) (x := x) hp (by rwa [he])
  let t : ℝ≥0 := ⟨(x-gridStart δ i)/δ, div_nonneg (sub_nonneg.mpr hi) hd.le⟩
  have ht : t ≤ 1 := by
    change (x-gridStart δ i)/(δ:ℝ) ≤ 1
    exact (div_le_one hd).mpr (by linarith)
  refine ⟨i,⟨t,zero_le,ht⟩,?_⟩
  change x = gridStart δ i + (δ:ℝ)*((x-gridStart δ i)/δ)
  rw [mul_div_cancel₀ _ hd.ne']
  ring

theorem grid_sides {δ : ℝ≥0} {x : ℝ} {n : ℕ} {i : Fin n} {t : Icc (0:ℝ≥0) 1}
    (hn : (n:ℝ) * δ = 1) (hx : x = gridStart δ i + (δ:ℝ)*t) {v : ℝ≥0} (hv : v ≤ n) :
    gridStart δ i - (δ:ℝ)*v ∈ Icc 0 x ∧
      gridStart δ i + (δ:ℝ)*((1+v:ℝ≥0):ℝ) ∈ Icc x 3 := by
  have h₁ : (v:ℝ) ≤ n := by exact_mod_cast hv
  have h₂ : (t.val:ℝ) ≤ 1 := by exact_mod_cast t.property.2
  have h₃ : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
  have hd : 0 ≤ (δ:ℝ) := δ.2
  have h₄ := mul_le_mul_of_nonneg_right h₁ hd
  have h₅ := mul_le_mul_of_nonneg_right h₂ hd
  have h₆ := mul_le_mul_of_nonneg_right h₃ hd
  have h₇ : 0 ≤ (δ:ℝ)*v := by positivity
  have h₈ : 0 ≤ (δ:ℝ)*(t.val:ℝ) := by positivity
  have h₉ : 0 ≤ (i.val:ℝ)*δ := by positivity
  rw [NNReal.coe_add,NNReal.coe_one]
  unfold gridStart at hx ⊢
  constructor <;> constructor <;> linarith! only [hx,hn,h₄,h₅,h₆,h₇,h₈,h₉]

end
end StationaryHorizon
