import StationaryHorizon.RecordWindow

open Set

namespace StationaryHorizon

def SameWindow (q : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 3, g t = q*(f t - f 0)

theorem sameWindow_record {a b c k a' b' c' k' : ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (ha : SameWindow q a a') (hb : SameWindow q b b')
    (hc : SameWindow q c c') (hk : SameWindow q k k') :
    WindowRecord a' b' c' k' ↔ WindowRecord a b c k := by
  unfold WindowRecord
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have h : x ∈ Icc (0:ℝ) 3 := ⟨zero_le_one.trans hx.1,hx.2.trans (by norm_num)⟩
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro y hy
      have hy' : y ∈ Icc (0:ℝ) 3 := ⟨hy.1,hy.2.trans h.2⟩
      have hh := hl y hy
      rw [ha _ hy',ha _ h,hb _ hy',hb _ h,hk _ hy',hk _ h] at hh
      exact ⟨by apply le_of_mul_le_mul_left _ hq; linarith only [hh.1],
        by apply le_of_mul_le_mul_left _ hq; linarith only [hh.2]⟩
    · intro y hy
      have hy' : y ∈ Icc (0:ℝ) 3 := ⟨h.1.trans hy.1,hy.2⟩
      have hh := hr y hy
      rw [ha _ hy',ha _ h,hc _ hy',hc _ h] at hh
      apply le_of_mul_le_mul_left _ hq
      linarith only [hh]
  · rintro ⟨hl,hr⟩
    constructor
    · intro y hy
      have hy' : y ∈ Icc (0:ℝ) 3 := ⟨hy.1,hy.2.trans h.2⟩
      rw [ha _ hy',ha _ h,hb _ hy',hb _ h,hk _ hy',hk _ h]
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left (hl y hy).1 hq.le],
        by linarith only [mul_le_mul_of_nonneg_left (hl y hy).2 hq.le]⟩
    · intro y hy
      have hy' : y ∈ Icc (0:ℝ) 3 := ⟨h.1.trans hy.1,hy.2⟩
      rw [ha _ hy',ha _ h,hc _ hy',hc _ h]
      linarith only [mul_le_mul_of_nonneg_left (hr y hy) hq.le]

end StationaryHorizon
