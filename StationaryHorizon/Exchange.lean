module

public import StationaryHorizon.Queue

@[expose] public section

/-! A two-line identity for the deterministic BLPP intertwining argument.
Instead of optimizing over pairs simultaneously, fix the earlier jump and
compare the upper bounds for the later jump on a compact interval. -/

open Set Filter

namespace StationaryHorizon

variable {f : ℝ → ℝ} {w y : ℝ}

/-- If the running maximum grows, the first subsequent crossing of the old
record attains that record and still has it as its running maximum. -/
theorem record_crossing (hf : Continuous f) (ht : Tendsto f atBot atBot)
    (h : pastMax f w < pastMax f y) :
    ∃ x ∈ Icc w y, f x = pastMax f w ∧ pastMax f x = pastMax f w := by
  have hle {a b : ℝ} (hab : a ≤ b) : f a ≤ pastMax f b :=
    le_csSup (past_bdd hf ht b) ⟨a, hab, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (nonempty_Iic.image f) h
  have hwz : w ≤ z := le_of_not_gt fun hzw => hgt.not_ge (hle hzw.le)
  let K := Icc w y ∩ {t | f t = pastMax f w}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hn : K.Nonempty := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hwz hf.continuousOn
      (show pastMax f w ∈ Icc (f w) (f z) from ⟨hle le_rfl, hgt.le⟩)
    exact ⟨x, ⟨hx.1, hx.2.trans hz⟩, he⟩
  obtain ⟨x, ⟨hx, he⟩, hmin⟩ := hc.exists_isLeast hn
  change f x = pastMax f w at he
  refine ⟨x, hx, he, le_antisymm (csSup_le (nonempty_Iic.image f) ?_)
    (pastMax_mono hf ht hx.1)⟩
  rintro _ ⟨t, htx, rfl⟩
  rcases le_total t w with htw | hwt
  · exact hle htw
  by_contra! hgt'
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hwt hf.continuousOn
    (show pastMax f w ∈ Icc (f w) (f t) from ⟨hle le_rfl, hgt'.le⟩)
  have hxu : x ≤ u := hmin (show u ∈ K from ⟨⟨hu.1, hu.2.trans (le_trans htx hx.2)⟩, hue⟩)
  have hxt := hxu.trans hu.2
  exact hgt'.ne (he.symm.trans (congrArg f (le_antisymm hxt htx)))

/-- For a fixed earlier jump w the original and transformed two-line
energies have exactly the same upper bounds over all later jumps. -/
theorem interval_exchange (hf : Continuous f) (ht : Tendsto f atBot atBot)
    (hwy : w ≤ y) (K : ℝ) :
    (∀ x ∈ Icc w y, pastMax f y + pastMax f w + f x - 2 * pastMax f x ≤ K) ↔
    (∀ x ∈ Icc w y, f x ≤ K) := by
  have hm := pastMax_mono hf ht
  have hle {a b : ℝ} (hab : a ≤ b) : f a ≤ pastMax f b :=
    le_csSup (past_bdd hf ht b) ⟨a, hab, rfl⟩
  constructor
  · intro h x hx
    rcases (hm hwy).eq_or_lt with he | hg
    · linarith [h x hx, hm hx.2]
    obtain ⟨u, hu, hfu, hmu⟩ := record_crossing hf ht hg
    linarith [h u hu, hle hx.2]
  · intro h x hx
    rcases (hm hwy).eq_or_lt with he | hg
    · linarith [h x hx, hm hx.1]
    have hk : pastMax f y ≤ K := by
      refine csSup_le (nonempty_Iic.image f) ?_
      rintro _ ⟨t, hty, rfl⟩
      rcases le_total t w with htw | hwt
      · obtain ⟨u, hu, hfu, _⟩ := record_crossing hf ht hg
        exact (hle htw).trans (hfu ▸ h u hu)
      · exact h t ⟨hwt, hty⟩
    linarith [hm hx.1, hle (le_refl x)]

end StationaryHorizon

