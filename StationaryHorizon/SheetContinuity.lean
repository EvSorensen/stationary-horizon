module

public import StationaryHorizon.SheetLimit

@[expose] public section

open Filter MeasureTheory PathLaws PathLaws.Queues Set
open scoped Topology

namespace StationaryHorizon

variable {L : C(ℝ × ℝ, ℝ)} {p : PinnedPath}

/-- Maximizers at the two ends of an interval confine the variational
problem at all intermediate points to a single compact set. -/
theorem sheet_window (hq : ∀ a b x y : ℝ, a ≤ b → x ≤ y →
      L (a,y) + L (b,x) ≤ L (a,x) + L (b,y))
    {l r a b : ℝ} (ha : ∀ z : ℝ, p z + L (z,l) ≤ p a + L (a,l))
    (hb : ∀ z : ℝ, p z + L (z,r) ≤ p b + L (b,r)) (x : ℝ) (hx : x ∈ Icc l r) :
    ∃ z ∈ Icc (min a b) (max a b), ∀ y : ℝ, p y + L (y,x) ≤ p z + L (z,x) := by
  let f (z : ℝ) := p z + L (z,x)
  have hc : Continuous f := p.val.continuous.add
    (L.continuous.comp (continuous_id.prodMk continuous_const))
  have ha' : a ∈ Icc (min a b) (max a b) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hb' : b ∈ Icc (min a b) (max a b) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha'⟩ hc.continuousOn
  refine ⟨z, hz, fun y => ?_⟩
  by_cases hy : a ≤ y
  · by_cases hy' : y ≤ b
    · exact hm (show y ∈ Icc (min a b) (max a b) from ⟨ha'.1.trans hy, hy'.trans hb'.2⟩)
    · exact le_trans (by unfold f; linarith only [hb y, hq b y x r (le_of_not_ge hy') hx.2])
        (show f b ≤ f z from hm hb')
  · exact le_trans (by unfold f; linarith only [ha y, hq y a l x (le_of_not_ge hy) hx.1])
      (show f a ≤ f z from hm ha')

theorem sheetHeight_eq {x z : ℝ} (hz : ∀ y : ℝ, p y + L (y,x) ≤ p z + L (z,x)) :
    sheetHeight L p x = p z + L (z,x) := by
  exact IsGreatest.csSup_eq ⟨mem_range_self z, by rintro _ ⟨y, rfl⟩; exact hz y⟩

/-- It suffices to know that a maximizer exists at each integer endpoint.
Local uniform continuity in the terminal coordinate then controls the supremum. -/
theorem sheet_regular (hq : ∀ a b x y : ℝ, a ≤ b → x ≤ y →
      L (a,y) + L (b,x) ≤ L (a,x) + L (b,y))
    (ha : ∀ m : ℕ, ∃ a : ℝ, ∀ y : ℝ, p y + L (y,-(m:ℝ)) ≤ p a + L (a,-(m:ℝ)))
    (hb : ∀ m : ℕ, ∃ b : ℝ, ∀ y : ℝ, p y + L (y,(m:ℝ)) ≤ p b + L (b,(m:ℝ))) :
    Continuous (sheetHeight L p) ∧
    ∀ x : ℝ, ∃ z : ℝ, ∀ y : ℝ, p y + L (y,x) ≤ p z + L (z,x) := by
  rw [continuous_iff_continuousAt, ← forall_and]
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  obtain ⟨a, ha'⟩ := ha m
  obtain ⟨b, hb'⟩ := hb m
  obtain ⟨z, hz, hz'⟩ := sheet_window hq ha' hb' x (abs_le.mp hm.le)
  refine ⟨?_, z, hz'⟩
  let K := Icc (min a b) (max a b)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let G : C(ℝ × K, ℝ) := ⟨fun t => L (t.2,t.1), L.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  have ht : Tendsto G.curry (𝓝 x) (𝓝 (G.curry x)) := G.curry.continuous.continuousAt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Icc_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2,
    Metric.tendsto_nhds.mp ht ε hε] with u hu hdist
  obtain ⟨v, hv, hv'⟩ := sheet_window hq ha' hb' u hu
  have he (w : ℝ) (hw : w ∈ K) : |L (w,u) - L (w,x)| < ε := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
      (f := G.curry u) (g := G.curry x) ⟨w, hw⟩) hdist
  rw [Real.dist_eq, sheetHeight_eq hv', sheetHeight_eq hz']
  exact abs_lt.mpr ⟨by linarith only [hv' z, (abs_lt.mp (he z hz)).1],
    by linarith only [hz' v, (abs_lt.mp (he v hv)).2]⟩

end StationaryHorizon
