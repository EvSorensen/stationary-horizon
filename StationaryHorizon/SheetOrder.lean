module

public import StationaryHorizon.SheetTransfer

@[expose] public section

open Filter Set PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

variable {L : C(ℝ × ℝ, ℝ)} {p q l r : PinnedPath} {x y : ℝ}

/-- A quadrangle inequality for the kernel preserves the order of
spatial increments, including ties between competing maximizers. -/
theorem sheet_increment_order (hL : OrderedSheet L)
    (hpq : ∀ a b : ℝ, a ≤ b → p b - p a ≤ q b - q a)
    (hx : ∀ f ∈ ({p,q} : Set PinnedPath), ∃ z : ℝ, ∀ w : ℝ,
      f w + L (w,x) ≤ f z + L (z,x))
    (hy : ∀ f ∈ ({p,q} : Set PinnedPath), ∃ z : ℝ, ∀ w : ℝ,
      f w + L (w,y) ≤ f z + L (z,y)) (hxy : x ≤ y) :
    sheetHeight L p y - sheetHeight L p x ≤ sheetHeight L q y - sheetHeight L q x := by
  obtain ⟨a, ha⟩ := hy p (by simp)
  obtain ⟨b, hb⟩ := hx q (by simp)
  obtain ⟨u, hu⟩ := hx p (by simp)
  obtain ⟨v, hv⟩ := hy q (by simp)
  rw [sheetHeight_eq ha, sheetHeight_eq hb, sheetHeight_eq hu, sheetHeight_eq hv]
  rcases le_total a b with hab | hba
  · linarith only [hL a b x y hab hxy, hu a, hv b]
  · linarith only [hpq b a hba, hu b, hv a]

/-- Extremizers of the two bounding profiles localize every intermediate
profile at the same endpoint. -/
theorem sheet_between {a b : ℝ}
    (hl : ∀ u v : ℝ, u ≤ v → l v - l u ≤ p v - p u)
    (hr : ∀ u v : ℝ, u ≤ v → p v - p u ≤ r v - r u)
    (ha : ∀ w : ℝ, l w + L (w,x) ≤ l a + L (a,x))
    (hb : ∀ w : ℝ, r w + L (w,x) ≤ r b + L (b,x)) :
    ∃ z ∈ Icc (min a b) (max a b), ∀ w : ℝ, p w + L (w,x) ≤ p z + L (z,x) := by
  let f (z : ℝ) := p z + L (z,x)
  have hc : Continuous f := p.val.continuous.add
    (L.continuous.comp (continuous_id.prodMk continuous_const))
  have ha' : a ∈ Icc (min a b) (max a b) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hb' : b ∈ Icc (min a b) (max a b) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha'⟩ hc.continuousOn
  refine ⟨z, hz, fun w => ?_⟩
  by_cases h : a ≤ w
  · by_cases h' : w ≤ b
    · exact hm (show w ∈ Icc (min a b) (max a b) from ⟨ha'.1.trans h, h'.trans hb'.2⟩)
    · exact le_trans (by unfold f; linarith only [hb w, hr b w (le_of_not_ge h')])
        (show f b ≤ f z from hm hb')
  · exact le_trans (by unfold f; linarith only [ha w, hl w a (le_of_not_ge h)])
      (show f a ≤ f z from hm ha')

/-- On an interval in the increment order the variational height is
continuous in the initial profile for compact-open convergence. -/
theorem sheetHeight_tendsto {ι : Type*} {u : Filter ι} {f : ι → PinnedPath}
    {a b : ℝ} (ha : ∀ w : ℝ, l w + L (w,x) ≤ l a + L (a,x))
    (hb : ∀ w : ℝ, r w + L (w,x) ≤ r b + L (b,x))
    (hl : ∀ v w : ℝ, v ≤ w → l w - l v ≤ p w - p v)
    (hr : ∀ v w : ℝ, v ≤ w → p w - p v ≤ r w - r v)
    (he : ∀ᶠ i in u, (∀ v w : ℝ, v ≤ w → l w - l v ≤ f i w - f i v) ∧
      (∀ v w : ℝ, v ≤ w → f i w - f i v ≤ r w - r v))
    (ht : Tendsto (fun i => (f i).val) u (𝓝 p.val)) :
    Tendsto (fun i => sheetHeight L (f i) x) u (𝓝 (sheetHeight L p x)) := by
  let K := Icc (min a b) (max a b)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun g : C(ℝ, ℝ) => g.restrict K) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hu := (hc.tendsto p.val).comp ht
  obtain ⟨z, hz, hz'⟩ := sheet_between hl hr ha hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he, Metric.tendsto_nhds.mp hu ε hε] with i hi hdist
  obtain ⟨v, hv, hv'⟩ := sheet_between (p := f i) hi.1 hi.2 ha hb
  have hd (w : ℝ) (hw : w ∈ K) : |f i w - p w| < ε := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
      (f := (f i).val.restrict K) (g := p.val.restrict K) ⟨w, hw⟩) hdist
  rw [Real.dist_eq, sheetHeight_eq hv', sheetHeight_eq hz']
  exact abs_lt.mpr ⟨by linarith only [hv' z, (abs_lt.mp (hd z hz)).1],
    by linarith only [hz' v, (abs_lt.mp (hd v hv)).2]⟩

end StationaryHorizon
