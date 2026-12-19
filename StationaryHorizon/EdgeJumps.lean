import StationaryHorizon.JumpCover
import StationaryHorizon.Separation

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : ℝ → PinnedPath} (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    (hf : ∀ x y : ℝ, x < y → ∀ a b : ℝ, (Icc a b ∩ incrementJumps g x y).Finite)
    {a b l r : ℝ} (hab : a < b) (hl : l < 0) (hr : 0 < r)
    (he : ∀ x, g a x = g b x ↔ x ∈ Icc l r)
    (hw : ∀ x y : ℝ, x < y → g a y - g a x < g b y - g b x →
      ∃ t ∈ Ioc a b, t ∈ incrementJumps g x y)

include hd ho hf hab hl hr he hw

/-- Finitely many candidate directions suffice on a window extended one
unit beyond the left endpoint. A witness arbitrarily close to the endpoint
is a witness everywhere to its left by monotonicity. -/
theorem left_edge_jump :
    ∃ t ∈ Ioc a b, (∀ x ∈ Icc l 0, leftProfile g t x = g t x) ∧
      ∀ x < l, g t x < leftProfile g t x := by
  let J := Ioc a b ∩ incrementJumps g (l-1) 0
  have hj : J.Finite := (hf (l-1) 0 (by linarith) a b).subset
    (fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)
  have hx : ∀ᶠ x in 𝓝[<] l, ∃ t ∈ J, t ∈ incrementJumps g x 0 := by
    filter_upwards [Icc_mem_nhdsLT (sub_lt_self l one_pos),self_mem_nhdsWithin] with x hx hxl
    have hlt : x < l := hxl
    have hx0 := hlt.trans hl
    have hn : g a x ≠ g b x := fun h => hlt.not_ge ((he x).mp h).1
    obtain ⟨t,ht,hj'⟩ := hw x 0 hx0 (by
      have hh := ho a b hab.le x 0 hx0.le
      rw [(g a).2, (g b).2] at hh ⊢
      exact hh.lt_of_ne fun h => hn (by linarith))
    exact ⟨t,⟨ht,jump_nested hd ho hx.1 le_rfl hj'⟩,hj'⟩
  obtain ⟨t,ht,ht'⟩ := hj.frequently_exists.mp hx.frequently
  refine ⟨t,ht.1,fun x hx => jump_eq_of_equal hd ho ht.1
    ((he x).mpr ⟨hx.1,hx.2.trans hr.le⟩),fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := (ht'.and_eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx))).exists
  have hu : t ∈ incrementJumps g x 0 := jump_nested hd ho (le_of_lt hy') le_rfl hy
  simpa only [incrementJumps, mem_ofPred_eq, leftProfile_zero hd, (g t).2, zero_sub,
    neg_lt_neg_iff] using hu

theorem right_edge_jump :
    ∃ t ∈ Ioc a b, (∀ x ∈ Icc 0 r, leftProfile g t x = g t x) ∧
      ∀ x > r, leftProfile g t x < g t x := by
  let J := Ioc a b ∩ incrementJumps g 0 (r+1)
  have hj : J.Finite := (hf 0 (r+1) (by linarith) a b).subset
    (fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)
  have hx : ∀ᶠ x in 𝓝[>] r, ∃ t ∈ J, t ∈ incrementJumps g 0 x := by
    filter_upwards [Icc_mem_nhdsGT (lt_add_of_pos_right r one_pos),self_mem_nhdsWithin] with x hx hrx
    have hlt : r < x := hrx
    have hx0 := hr.trans hlt
    have hn : g a x ≠ g b x := fun h => hlt.not_ge ((he x).mp h).2
    obtain ⟨t,ht,hj'⟩ := hw 0 x hx0 (by
      have hh := ho a b hab.le 0 x hx0.le
      rw [(g a).2, (g b).2] at hh ⊢
      exact hh.lt_of_ne fun h => hn (by linarith))
    exact ⟨t,⟨ht,jump_nested hd ho le_rfl hx.2 hj'⟩,hj'⟩
  obtain ⟨t,ht,ht'⟩ := hj.frequently_exists.mp hx.frequently
  refine ⟨t,ht.1,fun x hx => jump_eq_of_equal hd ho ht.1
    ((he x).mpr ⟨hl.le.trans hx.1,hx.2⟩),fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := (ht'.and_eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx))).exists
  have hu : t ∈ incrementJumps g 0 x := jump_nested hd ho le_rfl (le_of_lt hy') hy
  simpa only [incrementJumps, mem_ofPred_eq, leftProfile_zero hd, (g t).2, sub_zero] using hu

omit hd ho hf hab hl hr he hw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- D.5(ix) with the nonempty interval [l,0] on the left. Both
directions can be chosen in the half-open direction interval. -/
theorem HorizonLaws.all_edge_jumps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, a < b → ∀ l r : ℝ, l < 0 → 0 < r →
      (∀ x, G ω a x = G ω b x ↔ x ∈ Icc l r) →
      (∃ t ∈ Ioc a b, (∀ x ∈ Icc l 0, leftProfile (G ω) t x = G ω t x) ∧
        ∀ x < l, G ω t x < leftProfile (G ω) t x) ∧
      (∃ t ∈ Ioc a b, (∀ x ∈ Icc 0 r, leftProfile (G ω) t x = G ω t x) ∧
        ∀ x > r, leftProfile (G ω) t x < G ω t x) := by
  filter_upwards [h.order hc, h.all_jump_counts hm hc, h.all_jump_witnesses hm hc]
    with ω ho' hf' hw'
  intro a b hab' l r hl' hr' he'
  have hfin := fun x y hxy => (hf' x y hxy).1
  exact ⟨left_edge_jump (hc ω) ho' hfin hab' hl' hr' he' (hw' a b hab'),
    right_edge_jump (hc ω) ho' hfin hab' hl' hr' he' (hw' a b hab')⟩

theorem HorizonLaws.dense_jumps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hc : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, Dense {t | (G ω t).val ≠ leftProfile (G ω) t} := by
  filter_upwards [h.all_equality_intervals hm hc, h.all_edge_jumps hm hc] with ω he' hj
  refine dense_iff_exists_between.mpr fun a b hab' => ?_
  obtain ⟨c,hac,hcb⟩ := exists_between hab'
  obtain ⟨l,r,hl',hr',heq⟩ := (he' a c hac).2
  obtain ⟨t,ht,_,hs⟩ := (hj a c hac l r hl' hr' heq).2
  refine ⟨t,?_,ht.1,ht.2.trans_lt hcb⟩
  intro hh
  exact (hs (r+1) (lt_add_of_pos_right _ one_pos)).ne (DFunLike.congr_fun hh.symm _)

end
end StationaryHorizon
