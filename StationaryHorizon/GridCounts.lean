import Mathlib.Tactic
import Mathlib.Topology.Order.Cadlag

open Set Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Values observed at all endpoints of a repeated bisection. -/
def gridValues (f : ℝ → ℝ) : ℕ → ℝ → ℝ → Finset ℝ
  | 0, a, b => {f a, f b}
  | n+1, a, b => gridValues f n a ((a+b)/2) ∪ gridValues f n ((a+b)/2) b

/-- Number of cells whose two endpoint values differ. -/
def gridChanges (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℕ
  | 0, a, b => if f a = f b then 0 else 1
  | n+1, a, b => gridChanges f n a ((a+b)/2) + gridChanges f n ((a+b)/2) b

theorem grid_endpoints (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    f a ∈ gridValues f n a b ∧ f b ∈ gridValues f n a b := by
  induction n generalizing a b with
  | zero => simp [gridValues]
  | succ n ih =>
    rw [gridValues]
    exact ⟨Finset.mem_union_left _ (ih a _).1, Finset.mem_union_right _ (ih _ b).2⟩

theorem grid_nested (f : ℝ → ℝ) (a b : ℝ) :
    Monotone (fun n => gridValues f n a b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a b with
  | zero =>
    intro v hv
    simp only [gridValues, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (grid_endpoints f 1 a b).1
    · exact (grid_endpoints f 1 a b).2
  | succ n ih =>
    exact Finset.union_subset_union (ih a ((a+b)/2)) (ih ((a+b)/2) b)

theorem grid_subset (f : ℝ → ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ↑(gridValues f n a b) ⊆ f '' Icc a b := by
  induction n generalizing a b with
  | zero =>
    intro v hv
    simp only [gridValues, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨a, left_mem_Icc.mpr hab, rfl⟩
    · exact ⟨b, right_mem_Icc.mpr hab, rfl⟩
  | succ n ih =>
    rw [gridValues, Finset.coe_union]
    have ha : a ≤ (a+b)/2 := by linarith
    have hb : (a+b)/2 ≤ b := by linarith
    exact union_subset ((ih ha).trans (image_mono (Icc_subset_Icc le_rfl hb)))
      ((ih hb).trans (image_mono (Icc_subset_Icc ha le_rfl)))

theorem grid_card {f : ℝ → ℝ} (hf : Monotone f) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (gridValues f n a b).card = gridChanges f n a b + 1 := by
  induction n generalizing a b with
  | zero =>
    by_cases h : f a = f b
    · simp [gridValues, gridChanges, h]
    · simp [gridValues, gridChanges, h]
  | succ n ih =>
    let m := (a+b)/2
    have ha : a ≤ m := by unfold m; linarith
    have hb : m ≤ b := by unfold m; linarith
    have he : gridValues f n a m ∩ gridValues f n m b = {f m} := by
      ext v
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx,hy⟩
        obtain ⟨x,hx',rfl⟩ := grid_subset f n ha hx
        obtain ⟨y,hy',he⟩ := grid_subset f n hb hy
        exact le_antisymm (hf hx'.2) ((hf hy'.1).trans_eq he)
      · rintro rfl
        exact ⟨(grid_endpoints f n a m).2, (grid_endpoints f n m b).1⟩
    have hc := Finset.card_union_add_card_inter (gridValues f n a m) (gridValues f n m b)
    rw [he, Finset.card_singleton, ih ha, ih hb] at hc
    rw [gridValues, gridChanges]
    unfold m at hc
    omega

theorem gridChanges_mono {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a ≤ b) :
    Monotone (fun n => gridChanges f n a b) := by
  intro n m hnm
  have h := Finset.card_le_card (grid_nested f a b hnm)
  rw [grid_card hf _ hab, grid_card hf _ hab] at h
  exact Nat.le_of_succ_le_succ h

theorem grid_approx (f : ℝ → ℝ) (n : ℕ) {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ y, x ≤ y ∧ y ≤ x + (b-a) / 2^n ∧ f y ∈ gridValues f n a b := by
  induction n generalizing a b with
  | zero =>
    refine ⟨b, hx.2, ?_, (grid_endpoints f 0 a b).2⟩
    rw [pow_zero, div_one]
    linarith [hx.1]
  | succ n ih =>
    rw [gridValues, pow_succ]
    rcases le_total x ((a+b)/2) with h | h
    · obtain ⟨y,hy,he,hm⟩ := ih (a := a) (b := (a+b)/2) ⟨hx.1,h⟩
      exact ⟨y,hy,he.trans_eq (by ring),Finset.mem_union_left _ hm⟩
    · obtain ⟨y,hy,he,hm⟩ := ih (a := (a+b)/2) (b := b) ⟨h,hx.2⟩
      exact ⟨y,hy,he.trans_eq (by ring),Finset.mem_union_right _ hm⟩

/-- If the dyadic change counts stay bounded, right continuity forces
the entire range to be captured by one finite grid. -/
theorem grid_stabilizes {f : ℝ → ℝ} (hf : Monotone f)
    (hc : ∀ x, ContinuousWithinAt f (Ici x) x) {a b : ℝ} (hab : a ≤ b)
    (hb : BddAbove (range fun n => gridChanges f n a b)) :
    ∃ N, ∀ n ≥ N, ↑(gridValues f n a b) = f '' Icc a b := by
  obtain ⟨N,hN⟩ := Nat.sSup_mem (range_nonempty _) hb
  have he {n m : ℕ} (hn : N ≤ n) (hm : n ≤ m) :
      gridValues f n a b = gridValues f m a b := by
    apply Finset.eq_of_subset_of_card_le (grid_nested f a b hm)
    rw [grid_card hf _ hab, grid_card hf _ hab]
    have ht := gridChanges_mono hf hab hn
    have hm' := le_csSup hb (mem_range_self m)
    exact Nat.add_le_add_right (hm'.trans (hN ▸ ht)) 1
  refine ⟨N, fun n hn => Set.Subset.antisymm (grid_subset f n hab) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  choose y hy hu hm using fun k => grid_approx f k hx
  have hpow : Tendsto (fun k : ℕ => (b-a) / 2^k) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht : Tendsto y atTop (𝓝[≥] x) := by
    have hs := hpow.const_add x
    rw [add_zero] at hs
    exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs hy hu, .of_forall hy⟩
  apply (gridValues f n a b).finite_toSet.isClosed.mem_of_tendsto ((hc x).tendsto.comp ht)
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [he hn hk]
  exact hm k

end
end StationaryHorizon
