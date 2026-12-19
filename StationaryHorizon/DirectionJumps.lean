import StationaryHorizon.RegularDirections
import StationaryHorizon.SignedSteps

open Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

def directionJumps (g : LandscapeField) (p q : SpaceTimePoint) : Set ℝ :=
  {d | busemann (landscapeValue g) d .left p q ≠ busemann (landscapeValue g) d .right p q}

variable {g : LandscapeField} {x y u v d : ℝ}

/-- The gap between the right and left cocycles on a horizontal line. -/
def directionGap (g : LandscapeField) (t d x : ℝ) :=
  busemann (landscapeValue g) d .right (x,t) (0,t) -
    busemann (landscapeValue g) d .left (x,t) (0,t)

theorem BusemannEvent.gap_mono (h : BusemannEvent g) (t d : ℝ) :
    Monotone (directionGap g t d) := by
  intro x y hxy
  have hc := h.compare (Or.inr (show d = d ∧ BusemannSide.left = .left ∧
    BusemannSide.right = .right from ⟨rfl,rfl,rfl⟩)) hxy t
  unfold directionGap
  linarith only [hc,h.add d .left (y,t) (x,t) (0,t),h.add d .right (y,t) (x,t) (0,t)]

theorem BusemannEvent.jump_iff (h : BusemannEvent g) (x y t : ℝ) :
    d ∈ directionJumps g (y,t) (x,t) ↔ directionGap g t d x ≠ directionGap g t d y := by
  unfold directionGap
  apply not_congr
  constructor <;> intro he <;>
    linarith only [he,h.add d .left (y,t) (x,t) (0,t),h.add d .right (y,t) (x,t) (0,t)]

theorem BusemannEvent.jump_inclusion (h : BusemannEvent g) (t : ℝ)
    (hu : u ≤ x) (hxy : x ≤ y) (hv : y ≤ v) :
    directionJumps g (y,t) (x,t) ⊆ directionJumps g (v,t) (u,t) := by
  intro d hd
  rw [h.jump_iff] at hd ⊢
  have f := h.gap_mono t d
  exact ((f hu).trans_lt ((lt_of_le_of_ne (f hxy) hd).trans_le (f hv))).ne

/-- Theorem 5.5(i). -/
theorem BusemannEvent.jump_mono (h : BusemannEvent g) (t : ℝ) :
    MonotoneOn (fun x => directionJumps g (x,t) (-x,t)) (Ici 0) := by
  intro x hx y _ hxy
  exact h.jump_inclusion t (neg_le_neg hxy) (neg_le_self hx) hxy

/-- Uniformly over a compact family of endpoint pairs, only finitely
many jumps can occur in any compact interval of directions. -/
theorem BusemannEvent.finite_jumps (h : BusemannEvent g)
    {K : Set (SpaceTimePoint × SpaceTimePoint)} (hk : IsCompact K)
    {I : Set ℝ} (hi : IsCompact I) :
    {d ∈ I | ∃ z ∈ K, d ∈ directionJumps g z.1 z.2}.Finite := by
  choose ε he hw using fun d => h.steps.compact_stick d K hk
  let U := fun d => Ioo (d-ε d) (d+ε d)
  have hc : I ⊆ ⋃ d, U d := fun d _ => mem_iUnion.mpr ⟨d,sub_lt_self d (he d),lt_add_of_pos_right d (he d)⟩
  obtain ⟨S,hS⟩ := hi.elim_finite_subcover U (fun _ => isOpen_Ioo) hc
  apply S.finite_toSet.subset
  rintro e ⟨hei,z,hz,hne⟩
  obtain ⟨d,hd,hu⟩ := mem_iUnion₂.mp (hS hei)
  rcases lt_trichotomy e d with hl | rfl | hr
  · have hm : e ∈ BusemannSide.left.interval d (ε d) := ⟨hu.1,hl⟩
    exact False.elim (hne ((hw d .left e hm .left z hz).trans (hw d .left e hm .right z hz).symm))
  · exact hd
  · have hm : e ∈ BusemannSide.right.interval d (ε d) := ⟨hr,hu.2⟩
    exact False.elim (hne ((hw d .right e hm .left z hz).trans (hw d .right e hm .right z hz).symm))

theorem BusemannEvent.exceptional_countable (h : BusemannEvent g) :
    Set.Countable {d | Exceptional (landscapeValue g) d} := by
  let J := fun n : ℕ => {d ∈ Icc (-(n:ℝ)) (n:ℝ) |
    ∃ z ∈ Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) (n:ℝ),
      d ∈ directionJumps g z.1 z.2}
  have hj (n : ℕ) : (J n).Countable :=
    (h.finite_jumps (isCompact_closedBall _ _) isCompact_Icc).countable
  apply (Set.countable_iUnion hj).mono
  rintro d ⟨p,q,hne⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max |d| ‖(p,q)‖)
  obtain ⟨hd,hpq⟩ := max_lt_iff.mp hn
  exact mem_iUnion.mpr ⟨n,abs_le.mp hd.le,(p,q),by simpa [Metric.mem_closedBall] using hpq.le,hne⟩

/-- Theorem 5.5(iv), constancy between jumps even for pairs at
different times. -/
theorem BusemannEvent.constant_off_jumps (h : BusemannEvent g)
    (p q : SpaceTimePoint) {S : Set ℝ} (hs : IsPreconnected S)
    (ha : S ⊆ (directionJumps g p q)ᶜ) {a b : ℝ} (hab : a ∈ S) (hbb : b ∈ S)
    (σ τ : BusemannSide) :
    busemann (landscapeValue g) a σ p q = busemann (landscapeValue g) b τ p q := by
  let F := fun d => busemann (landscapeValue g) d .left p q
  have he (d) (hd : d ∈ S) (r : BusemannSide) :
      busemann (landscapeValue g) d r p q = F d := by
    cases r with
    | left => rfl
    | right => exact (not_not.mp (ha hd)).symm
  rw [he a hab,he b hbb]
  refine hs.induction₂ (fun x y => F x = F y) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hab hbb
  intro d hd
  obtain ⟨ε,hε,hw⟩ := h.steps.compact_stick d {(p,q)} isCompact_singleton
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhds (sub_lt_self d hε) (lt_add_of_pos_right d hε)] with e he'
  rcases lt_trichotomy e d with hlt | rfl | hgt
  · exact (hw .left e ⟨he'.1,hlt⟩ .left (p,q) rfl).symm
  · rfl
  · exact ((hw .right e ⟨hgt,he'.2⟩ .left (p,q) rfl).trans (he d hd .right)).symm

end
end StationaryHorizon
