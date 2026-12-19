import StationaryHorizon.ExitSpeed
import Mathlib.Topology.Order.Compact

open Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- The finite hypograph retains all information about an initial
condition in UC and requires no arithmetic at minus infinity. -/
def hypo (f : ℝ → EReal) : Set (ℝ × ℝ) := {p | (p.2 : EReal) ≤ f p.1}

def kpzScore (K : ℝ → ℝ) (p : ℝ × ℝ) := p.2 + K p.1

def kpzValue (f : ℝ → EReal) (K : ℝ → ℝ) := sSup (kpzScore K '' hypo f)

variable {f : ℝ → EReal} {ι : Type*}

theorem IsUC.closed_hypo (hf : IsUC f) : IsClosed (hypo f) :=
  hf.usc.IsClosed_hypograph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

theorem quadratic_radius {c A B r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h : c*r^2 ≤ A + B*r) : r ≤ 1 + (|A|+|B|)/c := by
  by_cases hs : r ≤ 1
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : 1 < r := lt_of_not_ge hs
  have h₂ : c*r*r ≤ (|A|+|B|)*r := by
    linarith only [h,le_abs_self A,mul_le_mul_of_nonneg_left h₁.le (abs_nonneg A),
      mul_le_mul_of_nonneg_right (le_abs_self B) hr]
  have h₃ := le_of_mul_le_mul_right h₂ (zero_lt_one.trans h₁)
  exact ((le_div_iff₀ hc).mpr (by rwa [mul_comm])).trans (le_add_of_nonneg_left zero_le_one)

/-- A common compact part of the hypograph contains all competitors
above a fixed score, uniformly for a family of confining kernels. -/
theorem IsUC.compact_cut (hf : IsUC f) {K : ι → ℝ → ℝ} {A B c : ℝ}
    (hb : 0 ≤ B) (hc : 0 < c) (hu : ∀ i x, K i x ≤ A+B*|x|-c*x^2) (m : ℝ) :
    ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ hypo f ∧
      ∀ i p, p ∈ hypo f → m ≤ kpzScore (K i) p → p ∈ Q := by
  obtain ⟨a,b,_,hpos,ha⟩ := hf.upper
  let R := 1 + (|a+A-m|+|b+B|)/c
  let D := Icc (-R) R ×ˢ Icc (m-(A+B*R)) (a+b*R)
  have hd : IsCompact D := isCompact_Icc.prod isCompact_Icc
  refine ⟨D ∩ hypo f,hd.inter_right hf.closed_hypo,inter_subset_right,fun i p hp hm => ?_⟩
  have hz : p.2 ≤ a + b*|p.1| := EReal.coe_le_coe_iff.mp (le_trans hp (ha p.1))
  have hx := hu i p.1
  unfold kpzScore at hm
  have hr : |p.1| ≤ R := by
    apply quadratic_radius (A := a+A-m) (B := b+B) hc (abs_nonneg _)
    rw [sq_abs]
    linarith
  exact ⟨⟨abs_le.mp hr,by
    constructor
    · linarith only [hm,hx,mul_le_mul_of_nonneg_left hr hb,
        mul_nonneg hc.le (sq_nonneg p.1)]
    · exact hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hpos.le))⟩,hp⟩

theorem IsUC.max_is_exit (hf : IsUC f) {K : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ hypo f) (hm : IsMaxOn (kpzScore K) (hypo f) p) :
    IsExitPoint f K p.1 := by
  have hn : f p.1 ≠ ⊥ := ((EReal.bot_lt_coe p.2).trans_le hp).ne'
  obtain ⟨a,b,_,_,h⟩ := hf.upper
  have ht := ((h p.1).trans_lt (EReal.coe_lt_top _)).ne
  have he := EReal.coe_toReal ht hn
  have hle : (f p.1).toReal + K p.1 ≤ p.2 + K p.1 := hm
    (show (p.1,(f p.1).toReal) ∈ hypo f from he.le)
  refine ⟨p.2,le_antisymm ?_ hp,fun u v hv => hm (show (u,v) ∈ hypo f from hv)⟩
  exact he.ge.trans (EReal.coe_le_coe_iff.mpr (by linarith))

theorem IsUC.compact_max (hf : IsUC f) {K : ι → ℝ → ℝ} {A B c m : ℝ}
    (hb : 0 ≤ B) (hc : 0 < c) (hu : ∀ i x, K i x ≤ A+B*|x|-c*x^2)
    (hK : ∀ i, Continuous (K i))
    (hl : ∀ i, ∃ p ∈ hypo f, m ≤ kpzScore (K i) p) :
    ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ ∀ i,
      kpzValue f (K i) = sSup (kpzScore (K i) '' Q) ∧
      ∃ p ∈ Q, p ∈ hypo f ∧ IsMaxOn (kpzScore (K i)) (hypo f) p ∧
        kpzValue f (K i) = kpzScore (K i) p ∧ IsExitPoint f (K i) p.1 := by
  obtain ⟨Q,hq,hs,hcut⟩ := hf.compact_cut hb hc hu m
  refine ⟨Q,hq,fun i => ?_⟩
  obtain ⟨p,hp,hm⟩ := hl i
  have hpq := hcut i p hp hm
  have hcont : Continuous (kpzScore (K i)) :=
    continuous_snd.add ((hK i).comp continuous_fst)
  obtain ⟨q,hqq,hmax⟩ := hq.exists_isMaxOn ⟨p,hpq⟩ hcont.continuousOn
  have hmax' : IsMaxOn (kpzScore (K i)) (hypo f) q := by
    intro z hz
    rcases le_total m (kpzScore (K i) z) with h|h
    · exact hmax (hcut i z hz h)
    · exact h.trans (hm.trans (hmax hpq))
  have he : kpzValue f (K i) = kpzScore (K i) q := by
    apply IsGreatest.csSup_eq
    exact ⟨mem_image_of_mem _ (hs hqq),forall_mem_image.mpr fun _ h => hmax' h⟩
  refine ⟨he.trans (IsGreatest.csSup_eq ?_).symm,q,hqq,hs hqq,hmax',he,
    hf.max_is_exit (hs hqq) hmax'⟩
  exact ⟨mem_image_of_mem _ hqq,forall_mem_image.mpr fun _ h => hmax h⟩

end
end StationaryHorizon
