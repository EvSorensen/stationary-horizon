import StationaryHorizon.Sublinear
import StationaryHorizon.Hypograph

open Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {f : ℝ → EReal}

theorem IsUC.continuous_max (hf : IsUC f) {K : ι → ℝ → ℝ} {A B c : ℝ}
    (hb : 0 ≤ B) (hc : 0 < c) (hu : ∀ i x, K i x ≤ A+B*|x|-c*x^2)
    (hK : Continuous (fun p : ι × ℝ => K p.1 p.2)) :
    Continuous (fun i => kpzValue f (K i)) ∧ ∀ i, ∃ x, IsExitPoint f (K i) x := by
  obtain ⟨x,z,hx⟩ := hf.finite_point
  have hl : Continuous (fun i => z + K i x) :=
    continuous_const.add (hK.comp (continuous_id.prodMk continuous_const))
  obtain ⟨b,hb'⟩ := (isCompact_range hl).bddBelow
  have he (i : ι) : Continuous (K i) := hK.comp (continuous_const.prodMk continuous_id)
  have hm (i : ι) : ∃ p ∈ hypo f, b ≤ kpzScore (K i) p :=
    ⟨(x,z),hx.ge,hb' (mem_range_self i)⟩
  obtain ⟨Q,hq,hs⟩ := hf.compact_max hb hc hu he hm
  have ht : Continuous (fun i => sSup (kpzScore (K i) '' Q)) := by
    apply hq.continuous_sSup (f := fun i p => kpzScore (K i) p)
    exact continuous_snd.snd.add (hK.comp (continuous_fst.prodMk continuous_snd.fst))
  refine ⟨ht.congr (fun i => (hs i).1.symm), fun i => ?_⟩
  obtain ⟨p,_,_,_,_,hp⟩ := (hs i).2
  exact ⟨p.1,hp⟩

theorem value_at_exit {K : ℝ → ℝ} {x : ℝ} (hx : IsExitPoint f K x) :
    ∃ z : ℝ, f x = z ∧ kpzValue f K = z + K x ∧
      ∀ u v : ℝ, (v : EReal) ≤ f u → v + K u ≤ kpzValue f K := by
  obtain ⟨z,hz,hm⟩ := hx
  have he : kpzValue f K = z + K x := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨(x,z),hz.ge,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hm p.1 p.2 hp
  exact ⟨z,hz,he,fun u v hv => (hm u v hv).trans_eq he.symm⟩

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s d D : ℝ}

/-- Joint continuity for strict times with one initial time fixed. -/
def SliceContinuous (L : ℝ → ℝ → ℝ → ℝ → ℝ) (s : ℝ) :=
  ContinuousOn (fun p : (ℝ × ℝ) × ℝ => L p.2 s p.1.2 p.1.1) {p | s < p.1.1}

def evolve (L : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → EReal) (s t y : ℝ) :=
  kpzValue f (fun x => L x s y t)

theorem GlobalParabolicBound.kernel_upper (h : GlobalParabolicBound L C)
    (hd : 0 < d) (hD : 0 < D) (r : ℝ) :
    ∃ A : ℝ, ∀ x y t : ℝ, d ≤ t-s → t-s ≤ D → |y| ≤ r →
      L x s y t ≤ A+1*|x|-(1/(2*D))*x^2 := by
  obtain ⟨A,_,ha⟩ := h.sublinear (s := s) hd hD one_pos
  refine ⟨A+r+r^2/D,fun x y t ht hu hy => ?_⟩
  have hp : (x-y)^2/D ≤ (x-y)^2/(t-s) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hd.trans_le ht) hu
  have hs : 1/(2*D)*x^2 - r^2/D ≤ (x-y)^2/D := by
    have h₂ := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at h₂
    field_simp
    nlinarith only [sq_nonneg (x-2*y),h₂]
  linarith only [hp,hs,hy,(abs_le.mp (ha x y t ht hu)).2]

theorem GlobalParabolicBound.evolve_compact (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hd : 0 < d) (hD : 0 < D)
    (r : ℝ) :
    let Q := Icc (s+d) (s+D) ×ˢ Icc (-r) r
    ContinuousOn (fun p : ℝ × ℝ => evolve L f s p.1 p.2) Q ∧
      ∀ p ∈ Q, ∃ x, IsExitPoint f (fun u => L u s p.2 p.1) x := by
  let Q := Icc (s+d) (s+D) ×ˢ Icc (-r) r
  have hq : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hq
  let K (p : Q) (x : ℝ) := L x s p.val.2 p.val.1
  obtain ⟨A,hA⟩ := h.kernel_upper (s := s) hd hD r
  have hu (p : Q) (x : ℝ) : K p x ≤ A+1*|x|-(1/(2*D))*x^2 :=
    hA _ _ _ (by linarith [p.2.1.1]) (by linarith [p.2.1.2]) (abs_le.mpr p.2.2)
  have hK : Continuous (fun p : Q × ℝ => K p.1 p.2) := by
    apply ContinuousOn.comp_continuous hl
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    intro p
    change s < p.1.val.1
    linarith [p.1.2.1.1]
  have hm := hf.continuous_max zero_le_one (by positivity) hu hK
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hm.1,fun p hp => hm.2 ⟨p,hp⟩⟩

/-- B.8(i) extends to upper semicontinuous initial data. -/
theorem GlobalParabolicBound.evolve_continuous (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) :
    ContinuousOn (fun p : ℝ × ℝ => evolve L f s p.1 p.2) (Ioi s ×ˢ univ) ∧
    ∀ t y : ℝ, s < t → ∃ x, IsExitPoint f (fun u => L u s y t) x := by
  have he (p : ℝ × ℝ) (hp : s < p.1) :
      ContinuousAt (fun q : ℝ × ℝ => evolve L f s q.1 q.2) p ∧
      ∃ x, IsExitPoint f (fun u => L u s p.2 p.1) x := by
    let d := (p.1-s)/2
    let D := p.1-s+1
    let r := |p.2|+1
    have ht := h.evolve_compact hf hl (show 0 < d by unfold d; linarith)
      (show 0 < D by unfold D; linarith) r
    have hq : Icc (s+d) (s+D) ×ˢ Icc (-r) r ∈ 𝓝 p := by
      apply prod_mem_nhds
      · unfold d D
        apply Icc_mem_nhds <;> linarith
      · apply Icc_mem_nhds <;> unfold r <;> linarith [le_abs_self p.2,neg_abs_le p.2]
    exact ⟨ht.1.continuousAt hq, ht.2 p (mem_of_mem_nhds hq)⟩
  exact ⟨fun p hp => (he p hp.1).1.continuousWithinAt, fun t y ht => (he (t,y) ht).2⟩

end
end StationaryHorizon
