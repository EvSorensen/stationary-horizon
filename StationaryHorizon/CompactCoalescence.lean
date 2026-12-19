import StationaryHorizon.SharedCoalescence

open Set Filter

namespace StationaryHorizon

variable {g : LandscapeField} {d s x y : ℝ} {σ : BusemannSide} {p q : SpaceTimePoint}
    {f k : ℝ → ℝ}

theorem OrderedEvent.inner_coalescence (h : OrderedEvent g) (s d : ℝ)
    (σ : BusemannSide) (hxy : x < y) :
    ∃ t > s, CoalesceAt (signedRay g d σ .right (x,s)) (signedRay g d σ .left (y,s)) s t := by
  let z := ((y,s),(x,s))
  obtain ⟨ε,he,hw⟩ := h.steps.compact_stick d {z} isCompact_singleton
  obtain ⟨n,hn⟩ := (σ.eventually_mem d he).exists
  have ha := hw σ (σ.seq d n) hn .right z rfl
  cases σ with
  | left =>
    obtain ⟨t,ht,_,hc,_⟩ := h.shared_coalescence (s := s) (τ := .left) (σ := .right) hxy
      (show (BusemannSide.left.seq d n : ℝ) < d from hn.2) ha
    exact ⟨t,ht,hc⟩
  | right =>
    obtain ⟨t,ht,hc,_⟩ := h.shared_coalescence (s := s) (σ := .right) (τ := .right) hxy
      (show d < (BusemannSide.right.seq d n : ℝ) from hn.1) ha.symm
    exact ⟨t,ht,hc⟩

private theorem between_inner (h : OrderedEvent g) (hf : CalibratedRay g d σ p f)
    (hs : p.2 < s) (hx : x < f s) (hy : f s < y) {t : ℝ} (ht : s < t) :
    signedRay g d σ .right (x,s) t ≤ f t ∧ f t ≤ signedRay g d σ .left (y,s) t := by
  have hf' : CalibratedRay g d σ (f s,s) f := ⟨rfl,fun _ _ hu hv => hf.2 (hs.le.trans hu) hv⟩
  exact ⟨(h.meeting (h.signed_calibrated d σ .right (x,s)) hf' hx ht).1,
    (h.meeting hf' (h.signed_calibrated d σ .left (y,s)) hy ht).1⟩

/-- Theorem 7.1(iii), with a common reference path for the whole compact set. -/
theorem OrderedEvent.compact_coalescence (h : OrderedEvent g) (d : ℝ) (σ : BusemannSide)
    {K : Set SpaceTimePoint} (hk : IsCompact K) :
    ∃ T : ℝ, ∃ F : ℝ → ℝ, ∀ p ∈ K, p.2 < T ∧
      ∀ f, CalibratedRay g d σ p f → EqOn f F (Ici T) := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn (f := fun p => p) continuousOn_id
  let r := |a| + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨M,hM,hm⟩ := h.maxes_bound d σ hr.le
  obtain ⟨T,hT,_,he⟩ := h.inner_coalescence r d σ (show -M-1 < M+1 by linarith)
  refine ⟨T,signedRay g d σ .right (-M-1,r),?_⟩
  intro p hp
  have hp' : ‖p‖ < r := ((ha p hp).trans (le_abs_self a)).trans_lt (lt_add_one _)
  have hb := inBox_iff.mpr hp'.le
  have hs : p.2 < r := by
    have h₂ : |p.2| ≤ ‖p‖ := (inBox_iff.mpr (le_refl ‖p‖)).2
    exact ((le_abs_self _).trans h₂).trans_lt hp'
  refine ⟨hs.trans hT,?_⟩
  intro f hf t ht
  have hz := abs_le.mp (hm p r (f r) hb (abs_of_pos hr).le hs
    ((h.maxes_iff hs).mpr (hf.from_start hs)))
  have hu := between_inner h hf hs ((sub_lt_self _ one_pos).trans_le hz.1)
    (hz.2.trans_lt (lt_add_one _)) (hT.trans_le ht)
  exact le_antisymm (hu.2.trans_eq (he ht).symm) hu.1

theorem OrderedEvent.coalescence (h : OrderedEvent g)
    (hf : CalibratedRay g d σ p f) (hk : CalibratedRay g d σ q k) :
    ∃ T, p.2 < T ∧ q.2 < T ∧ EqOn f k (Ici T) := by
  obtain ⟨T,F,hF⟩ := h.compact_coalescence d σ (K := {p,q}) (isCompact_singleton.insert _)
  obtain ⟨hp,h₁⟩ := hF p (by simp)
  obtain ⟨hq,h₂⟩ := hF q (by simp)
  exact ⟨T,hp,hq,(h₁ f hf).trans (h₂ k hk).symm⟩

end StationaryHorizon
