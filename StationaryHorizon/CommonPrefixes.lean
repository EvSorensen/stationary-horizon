import StationaryHorizon.SignEquivalence

open Set

namespace StationaryHorizon

def CommonPrefixes (g : LandscapeField) (x y s d e : ℝ) :=
  ∃ t > s, ∃ f k : ℝ → ℝ, GeodesicOn g f (Icc s t) ∧ GeodesicOn g k (Icc s t) ∧
    f s = x ∧ k s = y ∧ f t = k t ∧ (∀ u ∈ Ico s t, f u < k u) ∧
    ∀ r : ℝ, ∀ σ : BusemannSide,
      (r = d ∧ σ = .right) ∨ (d < r ∧ r < e) ∨ (r = e ∧ σ = .left) →
        EqOn f (signedRay g r σ .right (x,s)) (Icc s t) ∧
        EqOn k (signedRay g r σ .left (y,s)) (Icc s t)

variable {g : LandscapeField} {x y d e s : ℝ}

private theorem squeeze_prefix (h : BusemannEvent g) (x : ℝ) (S : BusemannSide)
    {t r : ℝ} {σ : BusemannSide}
    (he : EqOn (signedRay g d .right S (x,s)) (signedRay g e .left S (x,s)) (Icc s t))
    (hr : (r = d ∧ σ = .right) ∨ (d < r ∧ r < e) ∨ (r = e ∧ σ = .left)) :
    EqOn (signedRay g d .right S (x,s)) (signedRay g r σ S (x,s)) (Icc s t) := by
  rcases hr with ⟨rfl,rfl⟩|⟨hd,hr⟩|⟨rfl,rfl⟩
  · intro _ _; rfl
  · intro u hu
    rcases hu.1.eq_or_lt with rfl|hs
    · simp [signedRay]
    exact le_antisymm (h.ray_order S (p := (x,s)) hs (.inl hd))
      ((h.ray_order S (p := (x,s)) (σ := σ) (τ := .left) hs (.inl hr)).trans_eq (he hu).symm)
  exact he

theorem SharedPoint.common_prefixes (hc : SharedPoint g x y s d .right e .left)
    (h : OrderedEvent g) (hxy : x < y) : CommonPrefixes g x y s d e := by
  obtain ⟨t,ht,h₁,h₂,he⟩ := hc
  have hf := h.signed_calibrated d .right .right (x,s)
  have hk := h.signed_calibrated d .right .left (y,s)
  have he' : signedRay g d .right .left (y,s) t = signedRay g e .left .left (y,s) t :=
    h₁.1.1.2.symm.trans (he.trans h₂.1.1.2)
  refine ⟨t,ht,_,_,(hf.geodesic h.toBusemannEvent).2.mono Icc_subset_Ici_self,
    (hk.geodesic h.toBusemannEvent).2.mono Icc_subset_Ici_self,hf.1,hk.1,h₁.1.1.2,?_,?_⟩
  · intro u hu
    rcases hu.1.eq_or_lt with rfl|hs
    · simpa [signedRay] using hxy
    refine (h.cross_order d .right hxy hs).lt_of_ne ?_
    intro heq
    exact hu.2.not_ge (h₁.1.2 (show u ∈ {v | s ≤ v ∧ signedRay g d .right .right (x,s) v =
      signedRay g d .right .left (y,s) v} from ⟨hu.1,heq⟩))
  · intro r σ hr
    exact ⟨squeeze_prefix h.toBusemannEvent x .right (h.same_prefix (p := (x,s)) ht he) hr,
      squeeze_prefix h.toBusemannEvent y .left (h.same_prefix (p := (y,s)) ht he') hr⟩

theorem OrderedEvent.interval_equivalence (h : OrderedEvent g) (s : ℝ) (hxy : x < y) (hde : d < e) :
    let A := busemann (landscapeValue g) d .right (y,s) (x,s) =
      busemann (landscapeValue g) e .left (y,s) (x,s)
    (A ↔ SharedPoint g x y s d .right e .left) ∧ (A ↔ CommonPrefixes g x y s d e) := by
  intro A
  have he : A ↔ SharedPoint g x y s d .right e .left :=
    ⟨fun ha => h.shared_coalescence hxy hde ha,fun hc => hc.same_increment h.toBusemannEvent⟩
  refine ⟨he,fun ha => (he.mp ha).common_prefixes h hxy,?_⟩
  rintro ⟨t,ht,f,k,_,_,_,_,hk,_,hu⟩
  have hl := (hu d .right (.inl ⟨rfl,rfl⟩)).1 (right_mem_Icc.mpr ht.le)
  have hr := (hu e .left (.inr (.inr ⟨rfl,rfl⟩))).2 (right_mem_Icc.mpr ht.le)
  exact he.mpr (h.outer_meeting hxy (.inl hde) ht (hl.symm.trans (hk.trans hr)))

end StationaryHorizon
