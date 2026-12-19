import StationaryHorizon.EqualPrefixes
import StationaryHorizon.FirstIntersection

open Set Filter

namespace StationaryHorizon

def CoalesceAt (f k : ℝ → ℝ) (s t : ℝ) : Prop :=
  IsLeast {u | s ≤ u ∧ f u = k u} t ∧ EqOn f k (Ici t)

variable {g : LandscapeField} {d e x y s t : ℝ} {σ τ : BusemannSide} {f k : ℝ → ℝ}

theorem OrderedEvent.coalesce_at (h : OrderedEvent g)
    (hf : CalibratedRay g d σ (x,s) f) (hk : CalibratedRay g d σ (y,s) k)
    (hxy : x < y) (hst : s < t)
    (hl : IsLeast {u | s ≤ u ∧ f u = k u} t) : CoalesceAt f k s t := by
  refine ⟨hl,?_⟩
  intro u hu
  rcases (show t ≤ u from hu).eq_or_lt with rfl|hu
  · exact hl.1.2
  exact (h.meeting hf hk hxy hst).2 hl.1.2 u hu

private theorem prefix_least {f' k' : ℝ → ℝ}
    (hl : IsLeast {u | s ≤ u ∧ f u = k u} t)
    (hf : EqOn f' f (Icc s t)) (hk : EqOn k' k (Icc s t)) :
    IsLeast {u | s ≤ u ∧ f' u = k' u} t := by
  have ht : t ∈ Icc s t := ⟨hl.1.1,le_rfl⟩
  refine ⟨⟨hl.1.1,(hf ht).trans (hl.1.2.trans (hk ht).symm)⟩,?_⟩
  rintro u ⟨hu,he⟩
  rcases le_total t u with h|h
  · exact h
  have hv : u ∈ Icc s t := ⟨hu,h⟩
  exact hl.2 (show u ∈ {u | s ≤ u ∧ f u = k u} from
    ⟨hu,(hf hv).symm.trans (he.trans (hk hv))⟩)

/-- Lemma 7.6. The faster path starting on the left must overtake the
slower one starting on the right. Up to their first meeting, both
same-direction pairs agree with these two paths. -/
theorem OrderedEvent.shared_coalescence (h : OrderedEvent g)
    (hxy : x < y) (hde : d < e)
    (hw : busemann (landscapeValue g) d σ (y,s) (x,s) =
      busemann (landscapeValue g) e τ (y,s) (x,s)) :
    ∃ t > s, CoalesceAt (signedRay g d σ .right (x,s)) (signedRay g d σ .left (y,s)) s t ∧
      CoalesceAt (signedRay g e τ .right (x,s)) (signedRay g e τ .left (y,s)) s t ∧
      signedRay g d σ .right (x,s) t = signedRay g e τ .right (x,s) t := by
  have he := h.signed_calibrated e τ .right (x,s)
  have hd := h.signed_calibrated d σ .left (y,s)
  obtain ⟨t,ht,hl⟩ := (he.directed h.toRayEvent).first_crossing (hd.directed h.toRayEvent) hxy hde
  obtain ⟨hf,hk⟩ := h.equal_prefixes (.inl hde) ht hw (le_of_eq hl.1.2)
  exact ⟨t,ht,h.coalesce_at (h.signed_calibrated d σ .right (x,s)) hd hxy ht
    (prefix_least hl hf (fun _ _ => rfl)),
    h.coalesce_at he (h.signed_calibrated e τ .left (y,s)) hxy ht
      (prefix_least hl (fun _ _ => rfl) hk.symm),hf (right_mem_Icc.mpr ht.le)⟩

end StationaryHorizon
