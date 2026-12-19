import StationaryHorizon.SignedGeodesics

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {x y s d e : ℝ} {f k : ℝ → ℝ}

/-- Two continuous paths that meet have a first intersection on their
common closed time interval. -/
theorem first_intersection (hf : ContinuousOn f (Ici s)) (hk : ContinuousOn k (Ici s))
    (he : ∃ t ≥ s, f t = k t) : ∃ t, IsLeast {u | s ≤ u ∧ f u = k u} t := by
  obtain ⟨T,hT,hv⟩ := he
  have hc (w : ℝ → ℝ) (hw : ContinuousOn w (Ici s)) :
      Continuous (fun u => w (max s u)) :=
    hw.comp_continuous (by fun_prop) (fun u => le_max_left s u)
  let A := Icc s T ∩ {u | f (max s u) = k (max s u)}
  have ha : IsCompact A := isCompact_Icc.inter_right (isClosed_eq (hc f hf) (hc k hk))
  have ht : T ∈ A := ⟨⟨hT,le_rfl⟩,by simpa [max_eq_right hT] using hv⟩
  obtain ⟨t,⟨⟨hs,ht'⟩,he'⟩,hl⟩ := ha.exists_isLeast ⟨T,ht⟩
  refine ⟨t,⟨hs,?_⟩,?_⟩
  · change f (max s t) = k (max s t) at he'
    rwa [max_eq_right hs] at he'
  · rintro u ⟨hu,huk⟩
    rcases le_total u T with h|h
    · apply hl
      exact ⟨⟨hu,h⟩,by simpa [max_eq_right hu] using huk⟩
    exact ht'.trans h

theorem DirectedRay.first_crossing (hf : DirectedRay g (x,s) e f)
    (hk : DirectedRay g (y,s) d k) (hxy : x < y) (hde : d < e) :
    ∃ t > s, IsLeast {u | s ≤ u ∧ f u = k u} t := by
  have h₁ : f s = x := hf.1.1
  have h₂ : k s = y := hk.1.1
  have hs : f s < k s := by rwa [h₁,h₂]
  obtain ⟨T,hT,hp,hv⟩ := ((eventually_gt_atTop s).and ((eventually_gt_atTop (0:ℝ)).and
    (hk.2.eventually_lt hf.2 hde))).exists
  have ht : k T < f T := (div_lt_div_iff_of_pos_right hp).mp hv
  have hc : ContinuousOn (f-k) (Icc s T) :=
    (hf.1.2.1.sub hk.1.2.1).mono Icc_subset_Ici_self
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hT.le hc
    (show 0 ∈ Icc ((f-k) s) ((f-k) T) from
      ⟨(sub_neg.mpr hs).le,(sub_pos.mpr ht).le⟩)
  obtain ⟨t,hm⟩ := first_intersection (s := s) hf.1.2.1 hk.1.2.1 ⟨u,hu.1,sub_eq_zero.mp he⟩
  refine ⟨t,hm.1.1.lt_of_ne ?_,hm⟩
  rintro rfl
  exact hs.ne hm.1.2

end StationaryHorizon
