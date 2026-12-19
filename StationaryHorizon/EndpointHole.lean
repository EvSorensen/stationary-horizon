import StationaryHorizon.RoughEvent

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {a b s t : ℝ}

theorem BusemannEvent.score_continuous (h : BusemannEvent g)
    {p : SpaceTimePoint} (hp : p.2 < t) (d : ℝ) (σ : BusemannSide) :
    Continuous (rayScore g p t d σ) := by
  have hl : Continuous (fun z => landscapeValue g p.1 p.2 z t) :=
    (landscape_slice_continuous g p.2).comp_continuous
      (show Continuous (fun z : ℝ => ((t,z),p.1)) by fun_prop) (fun _ => hp)
  apply hl.add
  simpa only [Function.comp_def] using (h.continuous d σ).comp
    (show Continuous (fun z : ℝ => ((z,t),(0,t))) by fun_prop)

/-- A strict rise at one start excludes a whole interval of endpoints
for every start to its right by the quadrangle inequality. Starts on
its left have already been excluded by the initial choice of the start. -/
theorem RoughEvent.endpoint_hole (h : RoughEvent g) (r u : ℚ) (hru : r < u)
    (d : ℝ) (σ S : BusemannSide) (hab : a < b) :
    ∃ c e : ℝ, a < c ∧ c < e ∧ e < b ∧
      ∀ x : ℝ, signedRay g d σ S (x,r) u ∉ Ioo c e := by
  have hr : (r:ℝ) < u := by exact_mod_cast hru
  obtain ⟨v,hv⟩ := ((h.start_escape d σ S hr).2.eventually (eventually_lt_atBot a)).exists
  obtain ⟨w,hw⟩ := exists_rat_lt v
  obtain ⟨y,hy,z,hz,hyz,he⟩ := h.score_rise w r u hru d σ hab
  let F := rayScore g (w,r) u d σ
  have hc : Continuous F := h.score_continuous (p := (w,r)) hr d σ
  have hn : {k | F k < F z} ∈ 𝓝 y := hc.continuousAt.eventually (gt_mem_nhds he)
  obtain ⟨l,m,⟨hl,hm⟩,hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨c,hc',hcy⟩ := exists_between (max_lt hy.1 hl)
  obtain ⟨e,hye,he'⟩ := exists_between (lt_min hyz hm)
  obtain ⟨hac,hlc⟩ := max_lt_iff.mp hc'
  obtain ⟨hez,hem⟩ := lt_min_iff.mp he'
  refine ⟨c,e,hac,hcy.trans hye,hez.trans hz.2,?_⟩
  intro x hx
  let k := signedRay g d σ S (x,r) u
  rcases le_total x w with h₁|h₁
  · have h₂ : k < a := (h.start_order d σ S hr (h₁.trans hw.le)).trans_lt hv
    exact (h₂.trans hac).not_ge hx.1.le
  have h₁' : F k < F z := hk ⟨hlc.trans hx.1,hx.2.trans hem⟩
  have h₂ := h.regular.ordered r u hr w x k z h₁ (hx.2.trans hez).le
  have h₃ : rayScore g (x,r) u d σ z ≤ rayScore g (x,r) u d σ k :=
    (h.extreme d σ S (p := (x,r)) hr).1 z
  dsimp only [F,rayScore] at h₁' h₃
  linarith only [h₁',h₂,h₃]

end StationaryHorizon
