import StationaryHorizon.ExcursionWitness
import StationaryHorizon.SpatialCoupling

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {F G : ℕ → PassageField} {g h : LandscapeField} {c : ℝ}

/-- At each fixed pair in the window, disagreement at a sufficiently
large scale must be witnessed by a detour in one of the two fields. -/
def ExcursionComparison (F G : ℕ → PassageField) (c : ℝ) : Prop :=
  ∀ x s y t : ℝ, |x-c| ≤ 1/4 → |y-c| ≤ 1/4 → 0 ≤ s → s < t →
    ∀ᶠ n in atTop, F n x s y t ≠ G n x s y t →
      ExcursionWitness (F n) c x s y t ∨ ExcursionWitness (G n) c x s y t

theorem ExcursionComparison.agreement (hc : ExcursionComparison F G c)
    (hf : RectangleConvergence F (landscapeValue g))
    (hg : RectangleConvergence G (landscapeValue h))
    (hr : RegularLandscape g) (hr' : RegularLandscape h) :
    ∃ ε : ℝ, 0 < ε ∧ WindowAgreement g h c ε := by
  obtain ⟨_,h₁⟩ := hr.bound
  obtain ⟨_,h₂⟩ := hr'.bound
  obtain ⟨ε,he,hb⟩ := h₁.window_barrier c
  obtain ⟨δ,hd,hb'⟩ := h₂.window_barrier c
  refine ⟨_,lt_min he hd,?_⟩
  intro x s y t hx hy hs ht hT
  obtain ⟨hu,hv⟩ := le_min_iff.mp hT
  by_contra hn
  have hpos := dist_pos.mpr hn
  let η := dist (landscapeValue g x s y t) (landscapeValue h x s y t)/3
  have hη : 0 < η := div_pos hpos (by norm_num)
  obtain ⟨n,hw,hF,hG,h₃,h₄⟩ := ((hc x s y t hx hy hs ht).and
    ((hb.eventually_no_excursion hf hx hy hs ht hu).and
    ((hb'.eventually_no_excursion hg hx hy hs ht hv).and
    ((hf.point x y ht hη).and (hg.point x y ht hη))))).exists
  have heq : F n x s y t = G n x s y t :=
    by_contra fun hn => (hw hn).elim hF hG
  rw [heq] at h₃
  unfold η at h₃ h₄
  rw [Real.dist_eq] at h₃ h₄ hpos
  have hh := abs_sub_le (landscapeValue g x s y t) (G n x s y t) (landscapeValue h x s y t)
  rw [abs_sub_comm (landscapeValue g x s y t) (G n x s y t)] at hh
  linarith only [hh,h₃,h₄,hpos]

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ProbabilityMeasure LandscapeField} {k : ℕ}

/-- Reduction of B.3 to simultaneous approximation of finitely many
fields and the pathwise excursion comparison. -/
theorem spatial_coupling_of_approximation (hp : IsDirectedLandscapeLaw P)
    {L : Ω → LandscapeField} {W : Fin k → Ω → LandscapeField}
    (hl : MeasurePreserving L Q P.toMeasure)
    (hw : ∀ i, MeasurePreserving (W i) Q P.toMeasure) (hi : iIndepFun W Q)
    (ha : ∀ᵐ ω ∂Q, ∀ i : Fin k, ∃ F G : ℕ → PassageField,
      RectangleConvergence F (landscapeValue (L ω)) ∧
      RectangleConvergence G (landscapeValue (W i ω)) ∧ ExcursionComparison F G (i.val+1)) :
    SpatialCoupling P Q L W := by
  refine ⟨hl,hw,hi,?_⟩
  filter_upwards [ha,hl.quasiMeasurePreserving.ae (landscape_regular hp),
    ae_all_iff.mpr (fun i => (hw i).quasiMeasurePreserving.ae (landscape_regular hp))]
    with ω hω hr hr'
  have he (i : Fin k) : ∃ ε : ℝ, 0 < ε ∧ WindowAgreement (L ω) (W i ω) (i.val+1) ε := by
    obtain ⟨F,G,hF,hG,hc⟩ := hω i
    exact hc.agreement hF hG hr (hr' i)
  choose ε hpos heq using he
  have ht : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a ≤ ε i :=
    eventually_all.mpr fun i => (ge_mem_nhds (hpos i) : ∀ᶠ a in 𝓝 (0:ℝ), a ≤ ε i).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a,h₁,h₂⟩ := (ht.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)).exists
  exact ⟨a,h₂,fun i x s y t hx hy hs ht hu => heq i x s y t hx hy hs ht (hu.trans (h₁ i))⟩

end
end StationaryHorizon
