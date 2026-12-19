import StationaryHorizon.WindowComparison
import StationaryHorizon.ComparisonProbability
import StationaryHorizon.SheetDirection

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

theorem evolve_sheet {L : ℝ → ℝ → ℝ → ℝ → ℝ} {T : C(ℝ × ℝ, ℝ)}
    {s t : ℝ} (he : ∀ z x, L z s x t = T (z,x)) {p : PinnedPath}
    (hm : HasSheetMax T p) (x : ℝ) :
    evolve L (extendedPath p) s t x = sheetHeight T p x := by
  obtain ⟨z,hz⟩ := hm x
  rw [sheetHeight_eq hz]
  unfold evolve kpzValue
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨(z,p z),show ((p z : ℝ) : EReal) ≤ extendedPath p z from le_rfl,
      by simp only [kpzScore,he]⟩
  · rintro _ ⟨⟨v,w⟩,hw,rfl⟩
    have hw' : w ≤ p v := EReal.coe_le_coe_iff.mp hw
    simp only [kpzScore,he]
    exact (add_le_add_left hw' _).trans (hz v)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {L : Ω → ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {d : Fin k → ℝ} {F : Ω → Fin k → ℝ → EReal} {a : ℝ}

def horizonFlow (L : Ω → ℝ → ℝ → ℝ → ℝ → ℝ) (G : Ω → ℝ → PinnedPath)
    (ω : Ω) (t u : ℝ) := evolve (L ω) (extendedPath (G ω u)) 0 t

def Trapped (L : Ω → ℝ → ℝ → ℝ → ℝ → ℝ) (G : Ω → ℝ → PinnedPath)
    (F : Ω → Fin k → ℝ → EReal) (d : Fin k → ℝ) (a n t : ℝ) : Set Ω :=
  {ω | ∀ i, let lo := horizonFlow L G ω t (d i - directionRadius n)
            let hi := horizonFlow L G ω t (d i + directionRadius n)
            BetweenIncrements a lo (evolve (L ω) (F ω i) 0 t) hi ∧
            BetweenIncrements a lo (horizonFlow L G ω t (d i)) hi}

theorem HorizonLaws.eventual_trapping (h : HorizonLaws P G)
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (hl : ∀ᵐ ω ∂P, SliceContinuous (L ω) 0 ∧ Quadrangle (L ω) ∧
      ∃ C, GlobalParabolicBound (L ω) C)
    (hf : ∀ᵐ ω ∂P, ∀ i, IsUC (F ω i) ∧ PrescribedDrift (F ω i) (d i))
    (ha : 0 < a) (n : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ t in atTop, ω ∈ Trapped L G F d a n t := by
  have hg (f : Fin k → ℝ) := ae_all_iff.mpr (fun i => h.comparison_profile hd (f i))
  filter_upwards [hl,hf,hg d,hg (fun i => d i - directionRadius n),
    hg (fun i => d i + directionRadius n)] with ω hw hF hG h₁ h₂
  obtain ⟨hc,hq,C,hC⟩ := hw
  simp only [Trapped,mem_ofPred_eq]
  apply eventually_all.mpr
  intro i
  have aux (f : ℝ → EReal) (hu : IsUC f) (hb : Basin f (d i)) :
      ∀ᶠ t in atTop, BetweenIncrements a (horizonFlow L G ω t (d i - directionRadius n))
        (evolve (L ω) f 0 t) (horizonFlow L G ω t (d i + directionRadius n)) := by
    filter_upwards [hC.eventual_order hc hq (h₁ i).1 hu ha (h₁ i).2 hb
        (sub_lt_self _ (directionRadius_pos n)),
      hC.eventual_order hc hq hu (h₂ i).1 ha hb (h₂ i).2
        (lt_add_of_pos_right _ (directionRadius_pos n))] with t hlo hhi
    exact fun x hx y hy hxy => ⟨hlo x hx y hy hxy,hhi x hx y hy hxy⟩
  exact (aux _ (hF i).1 (hF i).2.basin).and (aux _ (hG i).1 (hG i).2)

/-- Local equality in Theorem 2.1 given invariance and the landscape bounds.
There is no independence assumption on the tuple of initial profiles. -/
theorem HorizonLaws.attractiveness (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (hl : ∀ᵐ ω ∂P, SliceContinuous (L ω) 0 ∧ Quadrangle (L ω) ∧
      ∃ C, GlobalParabolicBound (L ω) C)
    (hs : ∀ t : ℝ, 0 < t → ∃ Y : Ω → CadlagPath C(ℝ, ℝ),
      IdentDistrib Y (fun ω => ⟨fun u => (G ω u).val, hd ω⟩) P P ∧
      ∀ᵐ ω ∂P, ∀ u x, (Y ω).val u x =
        horizonFlow L G ω t u x - horizonFlow L G ω t u 0)
    (hf : ∀ᵐ ω ∂P, ∀ i, IsUC (F ω i) ∧ PrescribedDrift (F ω i) (d i))
    (ha : 0 < a) :
    Tendsto (fun t => P {ω | ∀ i, ∀ x ∈ Icc (-a) a,
      evolve (L ω) (F ω i) 0 t x - evolve (L ω) (F ω i) 0 t 0 =
        horizonFlow L G ω t (d i) x - horizonFlow L G ω t (d i) 0}) atTop (𝓝 1) := by
  classical
  let X := fun ω => (⟨fun u => (G ω u).val,hd ω⟩ : CadlagPath C(ℝ, ℝ))
  let Y := fun t => if ht : 0 < t then (hs t ht).choose else X
  have hy : ∀ᶠ t in atTop, IdentDistrib (Y t) X P P := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show Y t = (hs t ht).choose from dite_eq_left ht]
    exact (hs t ht).choose_spec.1
  refine stationary_comparison hy (measurableSet_sameEndpoints d a)
    (h.eventual_endpoints hm hd d ha) (h.eventual_trapping hd hl hf ha) ?_
  intro n
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show Y t = (hs t ht).choose from dite_eq_left ht]
  filter_upwards [(hs t ht).choose_spec.2] with ω he hw hu i x hx
  have eq := hu i
  simp only [he] at eq
  have h₁ := (hw i).1
  have h₂ := (hw i).2
  exact (h₁.centered ha (by linarith only [eq]) hx).trans
    (h₂.centered ha (by linarith only [eq]) hx).symm

end
end StationaryHorizon
