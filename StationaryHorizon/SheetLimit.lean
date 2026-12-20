module

public import StationaryHorizon.Window
public import StationaryHorizon.SheetApproximation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.DL Set
open scoped Topology ENNReal

namespace StationaryHorizon

/-- The variational evolution for a single time slice, before recentering. -/
noncomputable def sheetHeight (L : C(ℝ × ℝ, ℝ)) (p : PinnedPath) (x : ℝ) : ℝ :=
  sSup (range fun z => p z + L (z,x))

namespace SheetApproximation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → C(ℝ × ℝ, ℝ)} {S : ℕ → Ω → C(ℝ × ℝ, ℝ)}
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}
    (h : SheetApproximation P L S W s)
    {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]
include h

set_option maxHeartbeats 850000 in
theorem height_limit (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (i : Fin n) (x : ℝ) :
    (∀ᵐ w ∂P.prod (profileLaw ν), ∃ z : ℝ, ∀ y : ℝ,
      w.2 i y + L w.1 (y,x) ≤ w.2 i z + L w.1 (z,x)) ∧
    TendstoInMeasure (P.prod (profileLaw ν)) (fun k w =>
      scaledHeight (s k) (drivers (W k w.1)) (w.2 i) k x)
      atTop (fun w => sheetHeight (L w.1) (w.2 i) x) := by
  let F (w : Ω × (Fin n → PinnedPath)) (z : ℝ) := w.2 i z + L w.1 (z,x)
  refine variational_limit (F := F) (fun w =>
    (w.2 i).val.continuous.add ((L w.1).continuous.comp
      (continuous_id.prodMk continuous_const))) ?_
  intro ε hε
  have hp := ENNReal.half_pos hε.ne'
  filter_upwards [h.exit_tight ha hν i x hp] with m hm
  intro r δ hδ
  let R : ℝ := m + (r : ℝ)
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ {x}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_singleton)
  have hf : MeasurePreserving Prod.fst (P.prod (profileLaw ν)) P := measurePreserving_fst
  have ht := tendstoInMeasure_iff_dist.mp
    (convergence_pullback hf (coupled_sheet_convergence h.error K)) δ hδ
  filter_upwards [hm, ht.eventually (gt_mem_nhds hp), eventual_guard h.scale R x,
    h.scale.eventually (eventually_gt_atTop 0), eventual_drifts a h.scale] with k he hc hg hs hd
  obtain ⟨_, _, hu⟩ := environment_stationary hs ha hd hν (h.rows_measurable k)
    (h.brownian k) (h.independent k)
  refine lt_of_le_of_lt (measure_mono_ae ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add he hc).trans_eq (ENNReal.add_halves ε)))
  filter_upwards [hu, hf.quasiMeasurePreserving.ae (drivers_slopes (h.brownian k)),
    hf.quasiMeasurePreserving.ae (h.passage_formula k)] with w hw hb hform
  let z := scaledExit (s k) (drivers (W k w.1)) (w.2 i) k x
  intro hbad
  by_cases hz : (m : ℝ) < |z|
  · exact Or.inl hz
  right
  change δ ≤ dist ((S k w.1).restrict K) ((L w.1).restrict K)
  by_contra! herr
  have hnear (y : ℝ) (hy : |y| ≤ R) :
      start (s k) y ≤ endpoint (s k) x ∧
      |scaledPassage (s k) (drivers (W k w.1)) k y x - L w.1 (y,x)| < δ := by
    have hxy : start (s k) y ≤ endpoint (s k) x :=
      le_trans (mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (by positivity : 0 ≤ 2/(s k)^2)) hg
    have hpt : dist (S k w.1 (y,x)) (L w.1 (y,x)) < δ :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
        (f := (S k w.1).restrict K) (g := (L w.1).restrict K)
        ⟨(y,x), abs_le.mp hy, rfl⟩) herr
    rw [Real.dist_eq, hform _ _ hxy] at hpt
    exact ⟨hxy, hpt⟩
  obtain ⟨_, hval, hmax⟩ := scaled_variational hs hb (hw i).1 (hd i) k x
  apply hbad
  constructor
  · intro y hy
    obtain ⟨hxy, hclose⟩ := hnear y hy
    unfold F
    linarith only [hmax y hxy, (abs_lt.mp hclose).1]
  · refine ⟨z, le_of_not_gt hz, ?_⟩
    have hzR : |z| ≤ R := (le_of_not_gt hz).trans (le_add_of_nonneg_right (by positivity))
    rw [hval]
    unfold F
    dsimp only [z] at *
    linarith only [(abs_lt.mp (hnear _ hzR).2).2]

end SheetApproximation
end StationaryHorizon
