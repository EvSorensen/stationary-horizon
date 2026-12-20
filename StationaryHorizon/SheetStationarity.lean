module

public import StationaryHorizon.FiniteLimit
public import StationaryHorizon.SheetLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.DL

namespace StationaryHorizon.SheetApproximation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → C(ℝ × ℝ, ℝ)} {S : ℕ → Ω → C(ℝ × ℝ, ℝ)}
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}
    (h : SheetApproximation P L S W s)
    {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]
include h

set_option maxHeartbeats 700000 in
/-- Joint invariance of the sheet evolution on every finite collection
of directions and spatial increments. The directions may repeat. -/
theorem stationary_increments (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    {ι : Type*} [Fintype ι] (i : ι → Fin n) (x y : ι → ℝ) :
    IdentDistrib (fun w : Ω × (Fin n → PinnedPath) => fun j =>
      sheetHeight (L w.1) (w.2 (i j)) (y j) - sheetHeight (L w.1) (w.2 (i j)) (x j))
      (fun w => fun j => w.2 (i j) (y j) - w.2 (i j) (x j))
      (P.prod (profileLaw ν)) (P.prod (profileLaw ν)) := by
  let H (t : ι → ℝ) (k : ℕ) (w : Ω × (Fin n → PinnedPath)) (j : ι) :=
    scaledHeight (s k) (drivers (W k w.1)) (w.2 (i j)) k (t j)
  let U (t : ι → ℝ) (w : Ω × (Fin n → PinnedPath)) (j : ι) :=
    sheetHeight (L w.1) (w.2 (i j)) (t j)
  have ht (t : ι → ℝ) : TendstoInMeasure (P.prod (profileLaw ν)) (H t) atTop (U t) :=
    finite_convergence fun j => (h.height_limit ha hν (i j) (t j)).2
  refine difference_law_limit (ht y) (ht x) ?_
  filter_upwards [h.scale.eventually (eventually_gt_atTop 0), eventual_drifts a h.scale]
    with k hs hd
  obtain ⟨V, hV, he⟩ := environment_stationary hs ha hd hν (h.rows_measurable k)
    (h.brownian k) (h.independent k)
  have hp : HasLaw Prod.snd (profileLaw ν) (P.prod (profileLaw ν)) :=
    measurePreserving_snd.hasLaw
  have hm (j : ι) (t : ℝ) : Measurable (fun p : Fin n → PinnedPath => p (i j) t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_subtype_coe.comp (measurable_pi_apply _))
  have hl := (hV.identDistrib hp).comp (Measurable.of_eval fun j =>
    (hm j (y j)).sub (hm j (x j)))
  refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm.trans hl
  filter_upwards [he] with w hw
  funext j
  change V w (i j) (y j) - V w (i j) (x j) = H y k w j - H x k w j
  rw [(hw _).2, (hw _).2, sub_sub_sub_cancel_right]

end StationaryHorizon.SheetApproximation
