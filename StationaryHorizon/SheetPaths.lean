module

public import StationaryHorizon.SheetContinuity
public import StationaryHorizon.JointPath
public import StationaryHorizon.SheetStationarity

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

set_option maxHeartbeats 900000 in
/-- On a single full-measure event, each spatial supremum is attained
and the entire vector of recentered paths has the original horizon law. -/
theorem stationary_paths (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hq : ∀ᵐ ω ∂P, ∀ b c x y : ℝ, b ≤ c → x ≤ y →
      L ω (b,y) + L ω (c,x) ≤ L ω (b,x) + L ω (c,y)) :
    ∃ U : Ω × (Fin n → PinnedPath) → Fin n → PinnedPath,
      HasLaw U (profileLaw ν) (P.prod (profileLaw ν)) ∧
      ∀ᵐ w ∂P.prod (profileLaw ν), ∀ (i : Fin n) (x : ℝ),
        (∃ z : ℝ, ∀ y : ℝ, w.2 i y + L w.1 (y,x) ≤ w.2 i z + L w.1 (z,x)) ∧
        U w i x = sheetHeight (L w.1) (w.2 i) x - sheetHeight (L w.1) (w.2 i) 0 := by
  classical
  let H (w : Ω × (Fin n → PinnedPath)) (i : Fin n) := sheetHeight (L w.1) (w.2 i)
  let U (w : Ω × (Fin n → PinnedPath)) (i : Fin n) :=
    if hc : Continuous (H w i) then pinPath ⟨H w i, hc⟩ else w.2 i
  refine ⟨U, ?_⟩
  suffices he : ∀ᵐ w ∂P.prod (profileLaw ν), ∀ (i : Fin n) (x : ℝ),
      (∃ z : ℝ, ∀ y : ℝ, w.2 i y + L w.1 (y,x) ≤ w.2 i z + L w.1 (z,x)) ∧
      U w i x = H w i x - H w i 0 by
    refine ⟨?_, he⟩
    have hl : IdentDistrib U Prod.snd (P.prod (profileLaw ν)) (P.prod (profileLaw ν)) := by
      apply joint_path_law
      intro m i x
      have hd := h.stationary_increments ha hν i (fun _ => 0) x
      refine ((IdentDistrib.of_ae_eq hd.aemeasurable_fst ?_).symm.trans hd).trans
        (IdentDistrib.of_ae_eq hd.aemeasurable_snd ?_)
      · filter_upwards [he] with w hw
        exact funext fun j => (hw (i j) (x j)).2.symm
      · filter_upwards with w
        funext j
        exact sub_eq_self.mpr (w.2 (i j)).2
    exact ⟨hl.aemeasurable_fst, hl.map_eq.trans measurePreserving_snd.map_eq⟩
  have hf : MeasurePreserving Prod.fst (P.prod (profileLaw ν)) P := measurePreserving_fst
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [hf.quasiMeasurePreserving.ae hq,
    ae_all_iff.mpr (fun m : ℕ => (h.height_limit ha hν i (-(m:ℝ))).1),
    ae_all_iff.mpr (fun m : ℕ => (h.height_limit ha hν i (m:ℝ)).1)] with w hw hl hr
  obtain ⟨hc, hm⟩ := sheet_regular hw hl hr
  intro x
  refine ⟨hm x, ?_⟩
  unfold U
  rw [dite_eq_left (show Continuous (H w i) from hc)]
  rfl

end StationaryHorizon.SheetApproximation
