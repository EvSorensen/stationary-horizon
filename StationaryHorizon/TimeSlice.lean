module

public import StationaryHorizon.SheetLaw
public import StationaryHorizon.SheetScaling

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.Queues

namespace StationaryHorizon

noncomputable section

theorem variance_two_law (a : ℝ) : ∃ μ : Measure PinnedPath, IsProbabilityMeasure μ ∧
    is_two_sided_brownian_with_drift Subtype.val μ 2 (2*a) := by
  obtain ⟨ρ, hρ, hb⟩ := KPZHorizon.pinned_brownian_law_exists 0
  have hm := measurable_affinePath 2 1 0 (2*a)
  refine ⟨ρ.map (affinePath 2 1 0 (2*a)),
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    (KPZHorizon.brownian_map_iff ρ _ hm Subtype.val measurable_subtype_coe 2 (2*a)).mpr ?_⟩
  simpa only [Function.comp_def, id_eq, one_pow, one_mul, mul_one, mul_zero, zero_add] using
    (affine_brownian (B := id) (by norm_num : (0:ℝ) < 2) one_pos 0 (2*a) hb)

def rescaleSheet (r c : ℝ) (L : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => c * L (r*p.1, r*p.2), continuous_const.mul (L.continuous.comp
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)))⟩

theorem measurable_rescaleSheet (r c : ℝ) : Measurable (rescaleSheet r c) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    measurable_const.mul (ContinuousMap.measurable_eval (r*p.1, r*p.2))

theorem OrderedSheet.rescale {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {L : C(ℝ × ℝ, ℝ)} (h : OrderedSheet L) : OrderedSheet (rescaleSheet r c L) := by
  intro a b x y hab hxy
  change c * L (r*a,r*y) + c * L (r*b,r*x) ≤ c * L (r*a,r*x) + c * L (r*b,r*y)
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _ _ _
    (mul_le_mul_of_nonneg_left hab hr.le) (mul_le_mul_of_nonneg_left hxy hr.le)) hc.le

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {L : Ω → C(ℝ × ℝ, ℝ)} {S : ℕ → Ω → C(ℝ × ℝ, ℝ)}
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}
    {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]

set_option maxHeartbeats 950000 in
/-- For a duration t, the spatial and height factors are t^(-2/3)
and t^(1/3). Their relation preserves the variance rate. -/
theorem SheetApproximation.stationary_scaled (h : SheetApproximation P L S W s)
    (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hq : ∀ᵐ ω ∂P, OrderedSheet (L ω))
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hscale : c^2*r = 1)
    {X : Ω' → SheetInput n}
    (hX : HasLaw X (((P.map L).map (rescaleSheet r c)).prod (profileLaw ν)) Q) :
    SheetStationary Q X := by
  choose μ hp hb using fun i => variance_two_law (c*a i)
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := hp i
  have ha' : StrictMono (fun i => c*a i) := fun _ _ h => mul_lt_mul_of_pos_left (ha h) hc
  have ha'' : StrictMono (fun i => 2*(c*a i)) := fun _ _ h => mul_lt_mul_of_pos_left (ha' h) two_pos
  have hG : MeasurePreserving (fun p i => affinePath r c 0 0 (p i))
      (profileLaw μ) (profileLaw ν) := by
    refine profile_scaling hr hc 0 0 ha'' hb fun i => ?_
    rw [show c*r*(2*(c*a i))+0 = 2*a i by
      calc
        _ = c^2*r*(2*a i) := by ring
        _ = _ := by rw [hscale, one_mul], hscale, one_mul]
    exact hν i
  have hL : MeasurePreserving L P (P.map L) := ⟨h.measurable, rfl⟩
  have hT : MeasurePreserving (rescaleSheet r c) (P.map L) ((P.map L).map (rescaleSheet r c)) :=
    ⟨measurable_rescaleSheet _ _, rfl⟩
  let Y (w : Ω × (Fin n → PinnedPath)) : SheetInput n :=
    (rescaleSheet r c (L w.1), fun i => affinePath r c 0 0 (w.2 i))
  have hs : SheetStationary (P.prod (profileLaw μ)) (fun w => (L w.1, w.2)) :=
    h.stationary_of_law ha' hb hq (hL.prod (MeasurePreserving.id (profileLaw μ))).hasLaw
  have hy : SheetStationary (P.prod (profileLaw μ)) Y :=
    hs.scale hr hc (.of_forall fun _ _ _ => rfl) (.of_forall fun _ _ => rfl)
  have hf : MeasurePreserving Prod.fst (P.prod (profileLaw μ)) P := measurePreserving_fst
  refine hy.transfer ?_ (((hT.comp hL).prod hG).hasLaw.identDistrib hX)
  filter_upwards [hf.quasiMeasurePreserving.ae hq] with w hw
  exact OrderedSheet.rescale hr hc hw

end
end StationaryHorizon
