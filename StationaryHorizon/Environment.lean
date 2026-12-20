module

public import StationaryHorizon.ScaledBLPP

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues PathLaws.DL

namespace StationaryHorizon

noncomputable section

def pinPath (f : C(ℝ, ℝ)) : PinnedPath :=
  ⟨⟨fun x => f x - f 0, f.continuous.sub continuous_const⟩, sub_self _⟩

theorem measurable_pinPath : Measurable pinPath := by
  unfold pinPath
  apply Measurable.subtype_mk
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)

theorem pinPath_eq {f : C(ℝ, ℝ)} (h : f 0 = 0) : (pinPath f).val = f := by
  ext x
  exact show f x - f 0 = f x by rw [h, sub_zero]

variable {k : ℕ}

/-- The recursion reads the first k + 1 rows. Repeating the first row
afterwards preserves zero slopes without asking for extra randomness. -/
def drivers (f : RowProfiles k) (j : ℕ) : PinnedPath :=
  pinPath (f (if h : j < k+1 then ⟨j,h⟩ else 0))

theorem drivers_row (f : RowProfiles k) (i : Fin (k+1)) :
    drivers f i.val = pinPath (f i) := by simp [drivers, i.isLt]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → RowProfiles k}

omit [IsProbabilityMeasure P] in
theorem rows_drivers (hw : ∀ i, IsTwoSidedBrownianReal (fun ω => W ω i) P) :
    ∀ᵐ ω ∂P, rows (drivers (W ω)) k = W ω := by
  filter_upwards [ae_all_iff.mpr (fun i => (hw i).aemeasurable_and_zero_provider.2)] with ω h
  funext i
  unfold rows
  rw [drivers_row, pinPath_eq (h i)]

theorem drivers_slopes (hw : ∀ i, IsTwoSidedBrownianReal (fun ω => W ω i) P) :
    ∀ᵐ ω ∂P, ∀ j, has_left_slope (drivers (W ω) j) 0 := by
  have hs := ae_all_iff.mpr fun i => KPZHorizon.brownian_left_slope P _ _
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hw i))
  filter_upwards [hs, rows_drivers hw] with ω h he
  have ht (i : Fin (k+1)) : has_left_slope (pinPath (W ω i)) 0 := by
    have he' := congrFun he i
    unfold rows at he'
    rw [drivers_row] at he'
    rw [he']
    exact h i
  exact fun _ => ht _

omit [IsProbabilityMeasure P] in
theorem drivers_law {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    (hρ : is_two_sided_brownian_with_drift Subtype.val ρ 1 0) (hm : Measurable W)
    (hw : ∀ i, IsTwoSidedBrownianReal (fun ω => W ω i) P)
    (hi : iIndepFun (fun i ω => W ω i) P) :
    MeasurePreserving (fun ω (j : Fin (k+1)) => drivers (W ω) j.val)
      P (Measure.pi (fun _ => ρ)) := by
  have hpin : pinPath ∘ (Subtype.val : PinnedPath → C(ℝ, ℝ)) = id :=
    funext fun p => Subtype.ext (pinPath_eq p.2)
  have hmap (i : Fin (k+1)) : P.map (pinPath ∘ (fun ω => W ω i)) = ρ := by
    have h := identDistrib_two_sided_brownian_with_drift_provider P ρ _ _ _ _
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hw i)) hρ
    simpa only [hpin, Measure.map_id] using (h.comp measurable_pinPath).map_eq
  have hmeas (i : Fin (k+1)) : Measurable (pinPath ∘ fun ω => W ω i) :=
    measurable_pinPath.comp ((measurable_pi_apply i).comp hm)
  simp only [drivers_row]
  refine ⟨Measurable.of_eval hmeas, ?_⟩
  have he := (hi.comp (fun _ => pinPath) (fun _ => measurable_pinPath)).map_fun_eq_pi_map
    (fun i => (hmeas i).aemeasurable)
  simp only [hmap] at he
  exact he

variable {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]

set_option maxHeartbeats 650000 in
/-- Adjoin an independent horizon to the given Brownian rows without
changing their coupling to other random variables on Ω. -/
theorem environment_stationary {s : ℝ} (hs : 0 < s) (ha : StrictMono a)
    (hpos : ∀ i, 0 < s*(a i+s^2))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hm : Measurable W) (hw : ∀ i, IsTwoSidedBrownianReal (fun ω => W ω i) P)
    (hi : iIndepFun (fun i ω => W ω i) P) :
    ∃ U : Ω × (Fin n → PinnedPath) → Fin n → PinnedPath,
      HasLaw U (profileLaw ν) (P.prod (profileLaw ν)) ∧
      ∀ᵐ w ∂P.prod (profileLaw ν), ∀ i,
        has_left_slope (boundary s (w.2 i)) (s*(a i+s^2)) ∧
        ∀ y, U w i y = scaledHeight s (drivers (W w.1)) (w.2 i) k y -
          scaledHeight s (drivers (W w.1)) (w.2 i) k 0 := by
  obtain ⟨ρ, hρ, hB⟩ := KPZHorizon.pinned_brownian_law_exists 0
  have hd := drivers_law hB hm hw hi
  have hj : HasLaw (fun w : Ω × (Fin n → PinnedPath) =>
      ((fun j : Fin (k+1) => drivers (W w.1) j.val), w.2))
      ((Measure.pi (fun _ => ρ)).prod (profileLaw ν)) (P.prod (profileLaw ν)) :=
    (hd.prod (MeasurePreserving.id (profileLaw ν))).hasLaw
  have hfst : MeasurePreserving Prod.fst (P.prod (profileLaw ν)) P := measurePreserving_fst
  exact scaled_blpp_law (P := P.prod (profileLaw ν)) (W := fun w => drivers (W w.1))
    (G := Prod.snd) hs ha hpos hν hB k hj (hfst.quasiMeasurePreserving.ae (drivers_slopes hw))

theorem stationary_increment {s : ℝ} (hs : 0 < s) (ha : StrictMono a)
    (hpos : ∀ i, 0 < s*(a i+s^2))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hm : Measurable W) (hw : ∀ i, IsTwoSidedBrownianReal (fun ω => W ω i) P)
    (hi : iIndepFun (fun i ω => W ω i) P) (i : Fin n) (x y : ℝ) :
    IdentDistrib (fun w : Ω × (Fin n → PinnedPath) =>
      scaledHeight s (drivers (W w.1)) (w.2 i) k y -
      scaledHeight s (drivers (W w.1)) (w.2 i) k x)
      (fun w => w.2 i y - w.2 i x) (P.prod (profileLaw ν)) (P.prod (profileLaw ν)) := by
  obtain ⟨U, hU, he⟩ := environment_stationary hs ha hpos hν hm hw hi
  have hp : HasLaw Prod.snd (profileLaw ν) (P.prod (profileLaw ν)) :=
    measurePreserving_snd.hasLaw
  have hmeas (t : ℝ) : Measurable (fun p : Fin n → PinnedPath => p i t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  have h := (hU.identDistrib hp).comp ((hmeas y).sub (hmeas x))
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans h
  filter_upwards [he] with w hw'
  change U w i y - U w i x = _
  rw [(hw' i).2 y, (hw' i).2 x, sub_sub_sub_cancel_right]

end
end StationaryHorizon
