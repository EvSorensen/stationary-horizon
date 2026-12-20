module

public import StationaryHorizon.Horizon
public import KPZHorizon.FiniteLawAux

@[expose] public section

open MeasureTheory Filter Set PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- Recenter at b, change horizontal and vertical scales by r and c,
then add the common drift d. -/
def affinePath (r c b d : ℝ) (p : PinnedPath) : PinnedPath :=
  ⟨⟨fun x => c * (p (r*x+b) - p b) + d*x, by
    exact (continuous_const.mul ((p.1.continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).sub continuous_const)).add
      (continuous_const.mul continuous_id)⟩, by simp⟩

theorem affinePath_apply (r c b d : ℝ) (p : PinnedPath) (x : ℝ) :
    affinePath r c b d p x = c * (p (r*x+b) - p b) + d*x := rfl

theorem measurable_affinePath (r c b d : ℝ) : Measurable (affinePath r c b d) := by
  unfold affinePath
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (measurable_const.mul (((ContinuousMap.measurable_eval (r*x+b)).comp
    measurable_subtype_coe).sub ((ContinuousMap.measurable_eval b).comp
    measurable_subtype_coe))).add measurable_const

variable {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (b d : ℝ)

include hr in
theorem affine_slope {p : PinnedPath} {m : ℝ} (h : has_left_slope p m) :
    has_left_slope (affinePath r c b d p) (c*r*m+d) := by
  have h' := KPZHorizon.left_slope_reanchor b p m h
  apply (((h'.comp (tendsto_id.const_mul_atBot hr)).const_mul (c*r)).add_const d).congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change c*r*((p (r*x+b) - p b)/(r*x)) + d = (c*(p (r*x+b)-p b) + d*x)/x
  field_simp [hr.ne', hx.ne]

include hr hc

theorem affine_workload (z p : PinnedPath) (y : ℝ) :
    workload (affinePath r c b d z) (affinePath r c b d p) y =
      c * workload z p (r*y+b) := by
  have htime : (fun x => r*x+b) '' Iic y = Iic (r*y+b) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact add_le_add_left (mul_le_mul_of_nonneg_left hx hr.le) _
    · intro ht
      refine ⟨(t-b)/r, (div_le_iff₀ hr).mpr ?_, ?_⟩
      · rw [mul_comm]
        exact sub_le_iff_le_add.mpr ht
      · field_simp
        ring
  have he : (fun x => increment (affinePath r c b d p) x y -
        increment (affinePath r c b d z) x y) =
      (fun v => c*v) ∘ (fun t => increment p t (r*y+b) - increment z t (r*y+b)) ∘
        (fun x => r*x+b) := by
    funext x
    simp only [Function.comp_apply, increment, affinePath_apply]
    ring
  unfold workload
  rw [he, Set.image_comp, Set.image_comp, htime]
  exact Real.sSup_smul_of_nonneg hc.le _

theorem affine_queue {p z : PinnedPath} {a m : ℝ}
    (hp : has_left_slope p a) (hz : has_left_slope z m) (ham : a < m) :
    (queue (affinePath r c b d p, affinePath r c b d z)).2 =
      affinePath r c b d (queue (p,z)).2 := by
  have h := (queue_slopes hp hz ham).1
  have h' := (queue_slopes (affine_slope (c := c) hr b d hp) (affine_slope hr b d hz)
    (add_lt_add_left (mul_lt_mul_of_pos_left ham (mul_pos hc hr)) d)).1
  apply Subtype.ext
  ext y
  change (queue (_, _)).2 y = affinePath r c b d (queue (p,z)).2 y
  have hD {u v : PinnedPath} (hu : queue_domain u v) (x : ℝ) :
      (queue (u,v)).2 x = departure v u x := congrArg Prod.snd (queue_apply hu x)
  rw [hD h' y, affinePath_apply, hD h (r*y+b), hD h b]
  simp only [departure, affine_workload hr hc, affinePath_apply, mul_zero, zero_add]
  ring

/-- The change of scale, recentering and drift adjustment commute with the
entire finite horizon transform. -/
theorem affine_horizon {n : ℕ} {p : Fin n → PinnedPath} {a : Fin n → ℝ}
    (ha : StrictMono a) (hp : ∀ i, has_left_slope (p i) (a i)) :
    horizon n (fun i => affinePath r c b d (p i)) =
      fun i => affinePath r c b d (horizon n p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : StrictMono (fun i : Fin n => a i.succ) :=
      fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
    have hs := (horizon_order ht (p := fun i => p i.succ) (fun i => hp i.succ)).1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [horizon, Fin.cases_succ, ih ht (p := fun i => p i.succ) (fun i => hp i.succ)]
      exact affine_queue hr hc b d (hp 0) (hs i) (ha (Fin.succ_pos i))

/-- The same deterministic map sends variance rate v to c² r v and
drift m to c r m + d. -/
theorem affine_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → PinnedPath} {v m : ℝ}
    (h : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P v m) :
    is_two_sided_brownian_with_drift (fun ω => (affinePath r c b d (B ω)).1)
      P (c^2*r*v) (c*r*m+d) := by
  have hb := is_two_sided_brownian_with_drift_reanchor_provider P _ _ _ h b
  have hs := is_two_sided_brownian_with_drift_rescale_provider P _ _ _ hb r c hr.ne' hc.ne'
  rw [abs_of_pos hr] at hs
  refine ⟨hs.1, hs.2.congr_paths (Eventually.of_forall fun ω => ?_)⟩
  ext x
  change (Real.sqrt (c^2*r*v))⁻¹ * (c*(B ω (r*x+b) - B ω b) - c*r*m*x) =
    (Real.sqrt (c^2*r*v))⁻¹ * (c*(B ω (r*x+b) - B ω b) + d*x - (c*r*m+d)*x)
  ring

end
end StationaryHorizon
