import StationaryHorizon.Calibration
import StationaryHorizon.JumpDescription

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

/-- The two geometric consequences of Theorem 5.5 used in the
construction of directed geodesics. -/
structure RayEvent (g : LandscapeField) : Prop extends BusemannEvent g where
  dense : Dense {d | Exceptional (landscapeValue g) d}
  tails : ∀ d, Exceptional (landscapeValue g) d ↔ ∀ s, DivergentGap g s d

theorem ray_event {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, RayEvent g := by
  filter_upwards [busemann_event hp,exceptional_dense hp,exceptional_iff_tails hp]
    with g h hd ht
  exact ⟨h,hd,ht⟩

variable {g : LandscapeField} {a b d s t x y z : ℝ} {σ : BusemannSide}

/-- A horizontal interval witnessing an intermediate jump strictly
separates any two distinct directions. -/
theorem RayEvent.separate (h : RayEvent g) (hab : a < b) (x s : ℝ)
    (σ τ : BusemannSide) :
    (∃ y < x, busemann (landscapeValue g) a σ (x,s) (y,s) <
      busemann (landscapeValue g) b τ (x,s) (y,s)) ∧
    (∃ y > x, busemann (landscapeValue g) a σ (y,s) (x,s) <
      busemann (landscapeValue g) b τ (y,s) (x,s)) := by
  obtain ⟨e,he,ha,hb⟩ := dense_iff_exists_between.mp h.dense a b hab
  obtain ⟨hr,hl⟩ := (h.tails e).mp he s
  have aux (u v : ℝ) (huv : u < v) (hd : directionGap g s e u < directionGap g s e v) :
      busemann (landscapeValue g) a σ (v,s) (u,s) <
        busemann (landscapeValue g) b τ (v,s) (u,s) := by
    refine lt_of_le_of_lt (h.compare (τ := .left) (Or.inl ha) huv.le s)
      (lt_of_lt_of_le ?_ (h.compare (σ := .right) (Or.inl hb) huv.le s))
    unfold directionGap at hd
    linarith only [hd,h.add e .left (v,s) (u,s) (0,s),h.add e .right (v,s) (u,s) (0,s)]
  obtain ⟨y,hy,hy'⟩ := ((eventually_lt_atBot x).and
    (hl.eventually (eventually_lt_atBot (directionGap g s e x)))).exists
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop x).and
    (hr.eventually (eventually_gt_atTop (directionGap g s e x)))).exists
  exact ⟨⟨y,hy,aux y x hy hy'⟩,⟨z,hz,aux x z hz hz'⟩⟩

theorem Calibrated.start_comparison (hc : Calibrated g d σ (x,s) (z,t))
    (h : BusemannEvent g) (hst : s < t) (y : ℝ) :
    busemann (landscapeValue g) d σ (x,s) (y,s) ≤
      landscapeValue g x s z t - landscapeValue g y s z t := by
  have hu := h.weight_le d σ (p := (y,s)) (q := (z,t)) hst
  unfold Calibrated at hc
  dsimp only at hu hc
  linarith only [hu,hc,h.add d σ (x,s) (y,s) (z,t)]

/-- The entire maximizing set, with no measurability condition on the
selection, has asymptotic direction d. -/
theorem RayEvent.speed (h : RayEvent g) {f : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, Calibrated g d σ (x,s) (f t,t)) :
    Tendsto (fun t => f t / t) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hlt⟩ := (h.separate ha x s .right σ).1
    obtain ⟨ε,he,hw⟩ := h.bracket a (show 0 < |x|+|y|+|s|+1 by positivity)
    filter_upwards [hf,hw,eventually_gt_atTop s,eventually_gt_atTop 0] with t ht hb hs h₀
    apply (lt_div_iff₀ h₀).mpr
    by_contra! hz
    rw [mul_comm] at hz
    have hn := (hb a (by simpa using he.le) y x s (by linarith [abs_nonneg x,abs_nonneg s])
      (by linarith [abs_nonneg y,abs_nonneg s]) (by linarith [abs_nonneg x,abs_nonneg y]) hy.le).2
    linarith only [hlt,hn,ht.start_comparison h.toBusemannEvent hs y,
      h.regular.ordered s t hs y x _ _ hy.le hz]
  · intro b hb
    obtain ⟨y,hy,hlt⟩ := (h.separate hb x s σ .left).2
    obtain ⟨ε,he,hw⟩ := h.bracket b (show 0 < |x|+|y|+|s|+1 by positivity)
    filter_upwards [hf,hw,eventually_gt_atTop s,eventually_gt_atTop 0] with t ht ha hs h₀
    apply (div_lt_iff₀ h₀).mpr
    by_contra! hz
    rw [mul_comm] at hz
    have hn := (ha b (by simpa using he.le) x y s (by linarith [abs_nonneg y,abs_nonneg s])
      (by linarith [abs_nonneg x,abs_nonneg s]) (by linarith [abs_nonneg x,abs_nonneg y]) hy.le).1
    have hr := h.add d σ (x,s) (y,s) (x,s)
    linarith only [hlt,hn,ht.start_comparison h.toBusemannEvent hs y,hr,h.add d σ (x,s) (x,s) (x,s),
      h.regular.ordered s t hs x y _ _ hy.le hz]

end StationaryHorizon
