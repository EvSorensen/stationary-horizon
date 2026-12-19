import StationaryHorizon.ConeCut
import StationaryHorizon.WindowComparison

open Filter Set

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C a d T ε : ℝ}

/-- Equality of two increments on the starting line, tested only at
the two endpoints of the window. -/
def MatchingSlab (L : ℝ → ℝ → ℝ → ℝ → ℝ) (a d ε T : ℝ) : Prop :=
  L a 0 ((d-ε)*T) T - L (-a) 0 ((d-ε)*T) T =
  L a 0 ((d+ε)*T) T - L (-a) 0 ((d+ε)*T) T

/-- Exact stabilization throughout a cone of future destinations. -/
def ConeLimit (L : ℝ → ℝ → ℝ → ℝ → ℝ) (a d : ℝ) : Prop :=
  ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧ ∃ f : ℝ → ℝ,
    ∀ u ≥ R, ∀ v : ℝ, |v-d| ≤ ε → ∀ x ∈ Icc (-a) a,
      L x 0 (u*v) u - L 0 0 (u*v) u = f x

theorem GlobalParabolicBound.cone_comparison (h : GlobalParabolicBound L C)
    (hm : MetricComposition L) (hq : Quadrangle L) (a d : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u v : ℝ, 2*T ≤ u → |v-d| ≤ ε/2 →
      BetweenIncrements a (fun x => L x 0 ((d-ε)*T) T) (fun x => L x 0 (u*v) u)
        (fun x => L x 0 ((d+ε)*T) T) := by
  filter_upwards [h.cone_cut hm a d (half_pos he),eventually_gt_atTop 0] with T hc ht
  intro u v hu hv x hx y hy hxy
  have htu : T < u := by linarith
  obtain ⟨z,hz⟩ := (hm x (u*v) 0 T u ht htu).1
  obtain ⟨w,hw⟩ := (hm y (u*v) 0 T u ht htu).1
  dsimp only at hz hw
  have h₁ := abs_le.mp (hc x u v z (abs_le.mpr hx) hu hv hz)
  have h₂ := abs_le.mp (hc y u v w (abs_le.mpr hy) hu hv hw)
  have hl : (d-ε)*T ≤ z := (le_div_iff₀ ht).mp (by linarith only [h₁.1])
  have hr : w ≤ (d+ε)*T := (div_le_iff₀ ht).mp (by linarith only [h₂.2])
  constructor
  · linarith only [hz,hq 0 T ht x y _ _ hxy hl,hm.triangle ht htu y z (u*v)]
  · linarith only [hw,hq 0 T ht x y _ _ hxy hr,hm.triangle ht htu x w (u*v)]

theorem GlobalParabolicBound.cone_limit (h : GlobalParabolicBound L C)
    (hm : MetricComposition L) (hq : Quadrangle L) (ha : 0 < a)
    (he : 0 < ε) (hf : ∃ᶠ T in atTop, MatchingSlab L a d ε T) :
    ConeLimit L a d := by
  obtain ⟨T,hT,hc,ht⟩ := (hf.and_eventually
    ((h.cone_comparison hm hq a d he).and (eventually_gt_atTop 0))).exists
  exact ⟨ε/2,2*T,half_pos he,by positivity,
    fun x => L x 0 ((d-ε)*T) T - L 0 0 ((d-ε)*T) T,
    fun u hu v hv x hx => (hc u v hu hv).centered ha hT hx⟩

end
end StationaryHorizon
