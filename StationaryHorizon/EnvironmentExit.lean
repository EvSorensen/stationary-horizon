module

public import StationaryHorizon.Environment
public import StationaryHorizon.ScaledExit

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues PathLaws.DL
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Convergence in probability is preserved by coupling to extra coordinates.
The estimate also works for functions without a measurability hypothesis. -/
theorem convergence_pullback {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {E : Type*} [PseudoMetricSpace E] {X : ℕ → Ω → E} {Y : Ω → E} {f : Ω' → Ω}
    (hf : MeasurePreserving f Q P) (h : TendstoInMeasure P X atTop Y) :
    TendstoInMeasure Q (fun n ω => X n (f ω)) atTop (fun ω => Y (f ω)) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun n => hf.measure_preimage_le {ω | ε ≤ edist (X n ω) (Y ω)})

theorem eventual_drifts {n : ℕ} (a : Fin n → ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    ∀ᶠ k in atTop, ∀ i, 0 < s k * (a i + (s k)^2) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    (hs.atTop_mul_atTop₀ hs).eventually (eventually_gt_atTop (-a i))] with k hk hi
  exact mul_pos hk (by rw [sq]; linarith only [hi])

variable {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ} {L : Ω → C(ℝ × ℝ, ℝ)}

set_option maxHeartbeats 650000 in
/-- Localization for Brownian rows coupled to a limiting sheet, with an
independent finite horizon. Only fixed-point increment convergence and
sublinear error around the limiting parabola enter from the coupling. -/
theorem environment_exit_tight (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hs : Tendsto s atTop atTop) (hm : ∀ k, Measurable (W k))
    (hw : ∀ k i, IsTwoSidedBrownianReal (fun ω => W k ω i) P)
    (hi : ∀ k, iIndepFun (fun i ω => W k ω i) P)
    (hL : Measurable L) {x y q : ℝ} (hd : 0 < q*(y-x))
    (hc : ∀ z, TendstoInMeasure P (fun k ω =>
      scaledPassage (s k) (drivers (W k ω)) k z y - scaledPassage (s k) (drivers (W k ω)) k z x)
      atTop (fun ω => L ω (z,y) - L ω (z,x)))
    (hl : ∀ u : ℝ, ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ => (L ω (q*m,u) + (u-q*m)^2) / m) atTop (𝓝 0))
    (i : Fin n) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ k in atTop,
      (P.prod (profileLaw ν)) {w | 0 ≤ (y-x)*
        (scaledExit (s k) (drivers (W k w.1)) (w.2 i) k x - q*m)} < ε := by
  have hf : MeasurePreserving Prod.fst (P.prod (profileLaw ν)) P := measurePreserving_fst
  have hx (z : ℝ) := convergence_pullback hf (hc z)
  have ht (u : ℝ) := hf.quasiMeasurePreserving.ae (hl u)
  refine scaled_exit_tight (P := P.prod (profileLaw ν))
    (W := fun k w => drivers (W k w.1)) (G := fun w => w.2 i)
    (A := fun w => w.2 i y - w.2 i x) (L := L ∘ Prod.fst) hd hs ?_ ?_
    (hL.comp measurable_fst).aemeasurable hx ht hε
  · filter_upwards [hs.eventually (eventually_gt_atTop 0), eventual_drifts a hs] with k hk hp
    obtain ⟨_, _, he⟩ := environment_stationary hk ha hp hν (hm k) (hw k) (hi k)
    filter_upwards [hf.quasiMeasurePreserving.ae (drivers_slopes (hw k)), he] with w hb he'
    exact ⟨hb, _, hp i, (he' i).1⟩
  · filter_upwards [hs.eventually (eventually_gt_atTop 0), eventual_drifts a hs] with k hk hp
    exact stationary_increment hk ha hp hν (hm k) (hw k) (hi k) i x y

end StationaryHorizon
