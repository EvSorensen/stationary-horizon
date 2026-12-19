import StationaryHorizon.CappedHorizon
import StationaryHorizon.PersistentGain

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {M a b : ℝ}

omit [MeasurableSpace Ω] in
theorem nested_increment_mono {ω : Ω}
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y →
      G ω s y - G ω s x ≤ G ω t y - G ω t x)
    {x y u v : ℝ} (hx : x ≤ u) (hy : v ≤ y) :
    Monotone (fun t => directionIncrement G x y ω t - directionIncrement G u v ω t) := by
  intro s t hst
  dsimp [directionIncrement]
  linarith only [ho s t hst x u hx, ho s t hst v y hy]

/-- For nested intervals with lengths n and n+1, the capped contribution
from the extra unit cannot stay uniformly positive at all lengths. -/
theorem HorizonLaws.trim (h : HorizonLaws P G) (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (hM : 0 ≤ M) (hab : a < b)
    (l r u v : ℕ → ℝ) (hlen : ∀ n, r n - l n = n) (hsub : ∀ n, v n - u n = n)
    (hl : ∀ n, l (n+1) ≤ u n) (hr : ∀ n, v n ≤ r (n+1)) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ¬ ∀ n,
      jumpCost G M a b (u n) (v n) ω + ENNReal.ofReal δ ≤
        jumpCost G M a b (l (n+1)) (r (n+1)) ω := by
  refine no_persistent_gain (A := M*((b-a)*(2*√(2/π))))
    (fun n => measurable_jumpCost hm M a b (l n) (r n))
    (fun n => measurable_jumpCost hm M a b (u n) (v n)) ?_ ?_ ?_
  · intro n
    filter_upwards [h.order hd] with ω ho
    exact cappedMass_compare (nested_increment_mono ho (hl n) (hr n)) M hab.le
  · intro n
    rw [h.jumpCost_shift hm hd M a b (u n) (v n),h.jumpCost_shift hm hd M a b (l n) (r n),
      hlen,hsub]
  · intro n
    have hx : l n ≤ r n := sub_nonneg.mp (by rw [hlen]; positivity)
    simpa only [hlen] using h.jumpCost_bound hm hd hM hab hx

end
end StationaryHorizon
