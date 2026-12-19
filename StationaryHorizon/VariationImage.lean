import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

open Set Filter Metric
open scoped Topology NNReal ENNReal

namespace StationaryHorizon

variable {f : ℝ → ℝ}

/-- Choosing the first point of a level prevents the level from
being attained only in the interior of a constant segment. -/
theorem variation_image (hc : Continuous f) (hm : Monotone f)
    (hp : Tendsto f atTop atTop) (hn : Tendsto f atBot atBot) :
    f '' {x | ∀ ε > 0, f (x-ε) < f (x+ε)} = univ := by
  apply eq_univ_of_forall
  intro y
  let A := {x | f x = y}
  obtain ⟨x,hx⟩ := hc.surjective hp hn y
  obtain ⟨z,hz⟩ := (hn.eventually (eventually_lt_atBot y)).exists
  have hb : BddBelow A := ⟨z,fun u hu => le_of_not_gt fun h =>
    hz.not_ge ((show f u = y from hu).symm.le.trans (hm h.le))⟩
  have ha : IsClosed A := isClosed_eq hc continuous_const
  have he : f (sInf A) = y := ha.csInf_mem ⟨x,hx⟩ hb
  refine ⟨sInf A,?_,he⟩
  intro ε hε
  have hl := sub_lt_self (sInf A) hε
  refine lt_of_lt_of_le ?_ (hm (le_add_of_nonneg_right hε.le))
  refine (hm hl.le).lt_of_ne fun h => ?_
  exact hl.not_ge (csInf_le hb (show sInf A - ε ∈ A from h.trans he))

theorem variation_lower (hc : Continuous f) (hm : Monotone f)
    (hp : Tendsto f atTop atTop) (hn : Tendsto f atBot atBot)
    {r : ℝ} (hr : 0 < r)
    (hh : ∀ x : ℝ, ∃ R : ℝ, |x| < R ∧ ∃ K : ℝ, ∀ y z : ℝ, |y| ≤ R → |z| ≤ R →
      dist (f y) (f z) ≤ K * dist y z ^ r) :
    ENNReal.ofReal r ≤ dimH {x | ∀ ε > 0, f (x-ε) < f (x+ε)} := by
  let S := {x | ∀ ε > 0, f (x-ε) < f (x+ε)}
  let θ : ℝ≥0 := ⟨r,hr.le⟩
  have ht : 0 < θ := hr
  have hd : dimH (f '' S) ≤ dimH S / θ := by
    apply dimH_image_le_of_locally_holder_on ht
    intro x _
    obtain ⟨R,hx,K,hK⟩ := hh x
    refine ⟨K.toNNReal,{z | |z| < R},
      mem_nhdsWithin_of_mem_nhds (isOpen_lt continuous_id.abs continuous_const |>.mem_nhds hx),?_⟩
    intro y hy z hz
    have hv := hK y z (le_of_lt hy) (le_of_lt hz)
    change edist (f y) (f z) ≤ ENNReal.ofReal K * edist y z ^ r
    rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr.le,
      ← ENNReal.ofReal_mul' (Real.rpow_nonneg dist_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hv
  rw [show f '' S = univ from variation_image hc hm hp hn,Real.dimH_univ] at hd
  have h' := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr ht.ne'))
    (Or.inl ENNReal.coe_ne_top)).mp hd
  rw [one_mul] at h'
  rw [ENNReal.coe_nnreal_eq] at h'
  exact h'

end StationaryHorizon
