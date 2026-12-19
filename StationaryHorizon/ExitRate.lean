import StationaryHorizon.QuadScale
import StationaryHorizon.RainsIdentity
import StationaryHorizon.OppositeMoments

open MeasureTheory ProbabilityTheory Real

namespace StationaryHorizon

noncomputable section

def rateMoment (w z : ℝ) (n m : ℕ) := (w/z)^m * ((1-z)/(1-w))^n

def rateWeight (w z : ℝ) (n m : ℕ) (p : GridRegion) :=
  (w-z) * quadScaledHeight p n m w z

structure HasRateMoment (w z : ℝ) (n m : ℕ) : Prop where
  positive : 0 < rateMoment w z n m
  measurable : Measurable (rateWeight w z n m)
  moment : ∫⁻ p, ENNReal.ofReal (exp (rateWeight w z n m p)) ∂unitRegion =
    ENNReal.ofReal (rateMoment w z n m)

theorem scaled_rate_moment {w z : ℝ} (hw : 0 < w) (hw' : w < 1) (hz : 0 < z)
    (ht : z < 1) (n m : ℕ) : HasRateMoment w z n m := by
  have hq := scale_quad_law hw ht
  have hm : Measurable (fun p => (w-z) * quadValue p n m) :=
    measurable_const.mul (measurable_quadValue n m)
  refine ⟨?_,hm.comp hq.measurable,(hq.lintegral_comp hm.exp.ennreal_ofReal).trans
    (mixed_mgf hw hw' hz ht n m)⟩
  unfold rateMoment
  have := sub_pos.mpr hw'
  have := sub_pos.mpr ht
  positivity

theorem exit_rate_product {z w t u a : ℝ} {v : Bool} {n m : ℕ}
    (hz : 0 < z) (ht : z < 1) (h₁ : HasRateMoment w t n m) (h₂ : HasRateMoment u a n m)
    (hc : w-t + (u-a) = 0)
    (he : ∀ p, quadExit (quadScale p z z) v n m →
      quadScaledHeight p n m w t = quadScaledHeight p n m u a) :
    ((regionLaw z).real {p | quadExit p v n m})^2 ≤ rateMoment w t n m * rateMoment u a n m := by
  have hq : MeasurePreserving (fun p => quadScale p z z) unitRegion (regionLaw z) :=
    scale_quad_law hz ht
  let A := {p | quadExit p v n m}
  have hm : MeasurableSet A := measurable_quadExit v n m
  have hl : (regionLaw z).real A = unitRegion.real ((fun p => quadScale p z z) ⁻¹' A) :=
    congrArg ENNReal.toReal (hq.measure_preimage hm.nullMeasurableSet).symm
  change ((regionLaw z).real A)^2 ≤ _
  rw [hl]
  refine opposite_moments (hq.measurable hm) h₁.measurable ?_ h₁.positive h₂.positive
    h₁.moment h₂.moment
  intro p hp
  rw [rateWeight,rateWeight,he p hp,← add_mul,hc,zero_mul]

theorem exit_horizontal_product {z a : ℝ} {n m : ℕ} (ha : 0 < a) (haz : a < z)
    (hz : z < 1) (h : 0 < n+m) :
    let u := (a+z)/2
    ((regionLaw z).real {p | quadExit p false n m})^2 ≤
      rateMoment u a n m * rateMoment u z n m := by
  let u := (a+z)/2
  have hu : 0 < u := by unfold u; linarith
  have hu' : u < 1 := by unfold u; linarith
  refine exit_rate_product (ha.trans haz) hz
    (scaled_rate_moment hu hu' ha (haz.trans hz) n m)
    (scaled_rate_moment hu hu' (ha.trans haz) hz n m) (by ring) ?_
  intro p hp
  exact (quad_horizontal_eq hu (by unfold u; linarith) hp h haz.le hz).symm

theorem exit_vertical_product {z a : ℝ} {n m : ℕ} (hz : 0 < z) (hza : z < a)
    (ha : a < 1) (h : 0 < n+m) :
    let u := (a+z)/2
    ((regionLaw z).real {p | quadExit p true n m})^2 ≤
      rateMoment a u n m * rateMoment z u n m := by
  let u := (a+z)/2
  have hu : 0 < u := by unfold u; linarith
  have hu' : u < 1 := by unfold u; linarith
  refine exit_rate_product hz (hza.trans ha)
    (scaled_rate_moment (hz.trans hza) ha hu hu' n m)
    (scaled_rate_moment hz (hza.trans ha) hu hu' n m) (by ring) ?_
  intro p hp
  exact (quad_vertical_eq hz (by unfold u; linarith) hu' hp h hza.le).symm

end

end StationaryHorizon
