import StationaryHorizon.SignedRegularity
import StationaryHorizon.BusemannLine
import StationaryHorizon.HorizonBasin

open Filter Set Real MeasureTheory PathLaws PathLaws.DL.Draft PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

def LineDrift (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ x, |f x - 2*d*x| ≤ A + ε*|x|

theorem LineDrift.limit {f : ℝ → ℝ} {d : ℝ} (h : LineDrift f d) {l : Filter ℝ}
    (hl : Tendsto (fun x => |x|) l atTop) :
    Tendsto (fun x => f x / x) l (𝓝 (2*d)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,hA⟩ := h (ε/2) (by positivity)
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop (A/(ε/2)))] with x hx hx'
  have hn := abs_pos.mp hx
  rw [Real.dist_eq,div_sub' hn,mul_comm x (2*d),abs_div]
  exact (div_lt_iff₀ hx).mpr (by linarith only [hA x,(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hx'])

theorem line_drift_ae {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (t d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, LineDrift (fun x => busemann (landscapeValue g) d .right (x,t) (0,t)) d := by
  obtain ⟨G,_,hd,h,he⟩ := busemann_line hp t
  let W := fun g => (√2)⁻¹ • ((G g d).val - linearDriftPath (2*d))
  have hw : IsTwoSidedBrownianReal W P.toMeasure := (h.fixed_direction hd d).2.2
  have hg := brownian_two_sided_ae_linear_growth_provider P.toMeasure (fun _ : Fin 1 => W)
    (fun _ => hw.1) (fun _ => hw.2.1)
  filter_upwards [hg,he] with g hω hv
  intro ε hε
  have hs : 0 < √2 := by positivity
  obtain ⟨A,_,hb⟩ := (hω (ε/√2) (by positivity)).2
  refine ⟨√2*A,fun x => ?_⟩
  dsimp only
  rw [(hv d x).1]
  have hu := mul_le_mul_of_nonneg_left (hb 0 x) hs.le
  change √2 * |(√2)⁻¹ * (G g d x - 2*d*x)| ≤ √2 * (A + ε/√2*|x|) at hu
  rw [abs_mul,abs_of_pos (inv_pos.mpr hs),mul_inv_cancel_left₀ hs.ne',
    mul_add,← mul_assoc,mul_div_cancel₀ _ hs.ne'] at hu
  exact hu

/-- If a family has the Brownian drift at rational directions, horizontal
comparison determines the drift at every direction and both signs. -/
theorem BusemannEvent.interpolate_drift {g : LandscapeField} (h : BusemannEvent g) (t : ℝ)
    (hr : ∀ q : ℚ, LineDrift (fun x => busemann (landscapeValue g) q .right (x,t) (0,t)) q)
    (d : ℝ) (σ : BusemannSide) :
    LineDrift (fun x => busemann (landscapeValue g) d σ (x,t) (0,t)) d := by
  intro ε he
  obtain ⟨p,hp,hpd⟩ := exists_rat_btwn (show d-ε/4 < d by linarith)
  obtain ⟨q,hdq,hq⟩ := exists_rat_btwn (show d < d+ε/4 by linarith)
  obtain ⟨A,hA⟩ := hr p (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hr q (ε/2) (by positivity)
  refine ⟨max A B,fun x => ?_⟩
  have hl := abs_le.mp (hA x)
  have hu := abs_le.mp (hB x)
  have h₁ := le_max_left A B
  have h₂ := le_max_right A B
  rcases le_total 0 x with hx|hx
  · have hm := h.compare (σ := .right) (τ := σ) (Or.inl hpd) hx t
    have hn := h.compare (σ := σ) (τ := .right) (Or.inl hdq) hx t
    rw [abs_of_nonneg hx] at hl hu
    rw [abs_le,abs_of_nonneg hx]
    constructor <;> linarith only [hl.1,hu.2,h₁,h₂,hm,hn,mul_le_mul_of_nonneg_right hp.le hx,
      mul_le_mul_of_nonneg_right hq.le hx]
  · have hm := h.compare (σ := .right) (τ := σ) (Or.inl hpd) hx t
    have hn := h.compare (σ := σ) (τ := .right) (Or.inl hdq) hx t
    have rev (e : ℝ) (τ : BusemannSide) : busemann (landscapeValue g) e τ (0,t) (x,t) =
        -busemann (landscapeValue g) e τ (x,t) (0,t) := by
      linarith only [h.add e τ (0,t) (x,t) (0,t),h.add e τ (0,t) (0,t) (0,t)]
    rw [rev,rev] at hm hn
    rw [abs_of_nonpos hx] at hl hu
    rw [abs_le,abs_of_nonpos hx]
    constructor <;> linarith only [hu.1,hl.2,h₁,h₂,hm,hn,mul_le_mul_of_nonpos_right hp.le hx,
      mul_le_mul_of_nonpos_right hq.le hx]

end StationaryHorizon
