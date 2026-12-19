import StationaryHorizon.LineSides
import StationaryHorizon.LineGeometry
import StationaryHorizon.QuadDisplacement

open MeasureTheory ProbabilityTheory Real

namespace StationaryHorizon

theorem line_large {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → GridInput}
    {z r t θ D M : ℝ} {m : ℤ} {n : ℕ}
    (ht : 0 < t) (hr : 0 < r) (hθ : 0 < θ) (hz : 0 < z) (hz' : z < 1)
    (hx : θ ≤ z^2) (hy : θ ≤ (1-z)^2) (hD : 0 ≤ D) (hM : 0 < M)
    (hm : |(m:ℝ)-t*r^3*z^2| ≤ D*r^2) (hn : |(n:ℝ)-t*r^3*(1-z)^2| ≤ D*r^2)
    (hb : 16*D ≤ θ*M) (hs : 2*(D+M) ≤ t*θ*r) (hq : 4 ≤ M*r^2)
    (hl : MeasurePreserving X P (gridInputLaw z)) :
    P.real {x | M*r^2 ≤ |(lineExit (X x) n m : ℝ)|} ≤
      2 * exp (-(lineScale t θ ^ 4 / 1728)*M^3) := by
  obtain ⟨k,hk,hkm,hkr,hn',hg⟩ := line_geometry ht hr hθ hx hy
    (by nlinarith) (by nlinarith) hD hM hm hn hb hs hq
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hg
  have hR : 0 < (t+1)*r := by positivity
  have hc := lineScale_pos ht hθ
  rw [two_mul]
  exact (line_two_sides hz hz' hl hn' hk hkm hkr).trans
    (add_le_add (horizontal_cubic hz hz' hc hM hR h₁ h₃ h₅)
      (vertical_cubic hz hz' hc hM hR h₂ h₄ h₆))

end StationaryHorizon
