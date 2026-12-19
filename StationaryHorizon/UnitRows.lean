import StationaryHorizon.UnitParameters
import StationaryHorizon.DOV
import StationaryHorizon.RowError
import PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired
import PathLaws.LastPassage.BrownianContinuumFixedSlabLimit

open PathLaws PathLaws.DL PathLaws.DL.Draft MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- Convert a sheet normalized by the row count to the normalization
by the number of transitions. The four parameters tend to (1,1,0,0). -/
def changeUnit (p : Sheet × ℝ × ℝ × ℝ × ℝ) : Sheet :=
  ⟨fun z => p.2.1 * p.1 (p.2.2.1*z.1,p.2.2.1*z.2) +
    p.2.2.2.1 * (1 + p.2.2.2.2*(z.2-z.1)), by fun_prop⟩

theorem continuous_changeUnit : Continuous changeUnit := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [changeUnit, ContinuousMap.coe_mk]
  fun_prop

def unitRows (k : ℕ) (W : RowEnvironment) :=
  changeUnit (preliminaryAirySheet (sheetBrownianRows k W),unitParameters k)

private theorem unit_change_algebra (k : ℕ) (f : RowProfiles k) (x y : ℝ) (hk : 1 ≤ k)
    (hxy : start (transitionScale k) x ≤ endpoint (transitionScale k) y) :
    changeUnit (preliminaryAirySheet f,unitParameters k) (x,y) =
      transitionScale k * (lastPassage f
        ⟨(start (transitionScale k) x,endpoint (transitionScale k) y),hxy⟩ -
        Real.sqrt k * (1 + (endpoint (transitionScale k) y - start (transitionScale k) x))) := by
  let a := transitionScale k
  let r := sheetScale k
  have ha : 0 < a := by unfold a transitionScale; positivity
  have hr : 0 < r := by unfold r sheetScale; positivity
  have hx (u : ℝ) : start r ((r/a)^2*u) = start a u := by
    unfold start
    field_simp
  have hy : endpoint r ((r/a)^2*y) = endpoint a y := by rw [endpoint,hx,endpoint]
  have he : start r ((r/a)^2*x) ≤ endpoint r ((r/a)^2*y) := by rw [hx,hy]; exact hxy
  have hpass := preliminary_formula k f _ _ he
  have heq : (⟨(start r ((r/a)^2*x),endpoint r ((r/a)^2*y)),he⟩ : TimeInterval) =
      ⟨(start a x,endpoint a y),hxy⟩ := Subtype.ext (Prod.ext (hx x) hy)
  rw [heq] at hpass
  dsimp only [changeUnit, ContinuousMap.coe_mk, unitParameters]
  rw [hpass, ← transitionScale_cube]
  generalize lastPassage f _ = L
  unfold endpoint start
  change a/r*(r*(L-2*r^3-2*((r/a)^2*y-(r/a)^2*x)*r)) +
    2*a*(r^3-a^3)*(1+1/a^2*(y-x)) = a*(L-a^3*(1+(2/a^2*y+1-2/a^2*x)))
  field_simp
  ring

theorem unitRows_readout (k : ℕ) (hk : 1 ≤ k) (x y : ℝ)
    (ho : 0 + 2*x*(k:ℝ)^(-(1:ℝ)/3) ≤ 1 + 2*y*(k:ℝ)^(-(1:ℝ)/3)) (W : RowEnvironment) :
    unitRows k W (x,y) = brownianPublicContinuumReadout readRows k x y 0 1
      (by exact_mod_cast hk) (by norm_num)
      (by simp only [one_mul, zero_mul, Int.floor_natCast, Int.floor_zero]; omega) ho W := by
  have hx : start (transitionScale k) x = 0 + 2*x*(k:ℝ)^(-(1:ℝ)/3) := by
    rw [transitionScale_clock, zero_add]
  have hy : endpoint (transitionScale k) y = 1 + 2*y*(k:ℝ)^(-(1:ℝ)/3) := by
    rw [endpoint, transitionScale_clock, add_comm]
  have he : start (transitionScale k) x ≤ endpoint (transitionScale k) y := by
    rw [hx,hy]; exact ho
  rw [unitRows, unit_change_algebra k _ x y hk he]
  rw [← scaledRows_readout]
  have hu : 0 + rowScale k*x = start (transitionScale k) x := by
    rw [hx, rowScale, mul_right_comm]
  have hv : 1 + rowScale k*y = endpoint (transitionScale k) y := by
    rw [hy, rowScale, mul_right_comm]
  have hb : blockRows W 0 k = sheetBrownianRows k W := by
    funext i
    simp [blockRows, sheetBrownianRows]
  dsimp only [scaledRows]
  rw [hu,hv,zero_mul,one_mul,Int.floor_natCast,Int.floor_zero,sub_zero,
    rowLPP_eq _ he (show ((k:ℤ)-0).toNat = k by simp)]
  change _ = transitionScale k * (lastPassage (blockRows W 0 k) _ - _)
  rw [hb]

end
end StationaryHorizon
