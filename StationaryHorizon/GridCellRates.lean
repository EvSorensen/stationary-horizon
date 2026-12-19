import StationaryHorizon.GridCell
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

theorem scale_exponential {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    MeasurePreserving (fun x : ℝ => x / s) (expMeasure r) (expMeasure (r*s)) := by
  have hm : Measurable (fun x : ℝ => x / s) := measurable_id.div_const _
  refine ⟨hm,?_⟩
  rw [← expMeasure_one_map_div hr,Measure.map_map hm (show Measurable (fun x : ℝ => x / r) by fun_prop),
    ← expMeasure_one_map_div (mul_pos hr hs)]
  congr 1
  funext x
  change x / r / s = x / (r*s)
  field_simp

theorem grid_cell_law {ρ τ : ℝ} (hp : 0 < ρ) (ht : ρ < τ) :
    MeasurePreserving burkeMap
      ((expMeasure ρ).prod ((expMeasure (τ-ρ)).prod (expMeasure τ)))
      ((expMeasure ρ).prod ((expMeasure (τ-ρ)).prod (expMeasure τ))) := by
  have ht₀ := hp.trans ht
  let s := (τ-ρ)/τ
  have hs : 0 < s := div_pos (sub_pos.mpr ht) ht₀
  have hs' : s < 1 := (div_lt_one ht₀).mpr (by linarith)
  have he : (1-s)*τ = ρ := by unfold s; field_simp; ring
  have hf : s*τ = τ-ρ := div_mul_cancel₀ _ ht₀.ne'
  have h := (scale_exponential (sub_pos.mpr hs') ht₀).prod
    ((scale_exponential hs ht₀).prod (scale_exponential one_pos ht₀))
  rw [he,hf,one_mul] at h
  let scale (p : ℝ × ℝ × ℝ) := (p.1/τ,p.2.1/τ,p.2.2/τ)
  have hm : MeasurePreserving scale (burkeLaw s)
      ((expMeasure ρ).prod ((expMeasure (τ-ρ)).prod (expMeasure τ))) := h
  have hc : burkeMap ∘ scale = scale ∘ burkeMap := by
    have hx (x : ℝ) : max (x/τ) 0 = max x 0 / τ := by
      simpa using max_div_div_right ht₀.le x 0
    funext p
    simp only [Function.comp_apply,scale,burkeMap,← sub_div,hx,← add_div,
      min_div_div_right ht₀.le]
  refine ⟨measurable_burkeMap,?_⟩
  rw [← hm.map_eq,Measure.map_map measurable_burkeMap hm.measurable,hc,
    ← Measure.map_map hm.measurable measurable_burkeMap,map_burkeMap_burkeLaw hs hs']

end StationaryHorizon
