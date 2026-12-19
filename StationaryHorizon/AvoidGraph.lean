import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set

namespace StationaryHorizon

variable {Ω X U V : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Successive independent cuts leave an atomless coordinate which
almost surely misses any measurable function of the other coordinates. -/
theorem avoid_graph {x : Ω → X} {u : Ω → U} {v : Ω → V} {z : Ω → ℝ}
    (mx : Measurable x) (mu : Measurable u) (mv : Measurable v) (mz : Measurable z)
    (hx : IndepFun x (fun ω => (u ω,v ω,z ω)) P)
    (hu : IndepFun u (fun ω => (v ω,z ω)) P)
    (hv : IndepFun v z P) (hz : NullSingletonClass (P.map z))
    {F : X × U × V → ℝ} (hf : Measurable F) :
    ∀ᵐ ω ∂P, z ω ≠ F (x ω,u ω,v ω) := by
  let Y := fun ω => (x ω,u ω,v ω,z ω)
  have hy : Measurable Y := mx.prodMk (mu.prodMk (mv.prodMk mz))
  let t := fun w : X × U × V × ℝ => w.2.2.2 ≠ F (w.1,w.2.1,w.2.2.1)
  have ht : MeasurableSet {w | t w} :=
    (measurableSet_eq_fun (by fun_prop) (hf.comp (by fun_prop))).compl
  have hmap : P.map Y = (P.map x).prod ((P.map u).prod ((P.map v).prod (P.map z))) := by
    rw [show P.map Y = _ from hx.map_prod_eq_prod_map_map mx.aemeasurable
      (mu.prodMk (mv.prodMk mz)).aemeasurable,
      hu.map_prod_eq_prod_map_map mu.aemeasurable (mv.prodMk mz).aemeasurable,
      hv.map_prod_eq_prod_map_map mv.aemeasurable mz.aemeasurable]
  apply ae_of_ae_map hy.aemeasurable (p := t)
  rw [hmap,Measure.ae_prod_iff_ae_ae ht]
  filter_upwards with a
  have h₁ : MeasurableSet {w | t (a,w)} := ht.preimage (measurable_const (a := a) |>.prodMk measurable_id)
  rw [Measure.ae_prod_iff_ae_ae h₁]
  filter_upwards with b
  have h₂ : MeasurableSet {w | t (a,b,w)} := h₁.preimage (measurable_const (a := b) |>.prodMk measurable_id)
  rw [Measure.ae_prod_iff_ae_ae h₂]
  filter_upwards with c
  change ∀ᵐ r ∂P.map z, r ≠ F (a,b,c)
  rw [ae_iff]
  simp

end StationaryHorizon
