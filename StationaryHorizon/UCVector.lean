import StationaryHorizon.HypographTopology
import StationaryHorizon.WindowLaw
import Mathlib.Topology.MetricSpace.Closeds

open Filter Set TopologicalSpace MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

/-- A finite tuple in the state space (2.2). -/
structure UCVector (k : ℕ) where
  val : Fin k → ℝ → EReal
  admissible : ∀ i, IsUC (val i)

variable {k : ℕ}

/-- Local Hausdorff topology. Keep the bottom edge of every hypograph
at vertical coordinate zero and use every window radius M ≥ 1. -/
def localHypographs (f : Fin k → ℝ → EReal) (i : Fin k) (M : Ici (1:ℝ)) :
    Closeds (ℝ × ℝ) :=
  ⟨closure {p | |p.1| ≤ M.val ∧ p.2 ∈ Icc 0
    (if f i p.1 = ⊥ then 0 else Real.exp (f i p.1).toReal)}, isClosed_closure⟩

instance : TopologicalSpace (UCVector k) :=
  TopologicalSpace.induced (fun u => localHypographs u.val) inferInstance

instance : MeasurableSpace (UCVector k) := borel _
instance : BorelSpace (UCVector k) := ⟨rfl⟩

def continuousHypographs (f : Fin k → C(ℝ, ℝ)) (i : Fin k) (M : Ici (1:ℝ)) :
    Closeds (ℝ × ℝ) :=
  ⟨closure (expHypo (f i) M),isClosed_closure⟩

theorem UCVector.hypographs_eq {u : UCVector k} {f : Fin k → C(ℝ, ℝ)}
    (h : ∀ i x, u.val i x = (f i x : EReal)) :
    localHypographs u.val = continuousHypographs f := by
  funext i M
  simp [localHypographs,h,continuousHypographs,expHypo]

theorem expHypo_near {f g : ℝ → ℝ} {M : ℝ} {δ : ℝ≥0∞}
    (h : ∀ x ∈ Icc (-M) M, edist (Real.exp (f x)) (Real.exp (g x)) ≤ δ) :
    ∀ p ∈ expHypo f M, ∃ q ∈ expHypo g M, edist p q ≤ δ := by
  rintro ⟨x,y⟩ ⟨hx,hy,hy'⟩
  by_cases hz : y ≤ Real.exp (g x)
  · exact ⟨(x,y),⟨hx,hy,hz⟩,by simp⟩
  refine ⟨(x,Real.exp (g x)),⟨hx,(Real.exp_pos _).le,le_rfl⟩,?_⟩
  refine le_trans ?_ (h x (abs_le.mp hx))
  rw [edist_dist,edist_dist]
  apply ENNReal.ofReal_le_ofReal
  change y ≤ Real.exp (f x) at hy'
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr (lt_of_not_ge hz)),
    abs_of_pos (sub_pos.mpr ((lt_of_not_ge hz).trans_le hy'))]
  exact max_le (by linarith) (by linarith)

theorem continuous_local_hypographs :
    Continuous (continuousHypographs (k := k)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro M
  apply continuous_iff_continuousAt.mpr
  intro f
  let E : C(ℝ, ℝ) := ⟨Real.exp,Real.continuous_exp⟩
  have ht : Tendsto (fun g : Fin k → C(ℝ, ℝ) => E.comp (g i)) (𝓝 f) (𝓝 (E.comp (f i))) :=
    (E.continuous_postcomp.comp (continuous_apply i)).tendsto f
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht
    (Icc (-M.val) M.val) isCompact_Icc
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  filter_upwards [hu _ (edist_mem_uniformity hδ)] with g hg
  rw [Closeds.edist_eq]
  change hausdorffEDist (closure (expHypo (g i) M)) (closure (expHypo (f i) M)) < ε
  rw [hausdorffEDist_closure]
  refine lt_of_le_of_lt (hausdorffEDist_le_of_mem_edist (expHypo_near ?_) (expHypo_near ?_)) hδε
  · intro x hx
    rw [edist_comm]
    exact le_of_lt (hg x hx)
  · exact fun x hx => le_of_lt (hg x hx)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem weak_limit_UC {X : ℝ → Ω → Fin k → C(ℝ, ℝ)} {Z : Ω → Fin k → C(ℝ, ℝ)}
    {U : ℝ → Ω → UCVector k} {V : Ω → UCVector k}
    (ht : TendstoInDistribution X atTop Z (fun _ => P) P)
    (hu : ∀ t, AEMeasurable (U t) P) (hv : AEMeasurable V P)
    (he : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, ∀ i x, (U t ω).val i x = (X t ω i x : EReal))
    (he' : ∀ᵐ ω ∂P, ∀ i x, (V ω).val i x = (Z ω i x : EReal)) :
    TendstoInDistribution U atTop V (fun _ => P) P := by
  refine ⟨hu,hv,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro F hf
  obtain ⟨B,hB,hF⟩ := (isClosed_induced_iff (f := fun u : UCVector k =>
    localHypographs u.val)).mp hf
  have hc := hB.preimage (continuous_local_hypographs (k := k))
  have heq (u : Ω → UCVector k) (f : Ω → Fin k → C(ℝ, ℝ))
      (hm : AEMeasurable u P) (hm' : AEMeasurable f P)
      (hw : ∀ᵐ ω ∂P, ∀ i x, (u ω).val i x = (f ω i x : EReal)) :
      P.map u F = P.map f (continuousHypographs ⁻¹' B) := by
    rw [Measure.map_apply_of_aemeasurable hm hf.measurableSet,
      Measure.map_apply_of_aemeasurable hm' hc.measurableSet,← hF]
    apply measure_congr
    filter_upwards [hw] with ω ho
    exact propext (show localHypographs (u ω).val ∈ B ↔ continuousHypographs (f ω) ∈ B
      by rw [UCVector.hypographs_eq ho])
  simp only [ProbabilityMeasure.coe_mk]
  rw [heq V Z hv ht.aemeasurable_limit he',limsup_congr (he.mono fun t hw =>
    heq (U t) (X t) (hu t) (ht.forall_aemeasurable t) hw)]
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht.tendsto hc

end
end StationaryHorizon
