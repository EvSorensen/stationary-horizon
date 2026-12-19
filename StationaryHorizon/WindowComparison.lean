import StationaryHorizon.ExitOrder
import StationaryHorizon.HorizonBasin
import StationaryHorizon.WindowSteps

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

def BetweenIncrements (a : ℝ) (l f u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a, x ≤ y →
    l y - l x ≤ f y - f x ∧ f y - f x ≤ u y - u x

theorem BetweenIncrements.centered {a : ℝ} {l f u : ℝ → ℝ}
    (h : BetweenIncrements a l f u) (ha : 0 < a)
    (he : l a - l (-a) = u a - u (-a)) {x : ℝ} (hx : x ∈ Icc (-a) a) :
    f x - f 0 = l x - l 0 := by
  have h₁ := left_mem_Icc.mpr (neg_le_self ha.le)
  have h₂ := right_mem_Icc.mpr (neg_le_self ha.le)
  have h₃ := h _ h₁ _ h₂ (neg_le_self ha.le)
  have eq (y : ℝ) (hy : y ∈ Icc (-a) a) : f y - f (-a) = l y - l (-a) := by
    linarith only [he,h₃.2,(h _ h₁ _ hy hy.1).1,(h _ hy _ h₂ hy.2).1]
  linarith only [eq x hx,eq 0 ⟨neg_nonpos.mpr ha.le,ha.le⟩]

def directionRadius (n : ℝ) := 1 / (|n|+1)

theorem directionRadius_pos (n : ℝ) : 0 < directionRadius n := by
  unfold directionRadius
  positivity

def sameEndpoints {k : ℕ} (d : Fin k → ℝ) (a n : ℝ) : Set (CadlagPath C(ℝ, ℝ)) :=
  {p | ∀ i, p.val (d i - directionRadius n) a - p.val (d i - directionRadius n) (-a) =
    p.val (d i + directionRadius n) a - p.val (d i + directionRadius n) (-a)}

theorem measurableSet_sameEndpoints {k : ℕ} (d : Fin k → ℝ) (a n : ℝ) :
    MeasurableSet (sameEndpoints d a n) := by
  have hm (v x : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val v x) :=
    (ContinuousMap.measurable_eval x).comp (measurable_eval v)
  unfold sameEndpoints
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((hm _ _).sub (hm _ _)) ((hm _ _).sub (hm _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.eventual_endpoints (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {k : ℕ} (d : Fin k → ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (⟨fun t => (G ω t).val,hd ω⟩ : CadlagPath C(ℝ, ℝ)) ∈ sameEndpoints d a n := by
  have hf := ae_all_iff.mpr (fun i => (h.fixed_direction hd (d i)).1)
  have ht : Tendsto directionRadius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id))
  filter_upwards [hf,h.all_window_steps hm hd] with ω hw hs
  unfold sameEndpoints
  simp only [mem_ofPred_eq]
  apply eventually_all.mpr
  intro i
  obtain ⟨ε,hε,hl,hr⟩ := hs (d i) (Icc (-a) a) isCompact_Icc
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  have hp := directionRadius_pos n
  have he (x : ℝ) (hx : x ∈ Icc (-a) a) :
      G ω (d i - directionRadius n) x = G ω (d i + directionRadius n) x := by
    rw [hl _ ⟨by linarith,by linarith⟩ x hx, hr _ ⟨by linarith,by linarith⟩ x hx,
      leftProfile, hw i]
  rw [he a (right_mem_Icc.mpr (neg_le_self ha.le)),he (-a) (left_mem_Icc.mpr (neg_le_self ha.le))]

end
end StationaryHorizon
