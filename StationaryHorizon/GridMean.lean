import StationaryHorizon.GridScan
import StationaryHorizon.GridReward
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Filter Topology

namespace StationaryHorizon

def GridMean (F : GridRow) (r : ℝ) :=
  ∀ m : ℤ, Tendsto (fun n : ℕ => backSum F m n / n) atTop (𝓝 (1/r))

theorem exp_grid_mean {r : ℝ} (hr : 0 < r) :
    ∀ᵐ F ∂expGrid r, GridMean F r := by
  have := isProbabilityMeasure_expMeasure hr
  apply ae_all_iff.mpr
  intro m
  let X (i : ℕ) (w : GridRow) := w (m-i)
  have hx (i : ℕ) : MeasurePreserving (X i) (expGrid r) (expMeasure r) :=
    measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure r) (m-i)
  obtain ⟨hint,hmean⟩ := integrable_and_integral_id_expMeasure hr
  have hi := iIndepFun_infinitePi (P := fun _ : ℤ => expMeasure r)
    (X := fun _ => id) (fun _ => measurable_id)
  have hs := strong_law_ae_real (μ := expGrid r) X
    ((hx 0).hasLaw.integrable_comp hint)
    (fun i j hij => hi.indepFun (i := m-i) (j := m-j) (by omega))
    (fun i => ⟨(hx i).measurable.aemeasurable,(hx 0).measurable.aemeasurable,
      (hx i).map_eq.trans (hx 0).map_eq.symm⟩)
  have he : ∫ w, X 0 w ∂expGrid r = 1/r :=
    ((hx 0).hasLaw.integral_comp hint.aestronglyMeasurable).trans hmean
  rw [he] at hs
  exact hs

theorem grid_negative_drift {ρ τ : ℝ} {I ω : GridRow} (hp : 0 < ρ) (ht : ρ < τ)
    (hi : GridMean I ρ) (hw : GridMean ω τ) (k m : ℤ) :
    Tendsto (fun n => backSum ω k n - backSum I m n) atTop atBot := by
  have hneg := sub_neg.mpr (one_div_lt_one_div_of_lt hp ht)
  have hd := Tendsto.atTop_mul_neg hneg
    (tendsto_natCast_atTop_atTop (R := ℝ)) ((hw k).sub (hi m))
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem grid_stable_of_mean {ρ τ : ℝ} {I ω : GridRow} (hp : 0 < ρ) (ht : ρ < τ)
    (hi : GridMean I ρ) (hw : GridMean ω τ) : GridStable ω I := by
  intro m
  refine ⟨grid_negative_drift hp ht hi hw m m,?_⟩
  apply (tendsto_atBot_add_const_right _ (ω m)
    (grid_negative_drift hp ht hi hw (m-1) m)).congr
  intro n
  rw [gridReward,backSum_step]
  ring

theorem exp_grid_stable {ρ τ : ℝ} (hp : 0 < ρ) (ht : ρ < τ) :
    ∀ᵐ p ∂gridStateLaw ρ τ, GridStable p.2.2 p.1 := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have hI : MeasurePreserving Prod.fst (gridStateLaw ρ τ) (expGrid ρ) :=
    measurePreserving_fst
  have hW : MeasurePreserving (fun p : GridState => p.2.2) (gridStateLaw ρ τ) (expGrid τ) :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [hI.quasiMeasurePreserving.ae (exp_grid_mean hp),
    hW.quasiMeasurePreserving.ae (exp_grid_mean (hp.trans ht))] with p hi hw
  exact grid_stable_of_mean hp ht hi hw

end StationaryHorizon
