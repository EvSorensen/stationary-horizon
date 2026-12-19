import StationaryHorizon.ArrivalDensity
import StationaryHorizon.ArrivalMean
import StationaryHorizon.MeanExtension
import StationaryHorizon.ArrivalBoxes

open MeasureTheory Set Real PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

theorem arrivalIntensity_box {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    arrivalIntensity (arrivalBox t a b) = ENNReal.ofReal ((b-a)*(2 * √(2*t/π))) := by
  rw [arrivalIntensity,arrivalBox,Measure.prod_prod,Real.volume_Ioc,
    withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,integral_separationDensity ht,mul_comm,
    ← ENNReal.ofReal_mul' (by positivity)]

theorem arrivals_nonpos (g : ℝ → PinnedPath) {t : ℝ} (ht : t ≤ 0) (a b : ℝ) :
    arrivals g (arrivalBox t a b) = 0 := by
  rw [arrivals,jumpPoints_apply id (arrivalBox_measurable _ _ _)]
  refine Eq.trans (tsum_congr (g := fun _ : ℝ => (0:ℝ≥0∞)) ?_) tsum_zero
  intro ξ
  exact indicator_of_notMem (fun h => (not_lt_of_ge
    (ht.trans (onset (forwardJump g ξ)).2)) h.2.1) _

theorem arrivalIntensity_nonpos {t : ℝ} (ht : t ≤ 0) (a b : ℝ) :
    arrivalIntensity (arrivalBox t a b) = 0 := by
  rw [arrivalIntensity,arrivalBox,Measure.prod_prod,withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio,
    Ioo_eq_empty_of_le ht,Measure.restrict_empty,lintegral_zero_measure,zero_mul]

def arrivalWindow (n : ℕ) := arrivalBox (n+1) (-(n+1:ℝ)) (n+1)

theorem arrivalWindow_mem (n : ℕ) : arrivalWindow n ∈ arrivalBoxes :=
  ⟨_,mem_range_self _,_,⟨-(n+1:ℝ),n+1,by linarith,rfl⟩,rfl⟩

theorem arrivalWindow_mono : Monotone arrivalWindow := by
  intro i j hij p hp
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hh : (i:ℝ)+1 ≤ j+1 := by linarith
  exact ⟨lt_of_lt_of_le hp.1 hh,lt_of_le_of_lt (neg_le_neg hh) hp.2.1,le_trans hp.2.2 hh⟩

theorem arrivalWindow_cover : ⋃ n, arrivalWindow n = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt (max p.1 |p.2|)
  obtain ⟨ht,hx⟩ := max_lt_iff.mp hn
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  exact mem_iUnion.mpr ⟨n,show p.1 < n+1 by linarith,show -(n+1:ℝ) < p.2 by linarith,
    show p.2 ≤ n+1 by linarith⟩

theorem arrivalWindow_finite (n : ℕ) : arrivalIntensity (arrivalWindow n) ≠ ∞ := by
  rw [arrivalWindow,arrivalIntensity_box (by positivity)]
  exact ENNReal.ofReal_ne_top

/-- Lemma 8.6. The intensity is specified on all Borel sets, including
sets touching the time-zero boundary. -/
theorem HorizonLaws.arrival_intensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    HasMeanOn P (arrivals ∘ G) S (arrivalIntensity S) := by
  refine mean_from_generator arrivalBoxes_generate arrivalBoxes_pi ?_
    arrivalWindow arrivalWindow_mem arrivalWindow_finite arrivalWindow_mono arrivalWindow_cover hs
  rintro _ ⟨_,⟨t,rfl⟩,_,⟨a,b,hab,rfl⟩,rfl⟩
  change HasMeanOn _ _ (arrivalBox t a b) (arrivalIntensity (arrivalBox t a b))
  rcases le_or_gt t 0 with ht|ht
  · simp [HasMeanOn,arrivals_nonpos _ ht,arrivalIntensity_nonpos ht]
  rw [arrivalIntensity_box ht]
  exact h.arrivals_mean hm hd (show (0:ℝ≥0) < ⟨t,ht.le⟩ from ht) hab

end
end StationaryHorizon
