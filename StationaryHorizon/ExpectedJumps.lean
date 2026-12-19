import StationaryHorizon.HorizonChanges
import StationaryHorizon.JumpLocations
import StationaryHorizon.FixedDirection

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

def leftProfile (g : ℝ → PinnedPath) (t : ℝ) : C(ℝ, ℝ) :=
  Function.leftLim (fun d => (g d).val) t

def incrementJumps (g : ℝ → PinnedPath) (x y : ℝ) : Set ℝ :=
  {t | leftProfile g t y - leftProfile g t x < g t y - g t x}

theorem leftProfile_limit {g : ℝ → PinnedPath} (hc : IsCadlag (fun t => (g t).val))
    (x t : ℝ) : Tendsto (fun d => g d x) (𝓝[<] t) (𝓝 (leftProfile g t x)) :=
  ((continuous_eval_const x).tendsto _).comp (hc.tendsto_nhdsLT_leftLim t)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

omit [MeasurableSpace Ω] in
theorem incrementJumps_Ioc (ω : Ω) {a b x y : ℝ}
    (hd : IsCadlag (fun t => (G ω t).val)) (ho : Monotone (directionIncrement G x y ω))
    (hf : (directionIncrement G x y ω '' Icc a b).Finite) :
    Ioc a b ∩ incrementJumps (G ω) x y = riseSet (directionIncrement G x y ω) a b := by
  ext t
  by_cases ht : t ∈ Ioc a b
  · rw [mem_inter_iff, and_iff_right ht,
      mem_riseSet_iff ho hf ht ((leftProfile_limit hd y t).sub (leftProfile_limit hd x t))]
    rfl
  · exact iff_of_false (fun h => ht h.1) (fun h => ht h.1)

/-- Theorem D.5(v). The upper endpoint can be removed because there is
almost surely no jump at any fixed direction. -/
theorem HorizonLaws.expected_jumps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {a b x y : ℝ}
    (hxy : x < y) (hab : a < b) :
    (∫⁻ ω, ((Ioo a b ∩ incrementJumps (G ω) x y).ncard : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (2 * √(2/π) * (b-a) * √(y-x)) := by
  rw [show 2 * √(2/π) * (b-a) * √(y-x) = (b-a)*(2 * √(2*(y-x)/π)) by
    rw [show 2*(y-x)/π = 2/π*(y-x) by ring, Real.sqrt_mul (by positivity)]
    ring, ← h.expected_changes hm hd hxy hab]
  apply lintegral_congr_ae
  filter_upwards [h.finite_increments hm hd hxy hab, h.order hd, (h.fixed_direction hd b).1]
    with ω hf ho hb
  have hmono : Monotone (directionIncrement G x y ω) :=
    fun _ _ ht => ho _ _ ht x y hxy.le
  have hn : b ∉ incrementJumps (G ω) x y := by
    simp only [incrementJumps, mem_ofPred_eq, leftProfile, hb, lt_self_iff_false, not_false_eq_true]
  have he : Ioo a b ∩ incrementJumps (G ω) x y = Ioc a b ∩ incrementJumps (G ω) x y := by
    ext t
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,h.1.2.lt_of_ne fun he => hn (he ▸ h.2)⟩,h.2⟩⟩
  rw [he, incrementJumps_Ioc ω (hd ω) hmono hf,
    totalChanges_ncard hmono (right_directionIncrement hd x y ω) hab.le hf]

end
end StationaryHorizon
