module

public import StationaryHorizon.Coupling

@[expose] public section

open Filter MeasureTheory Set PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

/-- A single almost sure quadrangle event for every real quadruple.
The subsequence can depend on the compact square, but is common to all
the endpoints in that square. -/
theorem coupled_quadrangle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → C(ℝ × ℝ, ℝ)} {L : Ω → C(ℝ × ℝ, ℝ)}
    (he : AirySheetErrorsAsymptoticallySmall P (fun n ω => S n ω - L ω))
    (hq : ∀ a b x y : ℝ, a ≤ b → x ≤ y → ∀ᶠ n in atTop, ∀ ω,
      S n ω (a,y) + S n ω (b,x) ≤ S n ω (a,x) + S n ω (b,y)) :
    ∀ᵐ ω ∂P, ∀ a b x y : ℝ, a ≤ b → x ≤ y →
      L ω (a,y) + L ω (b,x) ≤ L ω (a,x) + L ω (b,y) := by
  let I (m : ℕ) := Icc (-(m:ℝ)) (m:ℝ)
  have hc (m : ℕ) : ∀ᵐ ω ∂P, ∀ a ∈ I m, ∀ b ∈ I m, ∀ x ∈ I m, ∀ y ∈ I m,
      a ≤ b → x ≤ y → L ω (a,y) + L ω (b,x) ≤ L ω (a,x) + L ω (b,y) := by
    let K := I m ×ˢ I m
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨u, hu, ht⟩ := (coupled_sheet_convergence he K).exists_seq_tendsto_ae
    filter_upwards [ht] with ω hω
    intro a ha b hb x hx y hy hab hxy
    have hv (c d : ℝ) (hc : c ∈ I m) (hd : d ∈ I m) :
        Tendsto (fun j => S (u j) ω (c,d)) atTop (𝓝 (L ω (c,d))) :=
      ((continuous_eval_const (⟨(c,d), hc, hd⟩ : K)).tendsto _).comp hω
    exact le_of_tendsto_of_tendsto ((hv a y ha hy).add (hv b x hb hx))
      ((hv a x ha hx).add (hv b y hb hy))
      ((hu.tendsto_atTop.eventually (hq a b x y hab hxy)).mono fun _ h => h ω)
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  intro a b x y
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max |a| |b|) (max |x| |y|))
  simp only [max_lt_iff] at hm
  exact hω m a (abs_le.mp hm.1.1.le) b (abs_le.mp hm.1.2.le)
    x (abs_le.mp hm.2.1.le) y (abs_le.mp hm.2.2.le)

end StationaryHorizon
