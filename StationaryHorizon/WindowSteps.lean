import StationaryHorizon.ExpectedJumps
import StationaryHorizon.StepFunctions
import StationaryHorizon.Divergence

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

def onWindow (r : ℝ) (p : C(ℝ, ℝ)) : C(Icc (-r) r, ℝ) :=
  p.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem continuous_onWindow (r : ℝ) : Continuous (onWindow r) :=
  ContinuousMap.continuous_precomp _

theorem cadlag_onWindow {g : ℝ → PinnedPath} (hd : IsCadlag (fun t => (g t).val))
    (r : ℝ) : IsCadlag (fun t => onWindow r (g t).val) := by
  constructor
  · intro t
    exact ((continuous_onWindow r).tendsto _).comp (hd.isRightContinuous t).tendsto
  · intro t
    exact ⟨onWindow r (leftProfile g t), ((continuous_onWindow r).tendsto _).comp
      (hd.tendsto_nhdsLT_leftLim t)⟩

/-- On a window containing the origin, equal endpoint increments force
equal profiles whenever all increments are ordered. -/
theorem endpoint_eq_onWindow {p q : C(ℝ, ℝ)}
    (hp : p 0 = 0) (hq : q 0 = 0) (ho : ∀ x y : ℝ, x ≤ y → p y - p x ≤ q y - q x)
    {r : ℝ} (hr : 0 ≤ r) :
    p r - p (-r) = q r - q (-r) ↔ onWindow r p = onWindow r q := by
  have hn : -r ≤ 0 := neg_nonpos.mpr hr
  constructor
  · intro he
    ext x
    change p x = q x
    linarith only [hp,hq,he,ho _ _ hn,ho _ _ hr,ho _ _ x.2.1,ho _ _ x.2.2]
  · intro he
    have h (u : ℝ) (hu : u ∈ Icc (-r) r) : p u = q u :=
      DFunLike.congr_fun he ⟨u,hu⟩
    rw [h r (right_mem_Icc.mpr (hn.trans hr)), h (-r) (left_mem_Icc.mpr (hn.trans hr))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Only countably many pairs of integer windows are needed. -/
theorem HorizonLaws.all_finite_windows (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ r a b : ℝ, ((fun t => onWindow r (G ω t).val) '' Icc a b).Finite := by
  have hf : ∀ᵐ ω ∂P, ∀ n : ℕ, (directionIncrement G (-(n+1:ℝ)) (n+1) ω ''
      Icc (-(n+1:ℝ)) (n+1)).Finite := by
    refine ae_all_iff.mpr fun n => h.finite_increments hm hd ?_ ?_ <;> linarith
  filter_upwards [hf,h.order hd] with ω hw ho
  intro r a b
  obtain ⟨n,hn⟩ := exists_nat_gt (max r (max (-a) b))
  let R := (n:ℝ)+1
  have hr : r ≤ R := (le_max_left _ _).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  have hab : Icc a b ⊆ Icc (-R) R := by
    have ha := (le_max_left (-a) b).trans (le_max_right r _)
    have hb := (le_max_right (-a) b).trans (le_max_right r _)
    unfold R
    exact Icc_subset_Icc (by linarith) (by linarith)
  have he (s t : ℝ) (hst : s ≤ t) (he : directionIncrement G (-R) R ω s =
      directionIncrement G (-R) R ω t) : onWindow r (G ω s).val = onWindow r (G ω t).val := by
    have hu := (endpoint_eq_onWindow (G ω s).2 (G ω t).2 (ho s t hst)
      (show 0 ≤ R by unfold R; positivity)).mp he
    ext x
    exact DFunLike.congr_fun hu ⟨x.val, Icc_subset_Icc (neg_le_neg hr) hr x.2⟩
  apply finite_image_of_fibers ((hw n).subset (image_mono hab))
  intro i j hij
  rcases le_total i j with hij' | hij'
  · exact he i j hij' hij
  · exact (he j i hij' hij.symm).symm

theorem HorizonLaws.all_window_steps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ∀ K : Set ℝ, IsCompact K →
      ∃ ε : ℝ, 0 < ε ∧ (∀ u ∈ Ioo (t-ε) t, ∀ x ∈ K, G ω u x = leftProfile (G ω) t x) ∧
        (∀ u ∈ Ioo t (t+ε), ∀ x ∈ K, G ω u x = G ω t x) := by
  filter_upwards [h.all_finite_windows hm hd] with ω hf
  intro t K hK
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let r := max (-a) b
  have hk : K ⊆ Icc (-r) r := fun x hx =>
    ⟨(show -r ≤ a by unfold r; linarith [le_max_left (-a) b]).trans (ha hx), (hb hx).trans (le_max_right _ _)⟩
  obtain ⟨ε, hε, hl, hr⟩ := locally_constant_sides (hf r)
    (((continuous_onWindow r).tendsto _).comp ((hd ω).tendsto_nhdsLT_leftLim t))
    ((cadlag_onWindow (hd ω) r).isRightContinuous t).tendsto
  exact ⟨ε,hε,fun u hu x hx => DFunLike.congr_fun (hl u hu) ⟨x,hk hx⟩,
    fun u hu x hx => DFunLike.congr_fun (hr u hu) ⟨x,hk hx⟩⟩

end
end StationaryHorizon
