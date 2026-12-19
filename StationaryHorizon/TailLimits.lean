import StationaryHorizon.TailTransfer

open Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Division of an extended height by a real coordinate, with the
usual extended-real convention when the coordinate is zero. -/
def slopeAt (f : ℝ → EReal) (x : ℝ) := f x * ((x⁻¹ : ℝ) : EReal)

theorem slopeAt_real (f : ℝ → ℝ) (x : ℝ) :
    slopeAt (fun y => (f y : EReal)) x = ((f x / x : ℝ) : EReal) := by
  rw [slopeAt,← EReal.coe_mul,div_eq_mul_inv]

theorem slopeAt_pos (f : ℝ → EReal) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (slopeAt f x ≤ a ↔ f x ≤ ((a*x : ℝ) : EReal)) ∧
    ((a : EReal) ≤ slopeAt f x ↔ ((a*x : ℝ) : EReal) ≤ f x) := by
  unfold slopeAt
  cases f x with
  | bot => simp [-EReal.coe_mul, EReal.bot_mul_coe_of_pos (inv_pos.mpr hx)]
  | top => simp [-EReal.coe_mul, EReal.top_mul_coe_of_pos (inv_pos.mpr hx)]
  | coe z =>
    simp only [← EReal.coe_mul,EReal.coe_le_coe_iff,← div_eq_mul_inv,and_true,
      div_le_iff₀ hx,le_div_iff₀ hx]

theorem slopeAt_neg (f : ℝ → EReal) {x : ℝ} (hx : x < 0) (a : ℝ) :
    (slopeAt f x ≤ a ↔ ((a*x : ℝ) : EReal) ≤ f x) ∧
    ((a : EReal) ≤ slopeAt f x ↔ f x ≤ ((a*x : ℝ) : EReal)) := by
  unfold slopeAt
  cases f x with
  | bot => simp [-EReal.coe_mul, EReal.bot_mul_coe_of_neg (inv_lt_zero'.mpr hx)]
  | top => simp [-EReal.coe_mul, EReal.top_mul_coe_of_neg (inv_lt_zero'.mpr hx)]
  | coe z =>
    simp only [← EReal.coe_mul,EReal.coe_le_coe_iff,← div_eq_mul_inv,and_true,
      div_le_iff_of_neg hx,le_div_iff_of_neg hx]

def TailComparison (f g : ℝ → EReal) (l : Filter ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    ((∀ᶠ x in l, f x ≤ (a : EReal)) → ∀ᶠ x in l, g x ≤ b) ∧
    ((∀ᶠ x in l, (b : EReal) ≤ f x) → ∀ᶠ x in l, (a : EReal) ≤ g x)

theorem TailComparison.limits {f g : ℝ → EReal} {l : Filter ℝ}
    (h : TailComparison f g l) :
    liminf f l ≤ liminf g l ∧ limsup g l ≤ limsup f l := by
  constructor
  · by_contra! he
    obtain ⟨a,ha,hb⟩ := EReal.exists_between_coe_real he
    obtain ⟨b,hab,hb'⟩ := EReal.exists_between_coe_real hb
    exact ha.not_ge (le_liminf_of_le (h := (h a b (EReal.coe_lt_coe_iff.mp hab)).2
      ((eventually_lt_of_lt_liminf hb').mono fun _ hx => hx.le)))
  · by_contra! he
    obtain ⟨b,ha,hb⟩ := EReal.exists_between_coe_real he
    obtain ⟨a,ha',hab⟩ := EReal.exists_between_coe_real ha
    exact hb.not_ge (limsup_le_of_le (h := (h a b (EReal.coe_lt_coe_iff.mp hab)).1
      ((eventually_lt_of_limsup_lt ha').mono fun _ hx => hx.le)))

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ} {f : ℝ → EReal}

theorem GlobalParabolicBound.right_comparison (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t) :
    TailComparison (slopeAt f) (slopeAt (fun y => (evolve L f s t y : EReal))) atTop := by
  have ht : Tendsto (fun y : ℝ => |y|) atTop atTop :=
    tendsto_atTop_mono le_abs_self tendsto_id
  intro a b hab
  constructor
  · intro he
    obtain ⟨r,hr⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop 0))
    have hu := h.transfer_upper (a := a) hf hl hst ht |r| (by
      filter_upwards [eventually_ge_atTop 0] with y hy
      intro x
      rcases le_total r x with hx|hx
      · exact .inl ((slopeAt_pos f (hr x hx).2 a).1.mp (hr x hx).1)
      · right
        rw [abs_of_nonneg hy]
        refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
          linarith [le_abs_self r,neg_abs_le (x-y),abs_nonneg r,abs_nonneg (x-y)])
      (sub_pos.mpr hab)
    filter_upwards [hu,eventually_gt_atTop 0] with y hy h0
    rw [slopeAt_real,EReal.coe_le_coe_iff,div_le_iff₀ h0]
    rw [abs_of_pos h0] at hy
    linarith
  · intro he
    have hu := h.transfer_lower (a := b) hf hl hst ht (by
      filter_upwards [he,eventually_gt_atTop 0] with y hy h0
      exact (slopeAt_pos f h0 b).2.mp hy) (sub_pos.mpr hab)
    filter_upwards [hu,eventually_gt_atTop 0] with y hy h0
    rw [slopeAt_real,EReal.coe_le_coe_iff,le_div_iff₀ h0]
    rw [abs_of_pos h0] at hy
    linarith

theorem GlobalParabolicBound.left_comparison (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t) :
    TailComparison (slopeAt f) (slopeAt (fun y => (evolve L f s t y : EReal))) atBot := by
  have ht : Tendsto (fun y : ℝ => |y|) atBot atTop :=
    tendsto_atTop_mono (fun y => neg_le_abs y) tendsto_neg_atBot_atTop
  intro a b hab
  constructor
  · intro he
    have hu := h.transfer_lower (a := a) hf hl hst ht (by
      filter_upwards [he,eventually_lt_atBot 0] with y hy h0
      exact (slopeAt_neg f h0 a).1.mp hy) (sub_pos.mpr hab)
    filter_upwards [hu,eventually_lt_atBot 0] with y hy h0
    rw [slopeAt_real,EReal.coe_le_coe_iff,div_le_iff_of_neg h0]
    rw [abs_of_neg h0] at hy
    linarith
  · intro he
    obtain ⟨r,hr⟩ := eventually_atBot.mp (he.and (eventually_lt_atBot 0))
    have hu := h.transfer_upper (a := b) hf hl hst ht |r| (by
      filter_upwards [eventually_le_atBot 0] with y hy
      intro x
      rcases le_total x r with hx|hx
      · exact .inl ((slopeAt_neg f (hr x hx).2 b).2.mp (hr x hx).1)
      · right
        rw [abs_of_nonpos hy]
        refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
          linarith [neg_abs_le r,le_abs_self (x-y),abs_nonneg r,abs_nonneg (x-y)])
      (sub_pos.mpr hab)
    filter_upwards [hu,eventually_lt_atBot 0] with y hy h0
    rw [slopeAt_real,EReal.coe_le_coe_iff,le_div_iff_of_neg h0]
    rw [abs_of_neg h0] at hy
    linarith

theorem TailComparison.tendsto {u v : ℝ → EReal} {l : Filter ℝ} [l.NeBot]
    {a : EReal} (h : TailComparison u v l) (ha : Tendsto u l (𝓝 a)) :
    Tendsto v l (𝓝 a) :=
  tendsto_of_le_liminf_of_limsup_le (ha.liminf_eq.ge.trans h.limits.1)
    (h.limits.2.trans ha.limsup_eq.le)

theorem GlobalParabolicBound.slope_limits (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hl : SliceContinuous L s) (hst : s < t) :
    ∀ l ∈ ({atTop,atBot} : Set (Filter ℝ)),
      let u := slopeAt f
      let v := slopeAt (fun y => (evolve L f s t y : EReal))
      liminf u l ≤ liminf v l ∧ limsup v l ≤ limsup u l ∧
      ∀ a : EReal, Tendsto u l (𝓝 a) → Tendsto v l (𝓝 a) := by
  intro l hl'
  simp only [mem_insert_iff,mem_singleton_iff] at hl'
  rcases hl' with rfl|rfl
  · have he := h.right_comparison hf hl hst
    exact ⟨he.limits.1,he.limits.2,fun _ ha => he.tendsto ha⟩
  · have he := h.left_comparison hf hl hst
    exact ⟨he.limits.1,he.limits.2,fun _ ha => he.tendsto ha⟩

end
end StationaryHorizon
