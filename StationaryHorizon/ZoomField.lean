import StationaryHorizon.DilateLaw
import StationaryHorizon.BusemannShift
import StationaryHorizon.LandscapeCylinders

open Filter Set MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField} {q ε : ℝ}

/-- Agreement of two landscapes inside a fixed horizontal window
during the initial time interval in Lemma B.3. -/
def WindowAgreement (g h : LandscapeField) (c ε : ℝ) : Prop :=
  ∀ x s y t : ℝ, |x-c| ≤ 1/4 → |y-c| ≤ 1/4 → 0 ≤ s → s < t → t ≤ ε →
    landscapeValue g x s y t = landscapeValue h x s y t

def zoomField (c q : ℝ) (g : LandscapeField) : LandscapeField :=
  if h : 0 < q then dilateField h (moveField c (1/q) 0 g) else g

theorem zoom_preserving (hp : IsDirectedLandscapeLaw P) (c q : ℝ) :
    MeasurePreserving (zoomField c q) P.toMeasure P.toMeasure := by
  unfold zoomField
  by_cases hq : 0 < q
  · simp only [dite_eq_left hq]
    have hd : MeasurePreserving (dilateField hq) P.toMeasure P.toMeasure := by
      obtain ⟨_,_,h⟩ := hp
      exact ⟨(dilateField hq).measurable,congrArg ProbabilityMeasure.toMeasure (dilate_law h hq)⟩
    exact hd.comp (translate_preserving hp (c,1/q))
  · simp only [dite_eq_right hq]
    exact MeasurePreserving.id _

theorem zoom_value (g : LandscapeField) (c : ℝ) (hq : 0 < q) {s t : ℝ} (hst : s < t)
    (x y : ℝ) :
    landscapeValue (zoomField c q g) x s y t =
      q * landscapeValue g (x/q^2+c) (s/q^3+1/q) (y/q^2+c) (t/q^3+1/q) := by
  unfold zoomField
  rw [dite_eq_left hq]
  change landscapeValue (dilateLandscape hq (moveLandscape c (1/q) 0 g)) _ _ _ _ = _
  rw [dilate_value _ _ hst,move_value _ _ _ _ (div_lt_div_of_pos_right hst
    (show 0 < q^3 by positivity))]
  ring_nf

theorem zoom_shift (g : LandscapeField) (c : ℝ) (hq : 0 < q) :
    moveField (q^2) 0 0 (zoomField c q g) = zoomField (c+1) q g := by
  apply field_ext
  intro x s y t ht
  change landscapeValue (moveLandscape _ _ _ _) _ _ _ _ = _
  rw [move_value _ _ _ _ ht]
  simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [zoom_value g c hq ht,zoom_value g _ hq ht]
  rw [add_div,add_div,div_self (pow_ne_zero 2 hq.ne')]
  ring_nf

theorem zoom_point (c : ℝ) (he : 0 < ε) (p : LandscapeDomain) :
    ∀ᶠ q : ℝ in atTop, ∀ g h, WindowAgreement g h c ε →
      zoomField c q g p = zoomField c q h p := by
  have ht (x : ℝ) : Tendsto (fun q : ℝ => x/q^3+1/q) atTop (nhds 0) := by
    simpa using (((show Tendsto (fun q : ℝ => q^3) atTop atTop from tendsto_pow_atTop (by decide))).const_div_atTop x).add
      ((show Tendsto (fun q : ℝ => q) atTop atTop from tendsto_id).const_div_atTop 1)
  have hs (x : ℝ) : ∀ᶠ q : ℝ in atTop, |x/q^2+c-c| ≤ 1/4 := by
    simp only [add_sub_cancel_right]
    have hx := (((show Tendsto (fun q : ℝ => q^2) atTop atTop from tendsto_pow_atTop (by decide))).const_div_atTop x).abs
    rw [abs_zero] at hx
    exact hx.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hs (p.val 0),hs (p.val 1),(ht (p.val 3)).eventually (ge_mem_nhds he),
    ((show Tendsto (fun q : ℝ => q^2) atTop atTop from tendsto_pow_atTop (by decide))).eventually (eventually_ge_atTop (-p.val 2)),
    eventually_gt_atTop 0] with q hx hy hT hq₂ hq
  intro g h hag
  have h₀ : 0 ≤ p.val 2/q^3+1/q := by
    field_simp
    linarith
  have hp := add_lt_add_left (div_lt_div_of_pos_right p.property
    (show 0 < q^3 by positivity)) (1/q)
  have hv (f : LandscapeField) :
      landscapeValue f (p.val 0) (p.val 2) (p.val 1) (p.val 3) = f p := by
    rw [landscapeValue,dite_eq_left p.property]
    congr 1
    apply Subtype.ext
    funext j
    fin_cases j <;> rfl
  rw [← hv,← hv (zoomField c q h),zoom_value g _ hq p.property,
    zoom_value h _ hq p.property,hag _ _ _ _ hx hy h₀ hp hT]

end
end StationaryHorizon
