import StationaryHorizon.DirectionOrder
import StationaryHorizon.StateDrift

open Filter MeasureTheory PathLaws.Cadlag Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

def InY (g : DirectionPath) : Prop :=
  OrderedDirections g ∧ ∀ d, StateDrift (g.val d) d

variable {g : DirectionPath}

theorem OrderedDirections.slope_mono (ho : OrderedDirections g) {a b : ℝ} (hab : a ≤ b)
    (x : ℝ) : pathSlope (g.val a) x ≤ pathSlope (g.val b) x := by
  rw [pathSlope,pathSlope,slopeAt_real,slopeAt_real,EReal.coe_le_coe_iff]
  rcases le_total 0 x with hx|hx
  · have h := ho.2 _ _ hab 0 x hx
    simp only [ho.1,sub_zero] at h
    exact div_le_div_of_nonneg_right h hx
  · have h := ho.2 _ _ hab x 0 hx
    simp only [ho.1,zero_sub,neg_le_neg_iff] at h
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h (inv_nonpos.mpr hx)

theorem InY.rational_iff :
    InY g ↔ OrderedDirections g ∧ ∀ r : ℚ, StateDrift (g.val r) r := by
  refine ⟨fun h => ⟨h.1,fun r => h.2 _⟩,?_⟩
  rintro ⟨ho,hr⟩
  have monoSup (l : Filter ℝ) [l.NeBot] : Monotone (fun d => limsup (pathSlope (g.val d)) l) :=
    fun _ _ hab => limsup_le_limsup (.of_forall (ho.slope_mono hab))
  have monoInf (l : Filter ℝ) [l.NeBot] : Monotone (fun d => liminf (pathSlope (g.val d)) l) :=
    fun _ _ hab => liminf_le_liminf (.of_forall (ho.slope_mono hab))
  have hpos (r : ℚ) (h : 0 < (r:ℝ)) :
      Tendsto (pathSlope (g.val r)) atTop (𝓝 ((2*(r:ℝ) : ℝ) : EReal)) :=
    ((hr r).1.2.1 h).1
  have hneg (r : ℚ) (h : (r:ℝ) < 0) :
      Tendsto (pathSlope (g.val r)) atBot (𝓝 ((2*(r:ℝ) : ℝ) : EReal)) :=
    ((hr r).1.2.2 h).1
  have hzero := hr 0
  rw [Rat.cast_zero] at hzero
  refine ⟨ho,fun d => ?_⟩
  obtain ⟨r,hrd⟩ := exists_rat_lt d
  obtain ⟨q,hdq⟩ := exists_rat_gt d
  refine ⟨⟨fun h => by subst d; exact hzero.1.1 rfl,fun hd => ?_,fun hd => ?_⟩,
    (hr r).2.1.trans_le (monoSup atTop hrd.le),(monoInf atBot hdq.le).trans_lt (hr q).2.2⟩
  · refine ⟨tendsto_of_le_liminf_of_limsup_le ?_ ?_,
      lt_of_lt_of_le (EReal.coe_neg'.mpr (by linarith))
        ((hzero.1.1 rfl).2.trans (monoInf atBot hd.le))⟩
    · by_contra! h
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
      obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show max 0 (c/2) < d from
        max_lt hd (by linarith [EReal.coe_lt_coe_iff.mp hc']))
      obtain ⟨hu₀,hu₁⟩ := max_lt_iff.mp hu
      have hh := (hpos u hu₀).liminf_eq.ge.trans (monoInf atTop hu'.le)
      exact (hh.trans_lt hc).not_ge (EReal.coe_le_coe_iff.mpr (by linarith))
    · by_contra! h
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
      obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show d < c/2 by linarith [EReal.coe_lt_coe_iff.mp hc])
      have hh := (monoSup atTop hu.le).trans_eq (hpos u (hd.trans hu)).limsup_eq
      exact (hc'.trans_le hh).not_ge (EReal.coe_le_coe_iff.mpr (by linarith))
  · refine ⟨tendsto_of_le_liminf_of_limsup_le ?_ ?_,
      lt_of_le_of_lt ((monoSup atTop hd.le).trans (hzero.1.1 rfl).1)
        (EReal.coe_pos.mpr (by linarith))⟩
    · by_contra! h
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
      obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show c/2 < d by linarith [EReal.coe_lt_coe_iff.mp hc'])
      have hh := (hneg u (hu'.trans hd)).liminf_eq.ge.trans (monoInf atBot hu'.le)
      exact (hh.trans_lt hc).not_ge (EReal.coe_le_coe_iff.mpr (by linarith))
    · by_contra! h
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
      obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show d < min 0 (c/2) from
        lt_min hd (by linarith [EReal.coe_lt_coe_iff.mp hc]))
      obtain ⟨hu₀,hu₁⟩ := lt_min_iff.mp hu'
      have hh := (monoSup atBot hu.le).trans_eq (hneg u hu₀).limsup_eq
      exact (hc'.trans_le hh).not_ge (EReal.coe_le_coe_iff.mpr (by linarith))

theorem measurableSet_Y : MeasurableSet {g | InY g} := by
  simp only [InY.rational_iff,ofPred_and,ofPred_forall]
  exact measurableSet_orderedDirections.inter (MeasurableSet.iInter fun r =>
    (measurable_eval r) (measurableSet_stateDrift r))

end
end StationaryHorizon
