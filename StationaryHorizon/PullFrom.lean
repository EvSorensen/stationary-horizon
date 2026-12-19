import StationaryHorizon.LocalizesAt

open Set Filter PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

abbrev SpaceTimePoint := ℝ × ℝ

def inBox (a : ℝ) (p : SpaceTimePoint) : Prop := |p.1| ≤ a ∧ |p.2| ≤ a

def targetValue (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ) (p : SpaceTimePoint) : ℝ :=
  L p.1 p.2 (u*v) u

def pullFrom (L : ℝ → ℝ → ℝ → ℝ → ℝ) (n M : ℝ) (f : ℝ → ℝ) (p : SpaceTimePoint) : ℝ :=
  sSup ((fun z => L p.1 p.2 z n + f z) '' Icc (-M) M)

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {a b n D M d : ℝ} {f : ℝ → ℝ}

theorem pullFrom_congr {f' : ℝ → ℝ} (h : EqOn f f' (Icc (-M) M)) :
    pullFrom L n M f = pullFrom L n M f' := by
  funext p
  unfold pullFrom
  congr 1
  exact Set.EqOn.image_eq (fun _ hz => congrArg (_ + ·) (h hz))

/-- Exact agreement at a future cut propagates to a whole box.
Only the restriction of the spatial profile to the exit interval is used. -/
theorem LocalizesAt.pull (hl : LocalizesAt L a b n D M) (hm : MetricComposition L)
    (hb : b < n) (hM : 0 < M) (hd : |d| < D) (hf : IsLineLimit L n d f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, |v-d| ≤ ε →
      ∀ p : SpaceTimePoint, inBox a p → p.2 ≤ b →
        targetValue L u v p - targetValue L u v (0,n) = pullFrom L n M f p := by
  obtain ⟨ε,he,hf'⟩ := hf M hM
  refine ⟨min ε (D-|d|),lt_min he (sub_pos.mpr hd),?_⟩
  unfold LocalizesAt at hl
  filter_upwards [hl,hf',eventually_gt_atTop n] with u hloc hline hn
  intro v hv p hp hs
  have hsn := hs.trans_lt hb
  have hw : |v| ≤ D := by
    have h₁ : |v| ≤ |v-d|+|d| := by simpa using abs_add_le (v-d) d
    linarith only [h₁,(le_min_iff.mp hv).2]
  have heq := hline v (le_min_iff.mp hv).1
  obtain ⟨z,hz⟩ := (hm p.1 (u*v) p.2 n u hsn hn).1
  have hZ := abs_le.mp (hloc p.1 p.2 v z hp.1 hp.2 hs hw hz)
  dsimp only at hz
  unfold pullFrom
  symm
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨z,hZ,?_⟩
    change L p.1 p.2 z n + f z = L p.1 p.2 (u*v) u - L 0 n (u*v) u
    linarith only [hz,heq z hZ]
  · rintro _ ⟨y,hy,rfl⟩
    change L p.1 p.2 y n + f y ≤ L p.1 p.2 (u*v) u - L 0 n (u*v) u
    linarith only [hm.triangle hsn hn p.1 y (u*v),heq y hy]

end
end StationaryHorizon
