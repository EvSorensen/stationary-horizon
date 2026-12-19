import StationaryHorizon.SliceComparison
import StationaryHorizon.FiniteCrossings

open Set Filter

namespace StationaryHorizon

/-- The upper profile must have a record from the left, the lower
profile one from the right. Both functions are sums of two profiles. -/
def crossingSites (R : ℝ) (lo hi : ℝ → ℝ) : Set ℝ :=
  {z | |z| ≤ R - 1 ∧ (∀ y ∈ Icc (-R) z, hi y ≤ hi z) ∧
    (∀ y ∈ Icc z R, lo y ≤ lo z)}

variable {R z : ℝ} {lo hi f lo' hi' k : ℝ → ℝ}

theorem BoundsIncrements.site (hf : BoundsIncrements R lo f hi)
    (hk : BoundsIncrements R lo' k hi') (hz : |z| ≤ R - 1)
    (hm : ∀ y, k y + f y ≤ k z + f z) :
    z ∈ crossingSites R (lo + lo') (hi + hi') := by
  obtain ⟨hl,hr⟩ := abs_le.mp (hz.trans (sub_le_self _ zero_le_one))
  refine ⟨hz,?_,?_⟩
  · intro y hy
    simp only [Pi.add_apply]
    linarith only [hm y,(hf y z hy.1 hy.2 hr).2,(hk y z hy.1 hy.2 hr).2]
  · intro y hy
    simp only [Pi.add_apply]
    linarith only [hm y,(hf z y hl hy.1 hy.2).1,(hk z y hl hy.1 hy.2).1]

variable {g : LandscapeField}

def FiniteSites (g : LandscapeField) : Prop :=
  ∀ t : ℚ, ∀ R n : ℕ, 0 < n →
    (crossingSites R (futureLine g t (-(n:ℝ)) + pastLine g t (-(n:ℝ)))
      (futureLine g t n + pastLine g t n)).Finite

theorem FiniteSites.crossings (hc : FiniteSites g) (h : EscapeEvent g)
    (h' : EscapeEvent (flipField g)) : FiniteCrossings g := by
  intro a b c hab hbc M
  have ha : (a:ℝ) < b := by exact_mod_cast hab
  have hb : (b:ℝ) < c := by exact_mod_cast hbc
  obtain ⟨R,hR⟩ := exists_nat_gt (M+1)
  have hm : M ≤ (R:ℝ) - 1 := (le_sub_iff_add_le.mpr hR.le)
  have hr := hm.trans (sub_le_self _ zero_le_one)
  obtain ⟨n,hn,hf,hk⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((h.future_bounds hb R).and (h'.past_bounds ha R))).exists
  apply (hc b R n hn).subset
  rintro _ ⟨f,hg,hM,rfl⟩
  have hl := left_mem_Icc.mpr (ha.trans hb).le
  have ht : (b:ℝ) ∈ Icc (a:ℝ) (c:ℝ) := ⟨ha.le,hb.le⟩
  have hu := right_mem_Icc.mpr (ha.trans hb).le
  apply (hf (f c) ((hM _ hu).trans hr)).site (hk (f a) ((hM _ hl).trans hr)) ((hM _ ht).trans hm)
  intro y
  exact (h.regular.metric.triangle ha hb (f a) y (f c)).trans_eq (hg.2 hl ht hu ha hb).symm

end StationaryHorizon
