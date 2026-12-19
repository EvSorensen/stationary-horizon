import StationaryHorizon.Queue

open Set Filter
open scoped Topology

namespace StationaryHorizon

def LocalLeftRecord (f : ℝ → ℝ) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, y ≤ x → f y ≤ f x

def LocalRightRecord (f : ℝ → ℝ) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, x ≤ y → f y ≤ f x

variable {u : ℝ → ℝ} {x : ℝ}

theorem pastMax_ge (hc : Continuous u) (ht : Tendsto u atBot atBot) (x : ℝ) :
    u x ≤ pastMax u x :=
  le_csSup (past_bdd hc ht x) ⟨x,mem_Iic.mpr le_rfl,rfl⟩

/-- The regulator is locally constant off the record set. -/
theorem pastMax_flat (hc : Continuous u) (ht : Tendsto u atBot atBot)
    (hx : u x ≠ pastMax u x) :
    ∀ᶠ y in 𝓝 x, pastMax u y = pastMax u x := by
  obtain ⟨v,hv,hv'⟩ := exists_between ((pastMax_ge hc ht x).lt_of_ne hx)
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hv))
  have hv₀ : v < pastMax u a := by
    obtain ⟨_,⟨r,hr,rfl⟩,he⟩ := exists_lt_of_lt_csSup (nonempty_Iic.image u) hv'
    have hra : r ≤ a := by
      by_contra! h
      exact he.not_ge (le_of_lt (show u r < v from hsub ⟨h,lt_of_le_of_lt hr hb⟩))
    exact he.trans_le (le_csSup (past_bdd hc ht a) ⟨r,hra,rfl⟩)
  have he (y : ℝ) (hy : y ∈ Ioo a b) : pastMax u y = pastMax u a := by
    refine le_antisymm (csSup_le (nonempty_Iic.image u) ?_) (pastMax_mono hc ht hy.1.le)
    rintro _ ⟨r,hr,rfl⟩
    rcases le_or_gt r a with h|h
    · exact le_csSup (past_bdd hc ht a) ⟨r,h,rfl⟩
    exact (show u r < v from hsub ⟨h,lt_of_le_of_lt hr hy.2⟩).le.trans hv₀.le
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  exact (he y hy).trans (he x ⟨ha,hb⟩).symm

theorem pastMax_record (hc : Continuous u) (ht : Tendsto u atBot atBot)
    (hx : u x = pastMax u x) : LocalLeftRecord u x :=
  Eventually.of_forall fun y hy => (pastMax_ge hc ht y).trans ((pastMax_mono hc ht hy).trans_eq hx.symm)

end StationaryHorizon
