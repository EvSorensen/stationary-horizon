import StationaryHorizon.ClosedSites

open Filter Set
open scoped Topology

namespace StationaryHorizon

/-- Maxima restricted to intervals with rational endpoints are unique. -/
def UniqueIntervalMax (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℚ, {x | x ∈ Icc (a:ℝ) (b:ℝ) ∧ ∀ y ∈ Icc (a:ℝ) (b:ℝ), f y ≤ f x}.Subsingleton

variable {R : ℝ} {lo hi : ℝ → ℝ}

/-- Local constancy of the difference near every candidate makes the
crossing set finite. No uniqueness assumption on the geodesics is used. -/
theorem finite_crossingSites (hl : Continuous lo) (hh : Continuous hi)
    (hu : UniqueIntervalMax lo)
    (hf : ∀ z ∈ crossingSites R lo hi, ∀ᶠ y in 𝓝 z, hi y - lo y = hi z - lo z) :
    (crossingSites R lo hi).Finite := by
  let K := crossingSites R lo hi
  have hw (z : ℝ) (hz : z ∈ K) : {w | w ∈ K → w = z} ∈ 𝓝 z := by
    obtain ⟨ha,hb⟩ := abs_lt.mp (lt_of_le_of_lt hz.1 (sub_lt_self R one_pos))
    have hn := (hf z hz).and (show ∀ᶠ y in 𝓝 z, y ∈ Ioo (-R) R from
      Ioo_mem_nhds ha hb)
    obtain ⟨u,v,⟨hu',hv⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨a,hua,haz⟩ := exists_rat_btwn hu'
    obtain ⟨b,hzb,hbv⟩ := exists_rat_btwn hv
    let I := Icc (a:ℝ) (b:ℝ)
    have hc (x : ℝ) (hx : x ∈ I) : hi x - lo x = hi z - lo z ∧ x ∈ Ioo (-R) R :=
      hsub ⟨hua.trans_le hx.1,hx.2.trans_lt hbv⟩
    have hm (w : ℝ) (hw : w ∈ I) (hk : w ∈ K) : ∀ y ∈ I, lo y ≤ lo w := by
      intro y hy
      obtain ⟨he,hy₁,hy₂⟩ := hc y hy
      rcases le_total y w with h₁|h₁
      · linarith only [he,(hc w hw).1,hk.2.1 y ⟨hy₁.le,h₁⟩]
      exact hk.2.2 y ⟨h₁,hy₂.le⟩
    refine mem_of_superset (Icc_mem_nhds haz hzb) ?_
    intro w hw' hk
    have hz' : z ∈ I := ⟨haz.le,hzb.le⟩
    exact hu a b ⟨hw',hm w hw' hk⟩ ⟨hz',hm z hz' hz⟩
  obtain ⟨T,_,hT⟩ := (compact_crossingSites (R := R) hl hh).elim_nhds_subcover
    (fun z => {w | w ∈ K → w = z}) hw
  apply T.finite_toSet.subset
  intro w hw'
  obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (hT hw')
  exact (he hw').symm ▸ hz

end StationaryHorizon
