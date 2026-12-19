import StationaryHorizon.FiniteCrossings
import StationaryHorizon.StartLimits

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {x s : ℝ}

theorem FiniteCrossings.finite_starts (hf : FiniteCrossings g) (h : RayEvent g)
    (d : ℝ) (σ S : BusemannSide) (x : ℝ) {b : ℚ} (hb : s < b) :
    ((fun w => signedRay g d σ S (w,s) b) '' Ioo (x-1) (x+1)).Finite := by
  obtain ⟨a,ha,hab⟩ := exists_rat_btwn hb
  obtain ⟨c,hbc⟩ := exists_rat_gt (b:ℝ)
  let R := |x| + 1 + |s| + |(a:ℝ)| + |(c:ℝ)|
  obtain ⟨M,_,hm⟩ := h.maxes_bound d σ (show 0 ≤ R by unfold R; positivity)
  apply (hf a b c (by exact_mod_cast hab) (by exact_mod_cast hbc) M).subset
  rintro _ ⟨w,hw,rfl⟩
  have hw' : inBox R (w,s) := by
    change |w| ≤ R ∧ |s| ≤ R
    unfold R
    have ht := abs_le.mp (le_refl |x|)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [ht.1,ht.2,hw.1,hw.2,abs_nonneg s,abs_nonneg (a:ℝ),abs_nonneg (c:ℝ)]
  refine ⟨signedRay g d σ S (w,s), (h.signed_geodesic d σ S (w,s)).1.1.2.mono
    (fun _ ht => ha.le.trans ht.1),?_,rfl⟩
  intro t ht
  have hst := ha.trans_le ht.1
  apply hm (w,s) t _ hw' _ hst (h.extreme d σ S (p := (w,s)) hst).1
  unfold R
  apply abs_le.mpr
  constructor <;> linarith only [ht.1,ht.2,abs_nonneg x,abs_nonneg s,abs_nonneg (a:ℝ),
    abs_nonneg (c:ℝ),neg_le_abs (a:ℝ),le_abs_self (c:ℝ)]

private theorem finite_eventual {K : Set ℝ} (hk : K.Finite)
    {l : Filter ℝ} {f : ℝ → ℝ} {y : ℝ} (ht : Tendsto f l (𝓝 y))
    (hm : ∀ᶠ x in l, f x ∈ K) : ∀ᶠ x in l, f x = y := by
  have hp : y ∈ (K \ {y})ᶜ := fun h => h.2 rfl
  filter_upwards [hm,ht.eventually (hk.sdiff.isClosed.isOpen_compl.mem_nhds hp)] with x hx he
  exact by_contra fun hn => he ⟨hx,hn⟩

theorem FiniteCrossings.start_stick (hf : FiniteCrossings g) (h : OrderedEvent g)
    (d : ℝ) (σ S : BusemannSide) (x : ℝ) {b : ℚ} (hb : s < b) :
    (∀ᶠ w in 𝓝[<] x, signedRay g d σ S (w,s) b = signedRay g d σ .left (x,s) b) ∧
    (∀ᶠ w in 𝓝[>] x, signedRay g d σ S (w,s) b = signedRay g d σ .right (x,s) b) := by
  obtain ⟨hl,hr⟩ := h.start_limits d σ S x hb
  have hk := hf.finite_starts h.toRayEvent d σ S x hb
  have hm : ∀ᶠ w in 𝓝 x, w ∈ Ioo (x-1) (x+1) :=
    Ioo_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  exact ⟨finite_eventual hk hl ((hm.filter_mono nhdsWithin_le_nhds).mono
    (fun w hw => mem_image_of_mem _ hw)),finite_eventual hk hr
    ((hm.filter_mono nhdsWithin_le_nhds).mono (fun w hw => mem_image_of_mem _ hw))⟩

end StationaryHorizon
