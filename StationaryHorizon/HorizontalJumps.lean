import StationaryHorizon.DirectionJumps
import StationaryHorizon.BusemannLine
import StationaryHorizon.JumpStats

open PathLaws PathLaws.DL.Draft PathLaws.Queues MeasureTheory Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {G : ℝ → PinnedPath} {P : ProbabilityMeasure LandscapeField}
    {t : ℝ}

def HorizontalVersion (g : LandscapeField) (t : ℝ) (G : ℝ → PinnedPath) : Prop :=
  ∀ d x : ℝ,
    busemann (landscapeValue g) d .right (x,t) (0,t) = G d x ∧
    busemann (landscapeValue g) d .left (x,t) (0,t) = leftProfile G d x

theorem HorizontalVersion.increment (hv : HorizontalVersion g t G)
    (h : BusemannEvent g) (x y d : ℝ) :
    busemann (landscapeValue g) d .right (y,t) (x,t) = G d y - G d x ∧
    busemann (landscapeValue g) d .left (y,t) (x,t) = leftProfile G d y - leftProfile G d x := by
  constructor
  · linarith only [h.add d .right (y,t) (x,t) (0,t), (hv d x).1, (hv d y).1]
  · linarith only [h.add d .left (y,t) (x,t) (0,t), (hv d x).2, (hv d y).2]

theorem HorizontalVersion.jumps (hv : HorizontalVersion g t G)
    (h : BusemannEvent g) {x y : ℝ} (hxy : x ≤ y) :
    directionJumps g (y,t) (x,t) = incrementJumps G x y := by
  ext d
  have he := h.compare (Or.inr (show d = d ∧ BusemannSide.left = .left ∧
    BusemannSide.right = .right from ⟨rfl,rfl,rfl⟩)) hxy t
  simp only [directionJumps,incrementJumps,mem_ofPred_eq,
    ← (hv.increment h x y d).1, ← (hv.increment h x y d).2]
  exact ⟨fun hn => he.lt_of_ne hn, fun ht => ht.ne⟩

/-- The fixed-time clause in Theorem 5.5(iv), simultaneously for
every nontrivial horizontal interval. -/
theorem horizontal_jumps_unbounded (hp : IsDirectedLandscapeLaw P) (t : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ x y : ℝ, x < y →
      ¬ BddAbove (directionJumps g (y,t) (x,t)) ∧
      ¬ BddBelow (directionJumps g (y,t) (x,t)) := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp t
  filter_upwards [busemann_event hp,he,hH.all_increment_limits hd] with g h hv hl
  intro x y hxy
  have hi := fun d => (HorizontalVersion.increment hv h x y d).1
  obtain ⟨_,hu,hb⟩ := hl x y hxy
  let f := fun d => G g d y - G g d x
  have heq {S : Set ℝ} (hs : IsPreconnected S) (ha : S ⊆ (directionJumps g (y,t) (x,t))ᶜ)
      {a b : ℝ} (h₁ : a ∈ S) (h₂ : b ∈ S) : f a = f b :=
    (hi a).symm.trans ((h.constant_off_jumps _ _ hs ha h₁ h₂ .right .right).trans (hi b))
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,h₁,h₂⟩ := ((eventually_gt_atTop a).and
      (hu.eventually (eventually_gt_atTop (f (a+1))))).exists
    exact h₂.ne (heq (isPreconnected_Ioi (a := a)) (fun _ h h' => h.not_ge (ha h'))
      (lt_add_one a) h₁)
  · rintro ⟨a,ha⟩
    obtain ⟨b,h₁,h₂⟩ := ((eventually_lt_atBot a).and
      (hb.eventually (eventually_lt_atBot (f (a-1))))).exists
    exact h₂.ne (heq (isPreconnected_Iio (a := a)) (fun _ h h' => h.not_ge (ha h'))
      h₁ (sub_lt_self a one_pos))

end
end StationaryHorizon
