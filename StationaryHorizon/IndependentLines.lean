import StationaryHorizon.SliceComparison
import StationaryHorizon.FutureBusemann
import StationaryHorizon.Environment
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open PathLaws.Queues PathLaws.DL.Draft MeasureTheory ProbabilityTheory

namespace StationaryHorizon

theorem recover_pinned :
    ∃ F : (ℝ → ℝ) → PinnedPath, Measurable F ∧ ∀ p : PinnedPath, F p = p := by
  let E := fun f : C(ℝ,ℝ) => fun q : ℚ => f q
  have hm : Measurable E := Measurable.of_eval fun q => ContinuousMap.measurable_eval _
  have hi : Function.Injective E := by
    intro f k he
    apply ContinuousMap.ext
    intro x
    exact congrFun (Rat.denseRange_cast.equalizer f.continuous k.continuous he) x
  obtain ⟨D,hd,he⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    measurable_pinPath (fun _ => ⟨pinPath 0⟩)
  let r := fun f : ℝ → ℝ => fun q : ℚ => f q
  refine ⟨D ∘ r,hd.comp (Measurable.of_eval fun q => measurable_pi_apply _),?_⟩
  intro p
  exact (congrFun he p.val).trans (Subtype.ext (pinPath_eq p.2))

variable {P : ProbabilityMeasure LandscapeField} {ι : Type*}

/-- The two complete profiles incident to a deterministic time cut
depend on disjoint temporal halves of the landscape. -/
theorem lines_independent (hp : IsDirectedLandscapeLaw P) (t : ℝ) (d : ι → ℝ)
    {G H : LandscapeField → ι → PinnedPath}
    (hg : ∀ᵐ g ∂P.toMeasure, ∀ i x, futureLine g t (d i) x = G g i x)
    (hh : ∀ᵐ g ∂P.toMeasure, ∀ i x, pastLine g t (d i) x = H g i x) :
    IndepFun G H P.toMeasure := by
  let past := fun i : FutureDomain (-t) => flipPoint i.val
  have hb (i : FutureDomain (-t)) : (past i).val 3 ≤ t := by
    change -i.val.val 2 ≤ t
    exact neg_le.mp i.property
  have hi := busemann_independent hp t past (fun j : ι × ℝ => d j.1)
    (fun _ => .right) (fun j => (j.2,t)) (fun _ => (0,t)) hb
    (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨F,hF,hp'⟩ := recover_pinned
  let U := fun w : ι × ℝ → ℝ => fun i => F (fun x => w (i,x))
  let V := fun w : FutureDomain (-t) → ℝ => fun i => F (fun x =>
    busemann (futureValue (-t) w) (-d i) .right (-x,-t) (0,-t))
  have hu : Measurable U := Measurable.of_eval fun i => hF.comp
    (Measurable.of_eval fun x => measurable_pi_apply _)
  have hv : Measurable V := by
    apply Measurable.of_eval
    intro i
    apply hF.comp
    apply Measurable.of_eval
    intro x
    unfold busemann rayGap targetValue
    apply Measurable.limsup
    intro k
    apply Measurable.limsup
    intro n
    exact (measurable_futureValue _ _ _ _ _).sub (measurable_futureValue _ _ _ _ _)
  refine (hi.symm.comp hu hv).congr ?_ ?_
  · filter_upwards [hg] with g he
    funext i
    exact (congrArg F (funext (he i))).trans (hp' _)
  · filter_upwards [hh] with g he
    funext i
    refine (congrArg F (funext fun x => ?_)).trans (hp' (H g i))
    exact (future_busemann (-t) (flipField g) (-d i) .right
      (p := (-x,-t)) (q := (0,-t)) le_rfl le_rfl).trans (he i x)

end StationaryHorizon
