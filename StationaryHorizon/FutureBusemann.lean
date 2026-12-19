import StationaryHorizon.IndependentCut
import StationaryHorizon.Busemann

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

abbrev FutureDomain (T : ℝ) := {p : LandscapeDomain // T ≤ p.val 2}

def futureValue (T : ℝ) (w : FutureDomain T → ℝ) (x s y t : ℝ) : ℝ :=
  if h : s < t then
    if hs : T ≤ s then w ⟨continuumMetricPoint x y s t h,hs⟩ else 0
  else 0

theorem measurable_futureValue (T x s y t : ℝ) :
    Measurable (fun w => futureValue T w x s y t) := by
  unfold futureValue
  split
  · split
    · exact measurable_pi_apply _
    · exact measurable_const
  · exact measurable_const

theorem future_target (T : ℝ) (g : LandscapeField) (u v : ℝ)
    {p : SpaceTimePoint} (hp : T ≤ p.2) :
    targetValue (futureValue T (fun i => g i.val)) u v p =
      targetValue (landscapeValue g) u v p := by
  simp only [targetValue,futureValue,landscapeValue,dite_eq_left hp]

theorem future_busemann (T : ℝ) (g : LandscapeField) (d : ℝ) (σ : BusemannSide)
    {p q : SpaceTimePoint} (hp : T ≤ p.2) (hq : T ≤ q.2) :
    busemann (futureValue T (fun i => g i.val)) d σ p q =
      busemann (landscapeValue g) d σ p q := by
  simp only [busemann,rayGap,future_target T g _ _ hp,future_target T g _ _ hq]

/-- Theorem 5.3(i). Arbitrary index sets allow all directions, both
signs and every pair of future points in one independence statement. -/
theorem busemann_independent {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) (T : ℝ) {ι κ : Type*}
    (past : ι → LandscapeDomain) (d : κ → ℝ) (σ : κ → BusemannSide)
    (p q : κ → SpaceTimePoint) (hb : ∀ i, (past i).val 3 ≤ T)
    (hs : ∀ j, T ≤ (p j).2) (ht : ∀ j, T ≤ (q j).2) :
    IndepFun (fun g : LandscapeField => fun i => g (past i))
      (fun g => fun j => busemann (landscapeValue g) (d j) (σ j) (p j) (q j)) P.toMeasure := by
  obtain ⟨_,_,h⟩ := hp
  have hi := independent_time_cut h T past (fun i : FutureDomain T => i.val) hb (fun i => i.property)
  let F := fun w : FutureDomain T → ℝ => fun j =>
    busemann (futureValue T w) (d j) (σ j) (p j) (q j)
  have hm : Measurable F := by
    apply Measurable.of_eval
    intro j
    unfold F busemann rayGap targetValue
    apply Measurable.limsup
    intro k
    apply Measurable.limsup
    intro n
    exact (measurable_futureValue _ _ _ _ _).sub (measurable_futureValue _ _ _ _ _)
  refine (hi.comp measurable_id hm).congr Filter.EventuallyEq.rfl ?_
  exact .of_forall fun g => funext fun j => future_busemann T g (d j) (σ j) (hs j) (ht j)

end
end StationaryHorizon
