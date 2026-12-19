import StationaryHorizon.GridAxes
import StationaryHorizon.GridCrop

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

/-- A maximizing trail, listed from the endpoint back to the boundary. -/
def GridBest (Y H : GridWeights) (B : GridBoundary) (c : ℝ)
    (n : ℕ) (m : ℤ) (q : GridTrail) :=
  ∃ v, GridWalk Y H B c n m q v ∧ ∀ l u, GridWalk Y H B c n m l u → u ≤ v

theorem GridRegular.best {Y : GridWeights} {h : GridRow} (hr : GridRegular Y h)
    {B : GridBoundary} {c v : ℝ} {n : ℕ} {m : ℤ} {q : GridTrail}
    (p : GridWalk Y (gridHeight Y h) B c n m q v) (hv : v + c = gridHeight Y h n m) :
    GridBest Y (gridHeight Y h) B c n m q ∧
    ∀ l, GridBest Y (gridHeight Y h) B c n m l → l = q := by
  refine ⟨⟨v,p,fun l u r => by linarith only [r.bound hr.corner,hv]⟩,?_⟩
  rintro l ⟨w,r,hw⟩
  exact (p.unique hr.corner hr.strict hv r
    (by linarith only [hw q v p,r.bound hr.corner,hv])).symm

theorem GridRegular.coupled {Y : GridWeights} {h : GridRow} (hr : GridRegular Y h)
    (k : ℤ) (n : ℕ) (m : ℤ) :
    let H := gridHeight Y h
    (∃! q, GridBest Y H gridOrigin 0 n m q) ∧
    (∃! l, GridBest Y H (gridAxes k) (h k) n m l) ∧
    ∀ q l, GridBest Y H gridOrigin 0 n m q → GridBest Y H (gridAxes k) (h k) n m l →
      q.takeWhile (insideGrid k) = l.takeWhile (insideGrid k) := by
  obtain ⟨q,p⟩ := hr.attained.walk n m
  obtain ⟨l,r,he⟩ := p.crop hr.corner rfl k
  have hq := hr.best p (add_zero _)
  have hl := hr.best r (sub_add_cancel _ _)
  refine ⟨⟨q,hq.1,hq.2⟩,⟨l,hl.1,hl.2⟩,?_⟩
  intro q' l' hq' hl'
  rw [hq.2 q' hq',hl.2 l' hl']
  exact he

/-- Lemma C.3. Both boundaries and the entire interior have their
independent product law. The geodesic comparison holds on a single
event for all boundary origins, endpoints and additive constants. -/
theorem quadrant_coupling {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) :
    (∀ k, MeasurePreserving (quadrantInput k) (gridInputLaw ρ) (regionLaw ρ)) ∧
    ∀ᵐ p ∂gridInputLaw ρ, ∀ h, gridDiff h = p.2 → ∀ (k : ℤ) (n : ℕ),
      let H := gridHeight p.1 h
      H 0 (k+n) - h k = ∑ i ∈ Finset.range n, (quadrantInput k p).2 i ∧
      H n k - h k = ∑ i ∈ Finset.range n, ((quadrantInput k p).1 i).1 ∧
      ∀ m > k, (∃! q, GridBest p.1 H gridOrigin 0 (n+1) m q) ∧
        (∃! l, GridBest p.1 H (gridAxes k) (h k) (n+1) m l) ∧
        ∀ q l, GridBest p.1 H gridOrigin 0 (n+1) m q →
          GridBest p.1 H (gridAxes k) (h k) (n+1) m l →
          q.takeWhile (insideGrid k) = l.takeWhile (insideGrid k) := by
  refine ⟨quadrant_input_law hp ht,?_⟩
  filter_upwards [grid_regular_ae hp ht] with p hr
  intro h he k n
  obtain ⟨hi,hj⟩ := quadrant_axes p k he (hr h he).attained.finite n
  exact ⟨hi,hj,fun m _ => (hr h he).coupled k (n+1) m⟩

end StationaryHorizon
