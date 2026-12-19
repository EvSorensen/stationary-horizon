import StationaryHorizon.Calibration

open Set Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

def leg (g : LandscapeField) (f : ℝ → ℝ) (s t : ℝ) :=
  landscapeValue g (f s) s (f t) t

/-- Equality in metric composition along the path at every triple.
The partition identity below follows by induction. -/
def GeodesicOn (g : LandscapeField) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧ ∀ ⦃s t u : ℝ⦄, s ∈ I → t ∈ I → u ∈ I → s < t → t < u →
    leg g f s t + leg g f t u = leg g f s u

def SemiGeodesic (g : LandscapeField) (p : SpaceTimePoint) (f : ℝ → ℝ) : Prop :=
  f p.2 = p.1 ∧ GeodesicOn g f (Ici p.2)

def DirectedRay (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) (f : ℝ → ℝ) : Prop :=
  SemiGeodesic g p f ∧ Tendsto (fun t => f t / t) atTop (𝓝 d)

def CalibratedRay (g : LandscapeField) (d : ℝ) (σ : BusemannSide)
    (p : SpaceTimePoint) (f : ℝ → ℝ) : Prop :=
  f p.2 = p.1 ∧ ∀ ⦃t u : ℝ⦄, p.2 ≤ t → t < u → Calibrated g d σ (f t,t) (f u,u)

variable {g : LandscapeField} {p : SpaceTimePoint} {f : ℝ → ℝ} {I : Set ℝ}
    {d s t u : ℝ} {σ : BusemannSide}

theorem GeodesicOn.mono (hf : GeodesicOn g f I) {J : Set ℝ} (hj : J ⊆ I) :
    GeodesicOn g f J :=
  ⟨hf.1.mono hj,fun _ _ _ hs ht hu => hf.2 (hj hs) (hj ht) (hj hu)⟩

theorem GeodesicOn.partition (hf : GeodesicOn g f I) (r : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i ≤ n+1, r i ∈ I) (hr : ∀ i ≤ n, r i < r (i+1)) :
    ∑ i ∈ Finset.range (n+1), leg g f (r i) (r (i+1)) = leg g f (r 0) (r (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i h => hi i (by omega)) (fun i h => hr i (by omega))]
    have h : ∀ m ≤ n, r 0 < r (m+1) := by
      intro m
      induction m with
      | zero => exact fun _ => hr _ (by omega)
      | succ m ih => exact fun hm => (ih (by omega)).trans (hr _ (by omega))
    exact hf.2 (hi _ (by omega)) (hi _ (by omega)) (hi _ le_rfl) (h n le_rfl) (hr _ le_rfl)

theorem CalibratedRay.from_start (hf : CalibratedRay g d σ p f) (ht : p.2 < t) :
    Calibrated g d σ p (f t,t) := by
  have hw := hf.2 le_rfl ht
  rwa [hf.1,Prod.eta] at hw

theorem CalibratedRay.weight (hf : CalibratedRay g d σ p f) (h : BusemannEvent g)
    (hs : p.2 ≤ s) (hst : s < t) (htu : t < u) :
    leg g f s t + leg g f t u = leg g f s u := by
  have h₁ := hf.2 hs hst
  have h₂ := hf.2 (hs.trans hst.le) htu
  have h₃ := hf.2 hs (hst.trans htu)
  exact ((congrArg₂ (· + ·) h₁ h₂).trans (h.add d σ (f s,s) (f t,t) (f u,u))).trans h₃.symm

end
end StationaryHorizon
