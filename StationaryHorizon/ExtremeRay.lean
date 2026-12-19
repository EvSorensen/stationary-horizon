import StationaryHorizon.MaxesBound
import StationaryHorizon.LandscapeSlab

open Set

namespace StationaryHorizon

noncomputable section

/-- The first argument is at least as far toward the chosen side
as the second. The side for maximizers is independent of the sign
in the direction parameter. -/
def Farther : BusemannSide → ℝ → ℝ → Prop
  | .left, x, y => x ≤ y
  | .right, x, y => y ≤ x

def Extreme (S : BusemannSide) (A : Set ℝ) (x : ℝ) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, Farther S x y

def edgePoint (S : BusemannSide) (A : Set ℝ) : ℝ :=
  match S with
  | .left => sInf A
  | .right => sSup A

def signedRay (g : LandscapeField) (d : ℝ) (σ S : BusemannSide) (p : SpaceTimePoint) (t : ℝ) :=
  if p.2 < t then edgePoint S (signedMaxes g d σ p t) else p.1

variable {g : LandscapeField} {d x y t : ℝ} {σ S : BusemannSide} {p : SpaceTimePoint} {A : Set ℝ}

theorem Farther.refl (S : BusemannSide) (x : ℝ) : Farther S x x := by
  cases S <;> exact le_rfl

theorem Farther.antisymm (h : Farther S x y) (h' : Farther S y x) : x = y := by
  cases S with
  | left => exact le_antisymm h h'
  | right => exact le_antisymm h' h

theorem Extreme.unique (h : Extreme S A x) (h' : Extreme S A y) : x = y :=
  (h.2 _ h'.1).antisymm (h'.2 _ h.1)

theorem signedRay_start (g : LandscapeField) (d : ℝ) (σ S : BusemannSide) (p : SpaceTimePoint) :
    signedRay g d σ S p p.2 = p.1 := by simp [signedRay]

theorem BusemannEvent.extreme (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hp : p.2 < t) :
    Extreme S (signedMaxes g d σ p t) (signedRay g d σ S p t) := by
  have hl : Continuous (fun z => landscapeValue g p.1 p.2 z t) :=
    (landscape_slice_continuous g p.2).comp_continuous
      (show Continuous (fun z : ℝ => ((t,z),p.1)) by fun_prop) (fun _ => hp)
  have hw : Continuous (fun z => busemann (landscapeValue g) d σ (z,t) (0,t)) :=
    by simpa only [Function.comp_def] using (h.continuous d σ).comp
        (show Continuous (fun z : ℝ => ((z,t),(0,t))) by fun_prop)
  obtain ⟨⟨l,hl'⟩,⟨r,hr⟩⟩ := extremal_maximizers (hl.add hw) (h.score_tails d σ hp (0,t))
  change IsLeast (signedMaxes g d σ p t) l at hl'
  change IsGreatest (signedMaxes g d σ p t) r at hr
  simp only [signedRay,hp,↓reduceIte]
  cases S with
  | left =>
    rw [edgePoint,hl'.csInf_eq]
    exact ⟨hl'.1,fun _ hy => hl'.2 hy⟩
  | right =>
    rw [edgePoint,hr.csSup_eq]
    exact ⟨hr.1,fun _ hy => hr.2 hy⟩

theorem BusemannEvent.ray_weight (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hp : p.2 < t) :
    Calibrated g d σ p (signedRay g d σ S p t,t) :=
  (h.maxes_iff hp).mp (h.extreme d σ S hp).1

end
end StationaryHorizon
