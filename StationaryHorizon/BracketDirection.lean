import StationaryHorizon.RayStick
import StationaryHorizon.DirectionLimits

open Set Filter MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

structure EscapeEvent (g : LandscapeField) : Prop extends RayEvent g where
  limits : ∀ p : SpaceTimePoint, ∀ t : ℝ, p.2 < t → ∀ σ S,
      Tendsto (fun d => signedRay g d σ S p t) atTop atTop ∧
      Tendsto (fun d => signedRay g d σ S p t) atBot atBot

theorem escape_event {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, EscapeEvent g := by
  filter_upwards [ray_event hp,all_direction_limits hp] with g h hw
  exact ⟨h,hw⟩

variable {g : LandscapeField} {p : SpaceTimePoint} {u : ℝ}

/-- A one-sided step in the direction parameter brackets the target.
The choice of open or closed lower set handles the two extreme paths. -/
theorem EscapeEvent.cut (h : EscapeEvent g) (S : BusemannSide) (hp : p.2 < u)
    (y : ℝ) (P : ℝ → Prop) (hl : ∀ a < y, P a) (hr : ∀ a > y, ¬ P a)
    (hm : ∀ {a b : ℝ}, a ≤ b → P b → P a) :
    ∃! d : ℝ, P (signedRay g d .left S p u) ∧ ¬ P (signedRay g d .right S p u) := by
  let A := {d | P (signedRay g d .right S p u)}
  obtain ⟨ht,hb⟩ := h.limits p u hp .right S
  obtain ⟨a,ha⟩ := (hb.eventually (eventually_lt_atBot y)).exists
  have hn : A.Nonempty := ⟨a,hl _ ha⟩
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop y))
  have hA : BddAbove A := ⟨b,fun c hc => le_of_not_ge fun he => hr _ (hb' c he) hc⟩
  let d := sSup A
  obtain ⟨ε,he,hw⟩ := h.ray_stick d (show 0 ≤ ‖p‖ + |u| by positivity)
  have heq (σ : BusemannSide) (e : ℝ) (he' : e ∈ σ.interval d ε) :
      signedRay g e .right S p u = signedRay g d σ S p u :=
    hw σ e he' .right S p u (inBox_iff.mpr (le_add_of_nonneg_right (abs_nonneg u)))
      (le_add_of_nonneg_left (norm_nonneg p))
  have h₁ : P (signedRay g d .left S p u) := by
    obtain ⟨e,h₁,h₂⟩ := exists_between (sub_lt_self d he)
    obtain ⟨z,hz,hez⟩ := exists_lt_of_lt_csSup hn h₂
    rw [← heq .left e ⟨h₁,h₂⟩]
    exact hm (h.ray_order S hp (.inl hez)) hz
  have h₂ : ¬ P (signedRay g d .right S p u) := by
    obtain ⟨e,h₁,h₂⟩ := exists_between (lt_add_of_pos_right d he)
    rw [← heq .right e ⟨h₁,h₂⟩]
    exact fun hz => h₁.not_ge (le_csSup hA hz)
  refine ⟨d,⟨h₁,h₂⟩,?_⟩
  rintro e ⟨he₁,he₂⟩
  exact le_antisymm (le_of_not_gt fun hde => h₂ (hm (h.ray_order S hp (.inl hde)) he₁))
    (le_of_not_gt fun hed => he₂ (hm (h.ray_order S hp (.inl hed)) h₁))

def Brackets (S : BusemannSide) (x y z : ℝ) :=
  match S with
  | .left => x ≤ y ∧ y < z
  | .right => x < y ∧ y ≤ z

theorem EscapeEvent.bracket_direction (h : EscapeEvent g) (S : BusemannSide)
    (hp : p.2 < u) (y : ℝ) :
    ∃! d : ℝ, Brackets S (signedRay g d .left S p u) y (signedRay g d .right S p u) := by
  cases S with
  | left =>
    simpa only [Brackets,not_le] using h.cut .left hp y (· ≤ y)
      (fun _ h => h.le) (fun _ h => h.not_ge) (fun h₁ h₂ => h₁.trans h₂)
  | right =>
    simpa only [Brackets,not_lt] using h.cut .right hp y (· < y)
      (fun _ h => h) (fun _ h => h.le.not_gt) (fun h₁ h₂ => h₁.trans_lt h₂)

end StationaryHorizon
