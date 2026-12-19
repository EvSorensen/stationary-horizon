import StationaryHorizon.OppositeSigns

open Set Filter

namespace StationaryHorizon

/-- Paths are compared only on their actual domains. -/
def UniqueDirection (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) :=
  ∃ f, DirectedRay g p d f ∧ ∀ k, DirectedRay g p d k → EqOn k f (Ici p.2)

def AllCoalesce (g : LandscapeField) (d : ℝ) :=
  ∀ p q f k, DirectedRay g p d f → DirectedRay g q d k → f =ᶠ[atTop] k

variable {g : LandscapeField} {p : SpaceTimePoint} {d : ℝ}

theorem OrderedEvent.regular_unique (h : OrderedEvent g) (hd : ¬ Exceptional (landscapeValue g) d)
    (hp : NoFork g p) : UniqueDirection g p d := by
  refine ⟨signedRay g d .right .left p,(h.signed_geodesic d .right .left p).1,?_⟩
  intro k hk t ht
  rcases (show p.2 ≤ t from ht).eq_or_lt with rfl|ht
  · rw [signedRay_start]
    exact hk.1.1
  exact hp.unique h.toBusemannEvent ht
    ((hk.calibrated h.toBusemannEvent hd .right).from_start ht) (h.ray_weight d .right .left ht)

theorem OrderedEvent.regular_all (h : OrderedEvent g)
    (hd : ¬ Exceptional (landscapeValue g) d) : AllCoalesce g d := by
  intro p q f k hf hk
  obtain ⟨T,_,_,he⟩ := h.coalescence (hf.calibrated h.toBusemannEvent hd .right)
    (hk.calibrated h.toBusemannEvent hd .right)
  exact (eventually_ge_atTop T).mono fun _ ht => he ht

theorem OrderedEvent.regular_of_unique (h : OrderedEvent g)
    (hu : UniqueDirection g p d) : ¬ Exceptional (landscapeValue g) d := by
  obtain ⟨f,_,hf⟩ := hu
  have hl := h.signed_calibrated d .left .left p
  have hr := h.signed_calibrated d .right .right p
  apply h.regular_of_meetings hl hr
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop p.2] with t ht
  exact (hf _ (hl.directed h.toRayEvent) ht).trans (hf _ (hr.directed h.toRayEvent) ht).symm

theorem OrderedEvent.regular_iff_one_extreme (h : OrderedEvent g) (d : ℝ) (S : BusemannSide) :
    ¬ Exceptional (landscapeValue g) d ↔
      ∃ p, signedRay g d .left S p = signedRay g d .right S p := by
  refine ⟨fun hd => ⟨(0,0),regular_signedRay hd _ S⟩,?_⟩
  rintro ⟨p,he⟩
  apply h.regular_of_meetings (h.signed_calibrated d .left S p) (h.signed_calibrated d .right S p)
  exact (Eventually.of_forall fun t => congrFun he t).frequently

/-- The seven equivalent conditions of Theorem 7.3 and the conclusion
about all geodesics, including those without an extremality assumption. -/
theorem OrderedEvent.classification (h : OrderedEvent g) (d : ℝ) :
    let R := ¬ Exceptional (landscapeValue g) d
    (R ↔ ∀ p S, signedRay g d .left S p = signedRay g d .right S p) ∧
    (R ↔ AllCoalesce g d) ∧
    (R ↔ ∀ p, NoFork g p → UniqueDirection g p d) ∧
    (R ↔ ∃ p, UniqueDirection g p d) ∧
    (R ↔ ∃ p, signedRay g d .left .left p = signedRay g d .right .left p) ∧
    (R ↔ ∃ p, signedRay g d .left .right p = signedRay g d .right .right p) ∧
    (R → ∀ p f, DirectedRay g p d f → ∀ σ, CalibratedRay g d σ p f) := by
  intro R
  have hn := h.rational 0 0
  refine ⟨⟨fun hd => regular_signedRay hd,fun ha =>
    (h.regular_iff_one_extreme d .left).mpr ⟨(0,0),ha _ _⟩⟩,⟨h.regular_all,?_⟩,
    ⟨fun hd _ hp => h.regular_unique hd hp,fun ha => h.regular_of_unique (ha _ hn)⟩,
    ⟨fun hd => ⟨_,h.regular_unique hd hn⟩,fun ⟨_,hu⟩ => h.regular_of_unique hu⟩,
    h.regular_iff_one_extreme d .left,h.regular_iff_one_extreme d .right,
    fun hd _ _ hf => hf.calibrated h.toBusemannEvent hd⟩
  intro ha
  have hl := h.signed_calibrated d .left .left (0,0)
  have hr := h.signed_calibrated d .right .left (0,0)
  exact h.regular_of_meetings hl hr
    (ha _ _ _ _ (hl.directed h.toRayEvent) (hr.directed h.toRayEvent)).frequently

end StationaryHorizon
