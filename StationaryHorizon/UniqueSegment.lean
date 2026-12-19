import StationaryHorizon.Stitch

open Set

namespace StationaryHorizon

structure UniqueSegment (g : LandscapeField) (p q : SpaceTimePoint) (f : ℝ → ℝ) : Prop
    extends Segment g p q f where
  unique : ∀ k, Segment g p q k → EqOn k f (Icc p.2 q.2)

variable {g : LandscapeField} {p q r v : SpaceTimePoint} {f k : ℝ → ℝ} {a b : ℝ}

/-- A competing segment between two points of a unique geodesic could
be inserted into the full path without changing its weight. -/
theorem UniqueSegment.inside (hf : UniqueSegment g p q f) (h : BusemannEvent g)
    (ha : p.2 ≤ a) (hab : a ≤ b) (hb : b ≤ q.2)
    (hk : GeodesicOn g k (Icc a b)) (ea : k a = f a) (eb : k b = f b) :
    EqOn k f (Icc a b) := by
  let w := fun t => if t ∈ Icc a b then k t else f t
  have mid : EqOn w k (Icc a b) := fun t ht => ite_eq_left ht
  have l : EqOn w f (Icc p.2 a) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hlt
    · exact (mid (left_mem_Icc.mpr hab)).trans ea
    exact ite_eq_right fun hu => hlt.not_ge hu.1
  have r : EqOn w f (Icc b q.2) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hlt
    · exact (mid (right_mem_Icc.mpr hab)).trans eb
    exact ite_eq_right fun hu => hlt.not_ge hu.2
  have ep := l (left_mem_Icc.mpr ha)
  have eq := r (right_mem_Icc.mpr hb)
  have e₁ := l (right_mem_Icc.mpr ha)
  have e₂ := r (left_mem_Icc.mpr hb)
  have hl := (hf.path.mono (Icc_subset_Icc le_rfl (hab.trans hb))).congr l
  have hr := (hf.path.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).congr r
  have hp := left_mem_Icc.mpr hf.lt.le
  have hq := right_mem_Icc.mpr hf.lt.le
  have hu : b ∈ Icc p.2 q.2 := ⟨ha.trans hab,hb⟩
  have h₁ : GeodesicOn g w (Icc p.2 b) := by
    apply hl.stitch (hk.congr mid) h ha hab
    intro h₁ h₂
    simp only [leg,ep,e₁,e₂]
    exact hf.path.2 hp ⟨ha,hab.trans hb⟩ hu h₁ h₂
  have h₂ : GeodesicOn g w (Icc p.2 q.2) := by
    apply h₁.stitch hr h (ha.trans hab) hb
    intro h₁ h₂
    simp only [leg,ep,e₂,eq]
    exact hf.path.2 hp hu hq h₁ h₂
  have he := hf.unique w ⟨hf.lt,ep.trans hf.start,eq.trans hf.finish,h₂⟩
  exact fun _ ht => (mid ht).symm.trans (he (Icc_subset_Icc ha hb ht))

def overlap (p q : SpaceTimePoint) (f : ℝ → ℝ) (r v : SpaceTimePoint) (k : ℝ → ℝ) :=
  {t | t ∈ Icc p.2 q.2 ∧ t ∈ Icc r.2 v.2 ∧ f t = k t}

theorem UniqueSegment.interval (hf : UniqueSegment g p q f) (hk : Segment g r v k)
    (h : BusemannEvent g) : OrdConnected (overlap p q f r v k) := by
  constructor
  intro a ha b hb t ht
  have hl := Icc_subset_Icc ha.1.1 hb.1.2
  have hr := Icc_subset_Icc ha.2.1.1 hb.2.1.2
  exact ⟨hl ht,hr ht,(hf.inside h ha.1.1 (ht.1.trans ht.2) hb.1.2
    (hk.path.mono hr) ha.2.2.symm hb.2.2.symm ht).symm⟩

theorem overlap_comm (p q : SpaceTimePoint) (f : ℝ → ℝ) (r v : SpaceTimePoint) (k : ℝ → ℝ) :
    overlap p q f r v k = overlap r v k p q f := by
  ext t
  simp only [overlap,mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

end StationaryHorizon
