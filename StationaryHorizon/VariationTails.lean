import StationaryHorizon.SplitVariation

open Set Filter

namespace StationaryHorizon

/-- Every strict increase of a monotone function contains a point of
local variation in its closed interval, even without continuity. -/
theorem variation_between {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : f a < f b) :
    ∃ x ∈ Icc a b, x ∈ VariationSet f := by
  let A := {x | f x ≤ f a}
  have ha : a ∈ A := le_refl (f a)
  have hb : ∀ x ∈ A, x ≤ b := fun x hx => le_of_not_gt fun h =>
    hab.not_ge ((hf h.le).trans hx)
  have hu : BddAbove A := ⟨b,hb⟩
  refine ⟨sSup A,⟨le_csSup hu ha,csSup_le ⟨a,ha⟩ hb⟩,?_⟩
  intro ε he
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (sub_lt_self (sSup A) he)
  exact ((hf hy'.le).trans (show f y ≤ f a from hy)).trans_lt
    (lt_of_not_ge (fun h => (lt_add_of_pos_right (sSup A) he).not_ge (le_csSup hu h)))

theorem variation_tails {f : ℝ → ℝ} (hf : Monotone f)
    (hp : Tendsto f atTop atTop) (hn : Tendsto f atBot atBot) (x : ℝ) :
    (∃ a ∈ VariationSet f, a < x) ∧ (∃ b ∈ VariationSet f, x < b) := by
  obtain ⟨y,hy⟩ := (hn.eventually (eventually_lt_atBot (f (x-1)))).exists
  obtain ⟨z,hz⟩ := (hp.eventually (eventually_gt_atTop (f (x+1)))).exists
  obtain ⟨a,ha,ha'⟩ := variation_between hf hy
  obtain ⟨b,hb,hb'⟩ := variation_between hf hz
  exact ⟨⟨a,ha',ha.2.trans_lt (sub_lt_self _ one_pos)⟩,⟨b,hb',(lt_add_one _).trans_le hb.1⟩⟩

end StationaryHorizon
