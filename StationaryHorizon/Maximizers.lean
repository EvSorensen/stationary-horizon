import PathLaws.Frozen.KH.Queues.IncrementLe
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Appendix A. For the comparison results we only need extremality.
The domain in the convergence lemma can be any topological space, e.g. a subtype. -/

open Filter PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

def maximizers {X : Type*} (f : X → ℝ) : Set X := {x | ∀ y, f y ≤ f x}

variable {f g : ℝ → ℝ}

/-- The two extremal choices in A.1 exist under the stated tail condition. -/
theorem extremal_maximizers (hf : Continuous f) (h : Tendsto f (cocompact ℝ) atBot) :
    (∃ a, IsLeast (maximizers f) a) ∧ (∃ b, IsGreatest (maximizers f) b) := by
  obtain ⟨x, hx⟩ := hf.exists_forall_ge h
  have he : maximizers f = {z | f x ≤ f z} :=
    Set.ext fun z => ⟨fun hz => hz x, fun hz y => (hx y).trans hz⟩
  have hc : IsCompact (maximizers f) := by
    rw [he]
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (h.eventually (eventually_lt_atBot (f x)))
    apply hK.of_isClosed_subset (isClosed_le continuous_const hf)
    exact fun z hz => Classical.byContradiction fun hn => (not_lt.mpr (show f x ≤ f z from hz)) (hsub hn)
  exact ⟨hc.exists_isLeast ⟨x, hx⟩, hc.exists_isGreatest ⟨x, hx⟩⟩

/-- If maximizers cross, both points maximize both functions. -/
theorem crossed_maximizers (h : increment_le f g) {x y : ℝ}
    (hx : x ∈ maximizers f) (hy : y ∈ maximizers g) (hlt : y < x) :
    y ∈ maximizers f ∧ x ∈ maximizers g := by
  have hdiff : f x - f y ≤ g x - g y := h y x hlt
  exact ⟨fun z => (hx z).trans (by linarith [hy x]),
         fun z => (hy z).trans (by linarith [hx y])⟩

/-- Lemma A.1. Compare both endpoints of the sets of maximizers. -/
theorem maximizer_order (h : increment_le f g) {a b c d : ℝ}
    (ha : IsLeast (maximizers f) a) (hb : IsGreatest (maximizers f) b)
    (hc : IsLeast (maximizers g) c) (hd : IsGreatest (maximizers g) d) :
    a ≤ c ∧ b ≤ d := by
  constructor
  · by_contra! hlt
    exact hlt.not_ge (ha.2 (crossed_maximizers h ha.1 hc.1 hlt).1)
  · by_contra! hlt
    exact hlt.not_ge (hd.2 (crossed_maximizers h hb.1 hd.1 hlt).2)

/-- Lemma A.2, including degenerate intervals. -/
theorem increment_gap (h : increment_le f g) {a x y b : ℝ}
    (ha : a ≤ x) (hx : x ≤ y) (hy : y ≤ b) :
    0 ≤ increment g x y - increment f x y ∧
    increment g x y - increment f x y ≤ increment g a b - increment f a b := by
  have gap : ∀ u v, u ≤ v → f v - f u ≤ g v - g u := by
    intro u v huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · exact h u v hlt
  unfold increment
  constructor <;> linarith [gap a x ha, gap x y hx, gap y b hy]

/-- Lemma A.3. The limit of any convergent selection is a maximizer. -/
theorem limit_maximizer {X : Type*} [TopologicalSpace X] {F : ℕ → X → ℝ}
    {u : ℕ → X} {c : X} {p : X → ℝ} (hc : ∀ n, Continuous (F n))
    (h : TendstoUniformly F p atTop) (hu : Tendsto u atTop (𝓝 c))
    (hm : ∀ n, u n ∈ maximizers (F n)) : c ∈ maximizers p := by
  have hp := h.continuous (Eventually.of_forall hc).frequently
  exact fun x => le_of_tendsto_of_tendsto (h.tendsto_at x)
    (h.tendsto_comp hp.continuousAt hu) (Eventually.of_forall fun n => hm n x)

end StationaryHorizon


