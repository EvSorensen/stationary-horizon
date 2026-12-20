module

public import StationaryHorizon.SheetOrder
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

open Filter Set PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

def HasSheetMax (L : C(ℝ × ℝ, ℝ)) (p : PinnedPath) : Prop :=
  ∀ x : ℝ, ∃ z : ℝ, ∀ w : ℝ, p w + L (w,x) ≤ p z + L (z,x)

variable {L : C(ℝ × ℝ, ℝ)} {p l r : PinnedPath}

theorem HasSheetMax.continuous (h : HasSheetMax L p) (hq : OrderedSheet L) :
    Continuous (sheetHeight L p) :=
  (sheet_regular hq (fun m => h (-(m:ℝ))) (fun m => h m)).1

noncomputable def HasSheetMax.evolve (h : HasSheetMax L p) (hq : OrderedSheet L) :
    C(ℝ, ℝ) :=
  (pinPath ⟨sheetHeight L p, h.continuous hq⟩).val

theorem HasSheetMax.evolve_apply (h : HasSheetMax L p) (hq : OrderedSheet L) (x : ℝ) :
    h.evolve hq x = sheetHeight L p x - sheetHeight L p 0 := rfl

/-- Ordered initial profiles with an attained supremum at each of two
bounding directions also have an attained supremum at the limiting profile.
The limit need not be a value taken by the original family. -/
theorem sheet_limit_between {u : Filter ℝ} [u.NeBot] {G : ℝ → PinnedPath}
    (hl : HasSheetMax L l) (hr : HasSheetMax L r)
    (he : ∀ᶠ i in u, (∀ v w : ℝ, v ≤ w → l w - l v ≤ G i w - G i v) ∧
      (∀ v w : ℝ, v ≤ w → G i w - G i v ≤ r w - r v))
    (ht : Tendsto (fun i => (G i).val) u (𝓝 p.val)) :
    HasSheetMax L p ∧ ∀ x, Tendsto (fun i => sheetHeight L (G i) x) u
      (𝓝 (sheetHeight L p x)) := by
  have hi (v w : ℝ) : Tendsto (fun i => G i w - G i v) u (𝓝 (p w - p v)) :=
    (((continuous_eval_const w).tendsto _).comp ht).sub
      (((continuous_eval_const v).tendsto _).comp ht)
  have h₁ (v w : ℝ) (h : v ≤ w) : l w - l v ≤ p w - p v :=
    ge_of_tendsto (hi v w) (he.mono fun _ h' => h'.1 v w h)
  have h₂ (v w : ℝ) (h : v ≤ w) : p w - p v ≤ r w - r v :=
    le_of_tendsto (hi v w) (he.mono fun _ h' => h'.2 v w h)
  constructor
  · intro x
    obtain ⟨a, ha⟩ := hl x
    obtain ⟨b, hb⟩ := hr x
    obtain ⟨z, _, hz⟩ := sheet_between h₁ h₂ ha hb
    exact ⟨z, hz⟩
  · intro x
    obtain ⟨a, ha⟩ := hl x
    obtain ⟨b, hb⟩ := hr x
    exact sheetHeight_tendsto ha hb h₁ h₂ he ht

variable {G : ℝ → PinnedPath}

structure OrderedFamily (L : C(ℝ × ℝ, ℝ)) (G : ℝ → PinnedPath) : Prop where
  kernel : OrderedSheet L
  mono : ∀ i j : ℝ, i ≤ j → ∀ v w : ℝ, v ≤ w → G i w - G i v ≤ G j w - G j v
  lower : ∀ m : ℕ, HasSheetMax L (G (-(m:ℝ)))
  upper : ∀ m : ℕ, HasSheetMax L (G m)

namespace OrderedFamily

variable (h : OrderedFamily L G)
include h

theorem attained (t : ℝ) : HasSheetMax L (G t) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  intro x
  obtain ⟨a, ha⟩ := h.lower m x
  obtain ⟨b, hb⟩ := h.upper m x
  obtain ⟨z, _, hz⟩ := sheet_between (h.mono _ _ (abs_le.mp hm.le).1)
    (h.mono _ _ (abs_le.mp hm.le).2) ha hb
  exact ⟨z, hz⟩

noncomputable def output (t : ℝ) := (h.attained t).evolve h.kernel

theorem output_mono {i j : ℝ} (hij : i ≤ j) (x y : ℝ) (hxy : x ≤ y) :
    h.output i y - h.output i x ≤ h.output j y - h.output j x := by
  have he (w : PinnedPath) (hw : w ∈ ({G i, G j} : Set PinnedPath)) : HasSheetMax L w := by
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact h.attained i
    · rw [mem_singleton_iff.mp hw]
      exact h.attained j
  simp only [output, HasSheetMax.evolve_apply, sub_sub_sub_cancel_right]
  exact sheet_increment_order h.kernel (h.mono i j hij)
    (fun w hw => he w hw x) (fun w hw => he w hw y) hxy

theorem output_limit {t : ℝ} {u : Filter ℝ} [u.NeBot] (hu : u ≤ 𝓝 t)
    (ht : Tendsto (fun i => (G i).val) u (𝓝 p.val)) :
    HasSheetMax L p ∧ ∀ x, Tendsto (fun i => h.output i x) u
      (𝓝 (sheetHeight L p x - sheetHeight L p 0)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  have he : ∀ᶠ i in u, i ∈ Icc (-(m:ℝ)) (m:ℝ) :=
    hu (Icc_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2)
  obtain ⟨hp, hx⟩ := sheet_limit_between (h.lower m) (h.upper m)
    (G := G) (he.mono fun i hi => ⟨h.mono _ _ hi.1, h.mono _ _ hi.2⟩) ht
  exact ⟨hp, fun x => (hx x).sub (hx 0)⟩

end OrderedFamily
end StationaryHorizon
