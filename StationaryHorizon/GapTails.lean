import StationaryHorizon.JumpGain

open PathLaws PathLaws.DL.Draft PathLaws.Queues MeasureTheory Filter Set
open scoped ENNReal Topology

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

theorem unit_increase {f : ℝ → ℝ} (hf : Monotone f) (hne : ∃ x, f x ≠ f 0) :
    ∃ j : ℤ, f j < f ((j:ℝ)+1) := by
  by_contra! hn
  have he (n : ℕ) : f (-(n:ℝ)) = f 0 ∧ f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl := hn (-((n:ℤ)+1))
      have hr := hn n
      push_cast at hl hr ⊢
      rw [show -((n:ℝ)+1)+1 = -n by ring] at hl
      exact ⟨(le_antisymm (hf (by linarith : -((n:ℝ)+1) ≤ -n)) hl).trans ih.1,
        (le_antisymm hr (hf (by linarith : (n:ℝ) ≤ n+1))).trans ih.2⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  obtain ⟨hl,hr⟩ := abs_le.mp hn.le
  exact hx (le_antisymm ((hf hr).trans_eq (he n).2) ((he n).1.symm.trans_le (hf hl)))

def DivergentGap (g : LandscapeField) (t d : ℝ) : Prop :=
  Tendsto (directionGap g t d) atTop atTop ∧ Tendsto (directionGap g t d) atBot atBot

/-- Simultaneously in direction at a fixed time. If the signed profiles
ever differ, their gap diverges at both ends. -/
theorem horizontal_gap_tails (hp : IsDirectedLandscapeLaw P) (t : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ d, (∃ x, directionGap g t d x ≠ directionGap g t d 0) →
      DivergentGap g t d := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp t
  have pos (n : ℕ) : -(n:ℝ)-1 < (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have right (j : ℤ) (n : ℕ) := hH.trim hm hd (Nat.cast_nonneg n) (pos n)
    (fun _ => j) (fun m => (j:ℝ)+m) (fun _ => (j:ℝ)+1) (fun m => (j:ℝ)+1+m)
    (fun _ => by ring) (fun _ => by ring) (fun _ => by linarith)
    (fun _ => by push_cast; linarith)
  have left (j : ℤ) (n : ℕ) := hH.trim hm hd (Nat.cast_nonneg n) (pos n)
    (fun m => (j:ℝ)+1-m) (fun _ => (j:ℝ)+1) (fun m => (j:ℝ)-m) (fun _ => j)
    (fun _ => by ring) (fun _ => by ring) (fun _ => by push_cast; linarith)
    (fun _ => by linarith)
  filter_upwards [busemann_event hp,he,hH.order hd,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (right j)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (left j))] with g h hv ho hr hl
  intro d hd'
  let f := directionGap g t d
  have hf : Monotone f := h.gap_mono t d
  obtain ⟨j,hj⟩ := unit_increase hf hd'
  have hδ := sub_pos.mpr hj
  constructor
  · apply tendsto_atTop.mpr
    intro B
    by_cases hb : ∃ x, B ≤ f x
    · obtain ⟨x,hx⟩ := hb
      exact (eventually_ge_atTop x).mono fun y hy => hx.trans (hf hy)
    push Not at hb
    obtain ⟨n,hn⟩ := exists_nat_gt (max |d| (B-f j))
    obtain ⟨hdn,hBn⟩ := max_lt_iff.mp hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hdn
    exfalso
    apply hr j n _ hδ
    intro m
    refine HorizontalVersion.gain (G := G) hv h ho (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith)
      (Nat.cast_nonneg n) (by linarith : -(n:ℝ)-1 < d) (by linarith) hδ.le ?_ ?_
    · dsimp [f]
      push_cast
      rw [show (j:ℝ)+((m:ℝ)+1) = j+1+m by ring]
      linarith
    · dsimp [f] at hb hBn
      linarith only [hb ((j:ℝ)+↑(m+1 : ℕ)),hBn]
  · apply tendsto_atBot.mpr
    intro B
    by_cases hb : ∃ x, f x ≤ B
    · obtain ⟨x,hx⟩ := hb
      exact (eventually_le_atBot x).mono fun y hy => (hf hy).trans hx
    push Not at hb
    obtain ⟨n,hn⟩ := exists_nat_gt (max |d| (f ((j:ℝ)+1)-B))
    obtain ⟨hdn,hBn⟩ := max_lt_iff.mp hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hdn
    exfalso
    apply hl j n _ hδ
    intro m
    refine HorizontalVersion.gain (G := G) hv h ho (by push_cast; linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
      (Nat.cast_nonneg n) (by linarith : -(n:ℝ)-1 < d) (by linarith) hδ.le ?_ ?_
    · dsimp [f]
      push_cast
      rw [show (j:ℝ)+1-((m:ℝ)+1) = j-m by ring]
      linarith
    · dsimp [f] at hb hBn
      linarith only [hb ((j:ℝ)+1-↑(m+1 : ℕ)),hBn]

end StationaryHorizon
