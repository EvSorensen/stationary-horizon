import StationaryHorizon.GridProject

open MeasureTheory ProbabilityTheory Set

namespace StationaryHorizon

noncomputable section

def gridExit (Y : GridWeights) (h : GridRow) (n : ℕ) (m : ℤ) :=
  sSup {j | GridWinner Y h n m j}

theorem GridAttained.exit_greatest {Y : GridWeights} {h : GridRow}
    (ha : GridAttained Y h) (n : ℕ) (m : ℤ) :
    IsGreatest {j | GridWinner Y h n m j} (gridExit Y h n m) := by
  have hb : BddAbove {j | GridWinner Y h n m j} := ⟨m,fun _ hj => GridWinner.left hj⟩
  exact ⟨Int.csSup_mem (ha.winner n m) hb,fun _ hj => le_csSup hb hj⟩

def lineExit (p : GridInput) := gridExit p.1 (gridPrimitive p.2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → GridInput} {z : ℝ}

/-- For any fixed boundary cut, count winners from either side. -/
def lineSide (X : Ω → GridInput) (n : ℕ) (m k : ℤ) (v : Bool) :=
  {x | ∃ h j, gridDiff h = (X x).2 ∧ GridWinner (X x).1 h n m j ∧ decide (j ≤ k) = v}

theorem line_side_bound (hz : 0 < z) (ht : z < 1)
    (hl : MeasurePreserving X P (gridInputLaw z)) {n : ℕ} (hn : 0 < n)
    {m k : ℤ} (hm : k ≤ m) (v : Bool) :
    P.real (lineSide X n m k v) ≤
      (regionLaw z).real {p | quadExit p v n (m-k).toNat} := by
  apply grid_projection_bound hz ht hl k n (m-k).toNat (by omega) v
  intro x hx
  rw [show k + (↑(m-k).toNat : ℤ) = m by omega]
  exact hx

theorem line_two_sides (hz : 0 < z) (ht : z < 1) (hl : MeasurePreserving X P (gridInputLaw z))
    {n : ℕ} (hn : 0 < n) {m k : ℤ} (h₀ : 0 ≤ k) (hm : k ≤ m) {R : ℝ} (hk : (k:ℝ) < R) :
    P.real {x | R ≤ |(lineExit (X x) n m : ℝ)|} ≤
      (regionLaw z).real {p | quadExit p false n (m-k).toNat} +
      (regionLaw z).real {p | quadExit p true n (m+k).toNat} := by
  have hu := line_side_bound hz ht hl hn hm false
  have hv := line_side_bound hz ht hl hn (show -k ≤ m by omega) true
  rw [sub_neg_eq_add] at hv
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu hv))
  rw [measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hl.quasiMeasurePreserving.ae (grid_regular_ae hz ht)] with x hr
  let j := lineExit (X x) n m
  have he : gridDiff (gridPrimitive (X x).2) = (X x).2 := grid_primitive_diff _
  have hj : GridWinner (X x).1 (gridPrimitive (X x).2) n m j :=
    ((hr _ he).attained.exit_greatest n m).1
  intro hx
  change R ≤ |(j:ℝ)| at hx
  rcases le_abs.mp hx with h|h
  · have h' : k < j := by exact_mod_cast hk.trans_le h
    exact .inl ⟨_,j,he,hj,decide_eq_false (not_le.mpr h')⟩
  · have h' : j ≤ -k := by exact_mod_cast (show (j:ℝ) ≤ -(k:ℝ) by linarith)
    exact .inr ⟨_,j,he,hj,decide_eq_true h'⟩

end

end StationaryHorizon
