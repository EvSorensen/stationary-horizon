import StationaryHorizon.RowExcursion
import PathLaws.LastPassage.FiniteGreatestCut
import PathLaws.LastPassage.FiniteCompositionMonotonicity

open Set PathLaws.DL

namespace StationaryHorizon

noncomputable section

abbrev RowEnvironment := ℤ → C(ℝ, ℝ)

/-- Use increasing time indices, so DOV's row labels have the opposite sign. -/
def blockRows (W : RowEnvironment) (i : ℤ) (n : ℕ) : RowProfiles n :=
  fun k => W (-i - k.val)

def rowLPP (W : RowEnvironment) : RowField := fun i x j y =>
  if h : x ≤ y then lastPassage (blockRows W i (j-i).toNat) ⟨(x,y),h⟩ else 0

variable (W : RowEnvironment) {i j k : ℤ} {x y z : ℝ}

theorem rowLPP_eq {n : ℕ} (hxy : x ≤ y) (hn : (j-i).toNat = n) :
    rowLPP W i x j y = lastPassage (blockRows W i n) ⟨(x,y),hxy⟩ := by
  unfold rowLPP
  rw [dite_eq_left hxy, hn]

theorem rowLPP_single (i : ℤ) (hxy : x ≤ y) :
    rowLPP W i x i y = W (-i) y - W (-i) x := by
  rw [rowLPP_eq W hxy (show (i-i).toNat = 0 by omega)]
  let f := blockRows W i 0
  let xy : TimeInterval := ⟨(x,y),hxy⟩
  obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
  rw [← ht]
  have hs : pathLength f xy t = f 0 xy.val.2 - f 0 xy.val.1 := by
    simp [pathLength, PathLaws.Simplex.withEndpoints]
    exact congrArg (f 0) (Fin.snoc_last (α := fun _ => ℝ) (p := t.val) (x := xy.val.2))
  rw [hs]
  simp [f, xy, blockRows]

private theorem adjacent_block (i : ℤ) (d : ℕ) :
    adjacentRowSuffix (a := 0) (b := d) (blockRows W i (0+d+1)) =
      blockRows W (i+1) d := by
  funext r
  unfold adjacentRowSuffix blockRows
  congr 1
  simp
  omega

theorem rowLPP_composition : RowComposition (rowLPP W) := by
  constructor
  · intro i x
    rw [rowLPP_single W i le_rfl, sub_self]
  · intro i x z y hx hy
    rw [rowLPP_single W i hx, rowLPP_single W i hy, rowLPP_single W i (hx.trans hy)]
    ring
  · intro i j x z y hij hx hy
    let d := (j-(i+1)).toNat
    let f := blockRows W i (0+d+1)
    let xy : TimeInterval := ⟨(x,y),hx.trans hy⟩
    let w : Icc xy.val.1 xy.val.2 := ⟨z,hx,hy⟩
    have h := (adjacent_row_le_common_row 0 d f xy w).trans
      (lastPassage_common_row_le 0 (d+1) f xy w)
    unfold f at h
    rw [adjacent_block] at h
    rw [rowLPP_eq W hx (show (i-i).toNat = 0 by omega), rowLPP_eq W hy rfl,
      rowLPP_eq W (hx.trans hy) (show (j-i).toNat = 0+d+1 by omega)]
    exact h
  · intro i j x y hij hxy
    let d := (j-(i+1)).toNat
    obtain ⟨w,_,hw,_⟩ := exists_greatest_common_and_adjacent_cut 0 d
      (blockRows W i (0+d+1)) ⟨(x,y),hxy⟩
    refine ⟨w.val,w.property.1,w.property.2,?_⟩
    rw [adjacent_block] at hw
    rw [rowLPP_eq W w.property.1 (show (i-i).toNat = 0 by omega),
      rowLPP_eq W w.property.2 rfl, rowLPP_eq W hxy (show (j-i).toNat = 0+d+1 by omega)]
    exact hw

theorem rowLPP_triangle (hi : i ≤ k) (hj : k ≤ j) (hx : x ≤ z) (hy : z ≤ y) :
    rowLPP W i x k z + rowLPP W k z j y ≤ rowLPP W i x j y := by
  let a := (k-i).toNat
  let b := (j-k).toNat
  have he : commonRowSuffix (a := a) (b := b) (blockRows W i (a+b)) =
      blockRows W k b := by
    funext r
    unfold commonRowSuffix blockRows
    congr 1
    simp
    omega
  have h := lastPassage_common_row_le a b (blockRows W i (a+b)) ⟨(x,y),hx.trans hy⟩ ⟨z,hx,hy⟩
  rw [he] at h
  rw [rowLPP_eq W hx rfl, rowLPP_eq W hy rfl,
    rowLPP_eq W (hx.trans hy) (show (j-i).toNat = a+b by omega)]
  exact h

end
end StationaryHorizon
