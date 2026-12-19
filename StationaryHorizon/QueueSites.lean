import StationaryHorizon.LocalRecords
import StationaryHorizon.IsolatedSites

open Set Filter
open scoped Topology

namespace StationaryHorizon

/-- The two-line queue identity, allowing a change of additive constant. -/
structure TwoLines (a b f : ℝ → ℝ) : Prop where
  lower : Continuous a
  upper : Continuous b
  tail : Tendsto (b - a) atBot atBot
  output : ∀ x, f x = a x + pastMax (b - a) x - pastMax (b - a) 0

variable {a b c d f k : ℝ → ℝ} {x R : ℝ}

theorem TwoLines.continuous (h : TwoLines a b f) : Continuous f := by
  rw [funext h.output]
  exact (h.lower.add (pastMax_continuous (h.upper.sub h.lower) h.tail)).sub continuous_const

theorem TwoLines.flat (h : TwoLines a b f) (hx : (b-a) x ≠ pastMax (b-a) x) :
    ∀ᶠ y in 𝓝 x, f y - a y = f x - a x := by
  filter_upwards [pastMax_flat (h.upper.sub h.lower) h.tail hx] with y hy
  rw [h.output,h.output,hy]
  ring

theorem TwoLines.upper_bound (h : TwoLines a b f) (hx : (b-a) x = pastMax (b-a) x)
    (y : ℝ) : f x - f y ≤ b x - b y := by
  have hw := pastMax_ge (h.upper.sub h.lower) h.tail y
  rw [h.output,h.output,← hx]
  simp only [Pi.sub_apply] at hw ⊢
  linarith only [hw]

/-- At a record, the upper queue input bounds the output increment.
The other pair contributes either its lower or its upper input. -/
theorem TwoLines.double_record (h : TwoLines a b f) (h' : TwoLines c d k)
    (hx : (b-a) x = pastMax (b-a) x) (hl : LocalLeftRecord (f+k) x) :
    LocalLeftRecord (b-a) x ∧ (LocalLeftRecord (b+c) x ∨ LocalLeftRecord (b+d) x) := by
  refine ⟨pastMax_record (h.upper.sub h.lower) h.tail hx,?_⟩
  by_cases he : (d-c) x = pastMax (d-c) x
  · right
    unfold LocalLeftRecord at *
    filter_upwards [hl] with y hy
    intro hxy
    have h₁ := hy hxy
    simp only [Pi.add_apply] at h₁ ⊢
    linarith only [h₁,h.upper_bound hx y,h'.upper_bound he y]
  · left
    unfold LocalLeftRecord at *
    filter_upwards [hl,h'.flat he] with y hy hw
    intro hxy
    have h₁ := hy hxy
    simp only [Pi.add_apply] at h₁ ⊢
    linarith only [h₁,h.upper_bound hx y,hw]

def NoTripleRecord (a b c d : ℝ → ℝ) : Prop :=
  ∀ x, LocalRightRecord (a+c) x → LocalLeftRecord (b-a) x →
    (LocalLeftRecord (b+c) x ∨ LocalLeftRecord (b+d) x) → False

theorem TwoLines.finite_sites (h : TwoLines a b f) (h' : TwoLines c d k)
    (hu : UniqueIntervalMax (a+c)) (hn : NoTripleRecord a b c d)
    (hn' : NoTripleRecord c d a b) (R : ℝ) :
    (crossingSites R (a+c) (f+k)).Finite := by
  apply finite_crossingSites (h.lower.add h'.lower) (h.continuous.add h'.continuous) hu
  intro x hx
  obtain ⟨ha,hb⟩ := abs_lt.mp (lt_of_le_of_lt hx.1 (sub_lt_self R one_pos))
  have hl : LocalLeftRecord (f+k) x := by
    unfold LocalLeftRecord
    filter_upwards [lt_mem_nhds ha] with y hy
    exact fun hxy => hx.2.1 y ⟨le_of_lt hy,hxy⟩
  have hr : LocalRightRecord (a+c) x := by
    unfold LocalRightRecord
    filter_upwards [gt_mem_nhds hb] with y hy
    exact fun hxy => hx.2.2 y ⟨hxy,le_of_lt hy⟩
  have h₁ : (b-a) x ≠ pastMax (b-a) x := by
    intro he
    exact (h.double_record h' he hl).elim (hn x hr)
  have h₂ : (d-c) x ≠ pastMax (d-c) x := by
    intro he
    rw [add_comm] at hl hr
    exact (h'.double_record h he hl).elim (hn' x hr)
  filter_upwards [h.flat h₁,h'.flat h₂] with y hy hy'
  simp only [Pi.add_apply]
  linarith only [hy,hy']

end StationaryHorizon
