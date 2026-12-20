module

public import StationaryHorizon.Exchange
public import StationaryHorizon.Horizon

@[expose] public section

/-! Interchange of adjacent queues by comparing upper bounds at fixed jump times. -/

open Set PathLaws.Queues

namespace StationaryHorizon

private theorem past_le {u : ℝ → ℝ} {y K : ℝ} (h : ∀ x ≤ y, u x ≤ K) :
    pastMax u y ≤ K := by
  refine csSup_le (nonempty_Iic.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

private theorem gap_le {B Z : PinnedPath} (h : queue_domain B Z) {x y : ℝ} (hx : x ≤ y) :
    Z x - B x ≤ pastMax ((Z : ℝ → ℝ) - B) y :=
  le_csSup (past_bdd (Z.1.continuous.sub B.1.continuous) (queue_tail h) y) ⟨x, hx, rfl⟩

theorem queue_residual {B Z : PinnedPath} (h : queue_domain B Z) (t : ℝ) :
    (queue (B,Z)).1 t = Z t - pastMax ((Z : ℝ → ℝ) - B) t +
      pastMax ((Z : ℝ → ℝ) - B) 0 := by
  have hr : (queue (B,Z)).1 t = residual Z B t := congrArg Prod.fst (queue_apply h t)
  have hd : (queue (B,Z)).2 t = departure Z B t := congrArg Prod.snd (queue_apply h t)
  have he := queue_phi h t
  rw [hd] at he
  rw [hr]
  unfold departure at he
  unfold residual
  linarith

/-- The three-line interchange identity in dissertation §2.3. -/
theorem interchange {B Z Y : PinnedPath} {a b c : ℝ}
    (hB : has_left_slope B a) (hZ : has_left_slope Z b) (hY : has_left_slope Y c)
    (hab : a < b) (hbc : b < c) :
    (queue ((queue (B,Z)).2, (queue ((queue (B,Z)).1,Y)).2)).2 =
      (queue (B, (queue (Z,Y)).2)).2 := by
  obtain ⟨hz, hs, ha⟩ := queue_slopes hB hZ hab
  obtain ⟨hy, _, hv⟩ := queue_slopes hZ hY hbc
  obtain ⟨hr, _, hu⟩ := queue_slopes hs hY (hab.trans hbc)
  have hl := (queue_slopes ha hu hbc).1
  have hc := (queue_slopes hB hv (hab.trans hbc)).1
  let A := (queue (B,Z)).2
  let R := (queue (B,Z)).1
  let L := (queue (R,Y)).2
  let C := (queue (Z,Y)).2
  let M := pastMax ((Z : ℝ → ℝ) - B)
  let U := pastMax ((L : ℝ → ℝ) - A)
  let V := pastMax ((C : ℝ → ℝ) - B)
  let N := pastMax ((Y : ℝ → ℝ) - Z)
  let T := pastMax ((Y : ℝ → ℝ) - R)
  have hA (x) : A x = B x + M x - M 0 := queue_phi hz x
  have hR (x) : R x = Z x - M x + M 0 := queue_residual hz x
  have hL (x) : L x = R x + T x - T 0 := queue_phi hr x
  have hC (x) : C x = Z x + N x - N 0 := queue_phi hy x
  have he (w y) (hw : w ≤ y) (k : ℝ) :
      (∀ x ∈ Icc w y, M y + M w + (Z x - B x) - 2 * M x ≤ k) ↔
      (∀ x ∈ Icc w y, Z x - B x ≤ k) :=
    interval_exchange (Z.1.continuous.sub B.1.continuous) (queue_tail hz) hw k
  have value (y) : M y + U y + T 0 - M 0 = V y + N 0 := by
    apply le_antisymm
    · suffices h : U y ≤ V y + N 0 - M y - T 0 + M 0 by linarith only [h]
      apply past_le
      intro x hx
      have ht : T x ≤ V y + N 0 - M y - Z x + B x + 2 * M x - M 0 := by
        apply past_le
        intro w hw
        have h := (he w y (hw.trans hx) (V y + N 0 - Y w + Z w)).mpr (by
          intro u h'
          have h₁ : C u - B u ≤ V y := gap_le hc h'.2
          have h₂ : Y w - Z w ≤ N u := gap_le hy h'.1
          linarith only [h₁, h₂, hC u]) x ⟨hw, hx⟩
        change Y w - R w ≤ _
        linarith only [h, hR w]
      change L x - A x ≤ _
      linarith only [ht, hL x, hR x, hA x]
    · suffices h : V y ≤ M y + U y + T 0 - M 0 - N 0 by linarith only [h]
      apply past_le
      intro x hx
      have hn : N x ≤ M y + U y + T 0 - M 0 - Z x + B x := by
        apply past_le
        intro w hw
        have h := (he w y (hw.trans hx) (M y + U y + T 0 - M 0 - Y w + Z w)).mp (by
          intro u h'
          have h₁ : L u - A u ≤ U y := gap_le hl h'.2
          have h₂ : Y w - R w ≤ T u := gap_le hr h'.1
          linarith only [h₁, h₂, hL u, hR u, hA u, hR w]) x ⟨hw, hx⟩
        change Y w - Z w ≤ _
        linarith only [h]
      change C x - B x ≤ _
      linarith only [hn, hC x]
  apply Subtype.ext
  ext y
  have hleft : (queue (A,L)).2 y = A y + U y - U 0 := queue_phi hl y
  have hright : (queue (B,C)).2 y = B y + V y - V 0 := queue_phi hc y
  change (queue (A,L)).2 y = (queue (B,C)).2 y
  linarith only [hleft, hright, hA y, value y, value 0]

end StationaryHorizon
