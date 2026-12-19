import StationaryHorizon.EndpointHole
import StationaryHorizon.CountableForks

open Set Filter

namespace StationaryHorizon

variable {g : LandscapeField}

/-- Use a rational time slice after the starting time. Every extreme path
restarts on that slice, so each missing interval there also works here. -/
theorem RoughEvent.fork_across (h : RoughEvent g) (s d : ℝ) (σ : BusemannSide)
    {u : ℚ} (hu : s < u) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, Nonunique g (x,s) d σ ∧
      signedRay g d σ .left (x,s) u < b ∧ a < signedRay g d σ .right (x,s) u := by
  obtain ⟨r,hsr,hru⟩ := exists_rat_btwn hu
  obtain ⟨c,e,hac,hce,heb,hw⟩ := h.endpoint_hole r u (by exact_mod_cast hru)
    d σ .left hab
  have hh (q : ℚ) : signedRay g d σ .left (q,s) u ∉ Ioo c e := by
    rw [h.ray_restart d σ .left (p := (q,s)) hsr.le hru]
    exact hw _
  obtain ⟨x,hx,hy⟩ := h.gap_fork d σ .left hu hce hh
  exact ⟨x,⟨u,hu,(hx.trans_lt hce).trans_le hy⟩,hx.trans_lt (hce.trans heb),
    (hac.trans hce).trans_le hy⟩

theorem RoughEvent.unbounded_forks (h : RoughEvent g) (s d : ℝ) (σ : BusemannSide)
    (y : ℝ) : (∃ x < y, Nonunique g (x,s) d σ) ∧ (∃ x > y, Nonunique g (x,s) d σ) := by
  obtain ⟨u,hu⟩ := exists_rat_gt s
  obtain ⟨x,hx,hl,_⟩ := h.fork_across s d σ hu
    (sub_lt_self (signedRay g d σ .left (y,s) u) one_pos)
  obtain ⟨z,hz,_,hr⟩ := h.fork_across s d σ hu
    (lt_add_one (signedRay g d σ .right (y,s) u))
  exact ⟨⟨x,lt_of_not_ge fun hw => hl.not_ge (h.start_order d σ .left hu hw),hx⟩,
    ⟨z,lt_of_not_ge fun hw => hr.not_ge (h.start_order d σ .right hu hw),hz⟩⟩

/-- Theorem 6.1(ii), on the same event for all starting times and signed directions. -/
theorem RoughEvent.fork_sequences (h : RoughEvent g) (s d : ℝ) (σ : BusemannSide) :
    ∃ X Y : ℕ → ℝ, Tendsto X atTop atBot ∧ Tendsto Y atTop atTop ∧
      ∀ n, Nonunique g (X n,s) d σ ∧ Nonunique g (Y n,s) d σ := by
  choose X hX h₁ using fun n : ℕ => (h.unbounded_forks s d σ (-(n:ℝ))).1
  choose Y hY h₂ using fun n : ℕ => (h.unbounded_forks s d σ (n:ℝ)).2
  exact ⟨X,Y,tendsto_atBot_mono (fun n => (hX n).le) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_atTop_mono (fun n => (hY n).le) tendsto_natCast_atTop_atTop,
    fun n => ⟨h₁ n,h₂ n⟩⟩

theorem RoughEvent.fork_counts (h : RoughEvent g) (s d : ℝ) (σ : BusemannSide) :
    let A := {x : ℝ | Nonunique g (x,s) d σ}
    let B := {x : ℝ | ∃ e τ, Nonunique g (x,s) e τ}
    A.Countable ∧ A.Infinite ∧ B.Countable ∧ B.Infinite := by
  intro A B
  have hi : A.Infinite := by
    intro hf
    obtain ⟨y,hy⟩ := hf.bddAbove
    obtain ⟨x,hx,hx'⟩ := (h.unbounded_forks s d σ y).2
    exact hx.not_ge (hy hx')
  exact ⟨h.countable_forks s d σ,hi,h.countable_all_forks s,
    hi.mono fun _ hx => ⟨d,σ,hx⟩⟩

end StationaryHorizon
