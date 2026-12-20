module

public import StationaryHorizon.Queue
public import PathLaws.Frozen.KH.Queues.QueueIntegralsOfDomain
public import PathLaws.Frozen.KH.Queues.IsQ
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.IsD

@[expose] public section

/-! Translate the guarded KPZ graphs into the dissertation conventions. -/

open Filter PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

variable {B Z : PinnedPath}

theorem queue_tail (h : queue_domain B Z) :
    Tendsto ((Z : ℝ → ℝ) - (B : ℝ → ℝ)) atBot atBot := by
  obtain ⟨c, hc, hlim⟩ := EReal.exists_between_coe_real h
  have hp : 0 < c := EReal.coe_lt_coe_iff.mp hc
  have hlin : Tendsto (fun x : ℝ => c * x) atBot atBot := tendsto_id.const_mul_atBot hp
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [eventually_lt_of_lt_liminf hlim, eventually_lt_atBot (0 : ℝ),
    hlin.eventually (eventually_le_atBot a)] with x hx hx0 ha
  have hr : c < (Z x - B x) / x := EReal.coe_lt_coe_iff.mp hx
  exact ((lt_div_iff_of_neg hx0).mp hr).le.trans ha

/-- A countable sequence of temperatures is enough for almost-sure applications.
No common exceptional set over all positive temperatures is required. -/
theorem graph_limit {β : ℕ → PositiveTemperature} (hβ : Tendsto (fun n => (β n).1) atTop atTop)
    {R D : ℕ → PinnedPath} {Q : ℕ → C(ℝ, ℝ)}
    (hg : ∀ n, is_r (β n) B Z (R n) ∧ is_d (β n) B Z (D n) ∧ is_q (β n) B Z (Q n)) :
    Tendsto (fun n => ((R n : ℝ → ℝ), (D n : ℝ → ℝ))) atTop
      (𝓝 (residual Z B, departure Z B)) ∧
    Tendsto (fun n => (Q n : ℝ → ℝ)) atTop (𝓝 (workload Z B)) := by
  have hd : queue_domain B Z := by
    obtain ⟨p, hp, _⟩ := (hg 0).1
    have h := p.2.1
    rw [hp] at h
    exact h
  have hq (y : ℝ) : Tendsto (fun n => Q n y) atTop (𝓝 (workload Z B y)) := by
    have hl := workload_limit (Z := Z) (B := B) (Z.1.continuous.sub B.1.continuous)
      (queue_tail hd) y (fun b hb => (queue_integrals_of_domain ⟨b, hb⟩ B Z hd y).1)
    apply (hl.comp hβ).congr'
    apply Eventually.of_forall
    intro n
    obtain ⟨p, hp, hpy⟩ := (hg n).2.2
    dsimp only [Function.comp_apply]
    rw [hpy, q, queueIntegral, hp]
    rfl
  refine ⟨(queue_output_limit hq).congr' ?_, tendsto_pi_nhds.mpr hq⟩
  apply Eventually.of_forall
  intro n
  obtain ⟨⟨r', hr, hR⟩, ⟨d', hd', hD⟩, ⟨p, hp, hQ⟩⟩ := hg n
  have er : r' = p := Subtype.ext (hr.trans hp.symm)
  have ed : d' = p := Subtype.ext (hd'.trans hp.symm)
  subst r' d'
  apply Prod.ext <;> funext y
  · change B y + Q n 0 - Q n y = R n y
    rw [hQ, hQ, hR, r, hp]
  · change Z y + Q n y - Q n 0 = D n y
    rw [hQ, hQ, hD, d, hp]

end StationaryHorizon


