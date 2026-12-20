module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint invariance of the stationary horizon

This is the finite-direction invariance assertion of Busani, Seppäläinen and
Sorensen, Theorem 2.1. A single random landscape slice acts on all profiles.
After subtracting each height at zero, the resulting tuple has its original
law on continuous paths. The directions can be any finite strictly increasing
list of real numbers. The conclusion includes attainment at every endpoint.

We specify the unit-time parabolic Airy sheet by the coupled Brownian LPP
scaling limit, including existence of the coupling. No unnamed law of the
landscape or of the horizon is assumed. The time parameter is c³.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace HorizonRegistry

noncomputable section

/-- Continuous spatial profiles pinned at zero. -/
abbrev Path := {f : C(ℝ, ℝ) // f 0 = 0}

/-- A slice is a continuous function of starting and ending position. -/
abbrev Slice := C(ℝ × ℝ, ℝ)

/-- A standard Brownian motion on each half-line, independent across zero. -/
def Standard {Ω : Type} [MeasurableSpace Ω] (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun (fun ω (t : ℝ≥0) => B ω (t : ℝ)) (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

/-- At scale k there are k + 1 Brownian rows. -/
abbrev Rows (k : ℕ) := Fin (k+1) → C(ℝ, ℝ)

/-- Pin each row at zero. The extension beyond k is never used in a path. -/
def lines {k : ℕ} (f : Rows k) (j : ℕ) : Path :=
  let g := f (if h : j < k+1 then ⟨j,h⟩ else 0)
  ⟨⟨fun x => g x - g 0, g.continuous.sub continuous_const⟩, sub_self _⟩

/-- A path takes one segment of nonnegative length on each row.
The zero-row path has zero weight and coinciding endpoints. -/
def weight (B : ℕ → Path) (z : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, y, w => z = y ∧ w = 0
  | n+1, y, w => ∃ x ≤ y, ∃ v, weight B z n x v ∧ w = v + ((B n).val y - (B n).val x)

/-- A common realization of the continuous limit and all the environments. -/
abbrev Sample := Slice × (∀ k : ℕ, Rows k)

/-- The first marginal is the parabolic Airy sheet. The approximating surfaces
agree with centered Brownian last passage wherever the endpoints are ordered.
Every compact window eventually lies in that region. Convergence is uniform
on compact sets in probability. No independence across scales is imposed. -/
def BrownianLimit (π : ProbabilityMeasure Sample) : Prop :=
  (∀ k i, Standard (fun w : Sample => w.2 k i) π.toMeasure) ∧
  (∀ k, iIndepFun (fun i (w : Sample) => w.2 k i) π.toMeasure) ∧
  ∃ S : ℕ → Sample → Slice, (∀ k, Measurable (S k)) ∧
    (∀ k : ℕ, ∀ᵐ w ∂π.toMeasure, ∀ x y : ℝ,
      let s := ((k : ℝ) + 1) ^ (1/6 : ℝ)
      let z := 2/s^2*x
      let b := 2/s^2*y + 1
      z ≤ b → S k w (x,y) = s *
        (sSup {v | weight (lines (w.2 k)) z (k+1) b v} - 2*s^3 - 2*(y-x)*s)) ∧
    ∀ (K : Set (ℝ × ℝ)) [CompactSpace K],
      TendstoInMeasure π.toMeasure (fun k w => (S k w).restrict K) atTop
        (fun w => w.1.restrict K)

/-- Brownian input with drift 2a and variance rate 2. -/
def Input (μ : Measure Path) (a : ℝ) : Prop :=
  Standard (fun p : Path => (Real.sqrt 2)⁻¹ •
    (p.val - (⟨fun x => 2*a*x, continuous_const.mul continuous_id⟩ : C(ℝ, ℝ)))) μ

/-- Brownian queue transform, normalized at zero. -/
def depart (b z : ℝ → ℝ) (x : ℝ) :=
  b x + sSup ((z - b) '' Iic x) - sSup ((z - b) '' Iic 0)

/-- Apply the right-nested queue to every prefix, in increasing drift order. -/
def profiles : (n : ℕ) → (Fin n → Path) → Fin n → ℝ → ℝ
  | 0, p => fun j => (p j).val
  | n+1, p => Fin.cases (motive := fun _ => ℝ → ℝ) (p 0).val
      (fun j => depart (p 0).val (profiles n (fun i => p i.succ) j))

/-- KPZ scaling of the common sheet at time c³. -/
def scale (c : ℝ) (L : Slice) : Slice :=
  ⟨fun p => c * L ((c^2)⁻¹*p.1, (c^2)⁻¹*p.2), continuous_const.mul (L.continuous.comp
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)))⟩

/-- The KPZ fixed point height before recentering. -/
def value (L : Slice) (p : Path) (x : ℝ) := sSup (range fun z => p.val z + L (z,x))

/-- The profile tuple is evolved using the same random slice, independently
sampled from the boundary. The output has the full joint input law. -/
def Invariant {n : ℕ} (σ : Measure Slice) (ν : Measure (Fin n → Path)) : Prop :=
  ∀ c : ℝ, 0 < c →
    let P := (σ.map (scale c)).prod ν
    ∃ U : Slice × (Fin n → Path) → Fin n → Path, IdentDistrib U Prod.snd P P ∧
      ∀ᵐ w ∂P, ∀ (i : Fin n) (x : ℝ),
        (∃ z : ℝ, ∀ y : ℝ, (w.2 i).val y + w.1 (y,x) ≤ (w.2 i).val z + w.1 (z,x)) ∧
        (U w i).val x = value w.1 (w.2 i) x - value w.1 (w.2 i) 0

/-- Joint invariance for every finite list of directions. Both the limiting
sheet and the law on pinned continuous profiles are constructed. -/
theorem stationary_horizon_invariance :
    ∃ π : ProbabilityMeasure Sample, BrownianLimit π ∧
      ∀ (n : ℕ) (a : Fin n → ℝ), StrictMono a →
      ∃ μ : Fin n → Measure Path, (∀ i, IsProbabilityMeasure (μ i) ∧ Input (μ i) (a i)) ∧
      ∃ G : (Fin n → Path) → Fin n → Path, Measurable G ∧
        (∀ᵐ p ∂Measure.pi μ, ∀ i x, (G p i).val x = profiles n p i x) ∧
        Invariant (π.toMeasure.map Prod.fst) ((Measure.pi μ).map G) := by
  sorry

end

end HorizonRegistry

end
