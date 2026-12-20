module

public import StationaryHorizon.ProfileScaling
public import StationaryHorizon.BLPPInvariance
public import StationaryHorizon.Passage

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- DOV has N = k + 1 lines and s = N^(1/6). Keep s and k independent
until applying the Airy sheet coupling. -/
def boundary (s : ℝ) := affinePath (s^2/2) s⁻¹ 0 (s^3)
def start (s x : ℝ) := 2/s^2*x
def endpoint (s y : ℝ) := start s y + 1

def scaledHeight (s : ℝ) (B : ℕ → PinnedPath) (p : PinnedPath) (k : ℕ) (y : ℝ) :=
  s * (height B (boundary s p) (k+1) (endpoint s y) - 2*s^3 - 2*y*s)

def scaledPassage (s : ℝ) (B : ℕ → PinnedPath) (k : ℕ) (x y : ℝ) :=
  s * (passage B (k+1) (start s x) (endpoint s y) - 2*s^3 - 2*(y-x)*s)

def scaledExit (s : ℝ) (B : ℕ → PinnedPath) (p : PinnedPath) (k : ℕ) (y : ℝ) :=
  rightExit B (boundary s p) (k+1) (endpoint s y) / (2/s^2)

variable {s : ℝ} {B : ℕ → PinnedPath} {p : PinnedPath} {m : ℝ}

theorem scaled_variational (hs : 0 < s) (hb : ∀ j, has_left_slope (B j) 0)
    (hp : has_left_slope (boundary s p) m) (hm : 0 < m) (k : ℕ) (y : ℝ) :
    let z := scaledExit s B p k y
    start s z ≤ endpoint s y ∧
    scaledHeight s B p k y = p z + scaledPassage s B k z y ∧
    ∀ x, start s x ≤ endpoint s y → p x + scaledPassage s B k x y ≤ scaledHeight s B p k y := by
  intro z
  obtain ⟨h₁, h₂, h₃⟩ := passage_variational hb hp hm k (endpoint s y)
  have hz : start s z = rightExit B (boundary s p) (k+1) (endpoint s y) :=
    mul_div_cancel₀ _ (by positivity : (2:ℝ)/s^2 ≠ 0)
  rw [← hz] at h₁ h₂
  have he (x) : s * boundary s p (start s x) = p x + 2*x*s^2 := dov_boundary_value hs p x
  refine ⟨h₁, ?_, ?_⟩
  · unfold scaledHeight scaledPassage
    rw [h₂]
    linarith only [he z]
  · intro x hx
    unfold scaledHeight scaledPassage
    linarith only [he x, mul_le_mul_of_nonneg_left (h₃ _ hx) hs.le]

/-- Exact stationarity in the coordinates of the preliminary Airy sheet.
Only the finite set of rows used by the variational problem needs a joint
law. The continuation above those rows may be any sequence of zero slopes. -/
theorem scaled_blpp_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)] {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    (hs : 0 < s) (ha : StrictMono a) (hpos : ∀ i, 0 < s*(a i+s^2))
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hρ : is_two_sided_brownian_with_drift Subtype.val ρ 1 0)
    (k : ℕ) {W : Ω → ℕ → PinnedPath} {G : Ω → Fin n → PinnedPath}
    (hjoint : HasLaw (fun ω => (fun j : Fin (k+1) => W ω j.val, G ω))
      ((Measure.pi (fun _ => ρ)).prod (profileLaw ν)) P)
    (hw : ∀ᵐ ω ∂P, ∀ j, has_left_slope (W ω j) 0) :
    ∃ U : Ω → Fin n → PinnedPath, HasLaw U (profileLaw ν) P ∧
      ∀ᵐ ω ∂P, ∀ i, has_left_slope (boundary s (G ω i)) (s*(a i+s^2)) ∧
        ∀ y, U ω i y = scaledHeight s (W ω) (G ω i) k y - scaledHeight s (W ω) (G ω i) k 0 := by
  choose μ hμ hb using fun i => KPZHorizon.pinned_brownian_law_exists (s*(a i+s^2))
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := hμ i
  have hmono : StrictMono (fun i => s*(a i+s^2)) :=
    fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_left (ha h) _) hs
  have hin := dov_boundary_scaling hs ha hb hν
  have hout := dov_profile_scaling hs 1 ha hb hν
  have hrun := runLines_preserving (brownian_profile_preserving hmono hpos hρ hb) (k+1)
  have hx := ((MeasurePreserving.id (Measure.pi (fun _ : Fin (k+1) => ρ))).prod hin).hasLaw.comp hjoint
  refine ⟨_, hout.hasLaw.comp (hrun.hasLaw.comp hx), ?_⟩
  have hg : HasLaw (fun ω i => boundary s (G ω i)) (profileLaw μ) P :=
    measurePreserving_snd.hasLaw.comp hx
  have hsl : ∀ᵐ ω ∂P, ∀ i, has_left_slope (boundary s (G ω i)) (s*(a i+s^2)) := by
    refine ae_of_ae_map hg.aemeasurable (p := fun p => ∀ i, has_left_slope (p i) (s*(a i+s^2))) ?_
    rw [hg.map_eq]
    exact profileLaw_slopes hmono hb
  filter_upwards [hw, hsl] with ω hw' hg'
  intro i
  refine ⟨hg' i, fun y => ?_⟩
  change affinePath (2/s^2) s 1 (-(2*s^2))
    (runLines (k+1) (fun j => W ω j.val, fun i => boundary s (G ω i)) i) y = _
  rw [runLines_profile (W ω) _ (k+1) i, affinePath_apply]
  have h := (blpp_recursion hw' (hg' i) (hpos i) (k+1)).2
  unfold scaledHeight endpoint start
  rw [← (h _).2, ← (h 1).2, mul_zero, zero_add]
  ring

end
end StationaryHorizon
