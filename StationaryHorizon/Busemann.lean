import StationaryHorizon.RayGap
import StationaryHorizon.WindowSteps

open Set Filter MeasureTheory PathLaws.DL.Draft PathLaws.Cadlag PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

noncomputable section

inductive BusemannSide where
  | left
  | right

def BusemannSide.interval (σ : BusemannSide) (d ε : ℝ) : Set ℝ :=
  match σ with
  | .left => Ioo (d-ε) d
  | .right => Ioo d (d+ε)

theorem BusemannSide.exists_sequence (σ : BusemannSide) (d : ℝ) :
    ∃ u : ℕ → ℚ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (u k : ℝ) ∈ σ.interval d ε := by
  have hm : Monotone ((↑) : ℚ → ℝ) := fun _ _ h => Rat.cast_le.mpr h
  cases σ with
  | left =>
    obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto hm d
    refine ⟨u,fun ε he => ?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self d he))] with k hk
    exact ⟨hk,hu k⟩
  | right =>
    obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto hm d
    refine ⟨u,fun ε he => ?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right d he))] with k hk
    exact ⟨hu k,hk⟩

def BusemannSide.seq (σ : BusemannSide) (d : ℝ) : ℕ → ℚ :=
  (σ.exists_sequence d).choose

theorem BusemannSide.eventually_mem (σ : BusemannSide) (d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, (σ.seq d k : ℝ) ∈ σ.interval d ε :=
  (σ.exists_sequence d).choose_spec ε he

theorem BusemannSide.bounds (σ : BusemannSide) {d ε r : ℝ} (h : r ∈ σ.interval d ε) :
    d-ε < r ∧ r < d+ε := by
  cases σ <;> simp only [interval,mem_Ioo] at h <;> constructor <;> linarith

theorem BusemannSide.mono (σ : BusemannSide) {d ε δ : ℝ} (h : δ ≤ ε) :
    σ.interval d δ ⊆ σ.interval d ε := by
  cases σ
  · exact Ioo_subset_Ioo (sub_le_sub_left h d) le_rfl
  · exact Ioo_subset_Ioo le_rfl (add_le_add_right h d)

/-- Left and right Busemann functions obtained from rational rays.
The local constancy result makes the choice of sequence immaterial. -/
def busemann (L : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ) (σ : BusemannSide)
    (p q : SpaceTimePoint) : ℝ :=
  limsup (fun k : ℕ => rayGap L (σ.seq d k) p q) atTop

theorem measurable_busemann (d : ℝ) (σ : BusemannSide) (p q : SpaceTimePoint) :
    Measurable (fun g => busemann (landscapeValue g) d σ p q) :=
  Measurable.limsup (fun k => measurable_rayGap (σ.seq d k) p q)

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {a d ε : ℝ} {σ : BusemannSide}

theorem busemann_eq {p q : SpaceTimePoint} {z : ℝ} (he : 0 < ε)
    (h : ∀ r : ℚ, (r : ℝ) ∈ σ.interval d ε → rayGap L r p q = z) :
    busemann L d σ p q = z := by
  have ht : Tendsto (fun k : ℕ => rayGap L (σ.seq d k) p q) atTop (𝓝 z) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [σ.eventually_mem d he] with k hk
    exact (h _ hk).symm
  exact ht.limsup_eq

def RationalSteps (L : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (a d : ℝ) (σ : BusemannSide), 0 < a → ∃ ε : ℝ, 0 < ε ∧
    ∀ r : ℚ, (r : ℝ) ∈ σ.interval d ε →
      ∀ p q : SpaceTimePoint, inBox a p → inBox a q →
        rayGap L r p q = busemann L d σ p q

end
end StationaryHorizon
