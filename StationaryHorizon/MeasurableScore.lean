import StationaryHorizon.UCVector
import StationaryHorizon.ExitOrder

open Filter Set TopologicalSpace MeasureTheory Real Metric
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {k : ℕ}

/-- A finite score above a fixed level is an open condition on the input
hypograph and on the continuous kernel. -/
theorem score_open (i : Fin k) (a : ℝ) :
    IsOpen {p : UCVector k × C(ℝ, ℝ) | ∃ x z : ℝ,
      (z : EReal) ≤ p.1.val i x ∧ a < z + p.2 x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨u,K⟩ ⟨x,z,hz,ha⟩
  let M : Ici (1:ℝ) := ⟨max 1 |x|,show (1:ℝ) ≤ max 1 |x| from le_max_left _ _⟩
  let H (v : UCVector k) := localHypographs v.val i M
  have hH : Continuous H := by
    have h : Continuous (fun v : UCVector k => localHypographs v.val) :=
      continuous_induced_dom
    exact (continuous_apply M).comp ((continuous_apply i).comp h)
  let b := (x,exp z)
  have hb : b ∈ H u := by
    have hn : u.val i x ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hz).ne'
    obtain ⟨w,hw⟩ := (u.admissible i).finite_value hn
    apply subset_closure
    refine ⟨le_max_right _ _,(exp_pos z).le,?_⟩
    simp only [b,hw,ite_eq_right (EReal.coe_ne_bot _),EReal.toReal_coe]
    exact exp_le_exp.mpr (EReal.coe_le_coe_iff.mp (hz.trans_eq hw))
  let O := {p : (ℝ × ℝ) × C(ℝ, ℝ) | exp a < p.1.2 * exp (p.2 p.1.1)}
  have ho : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hmem : (b,K) ∈ O := by
    change exp a < exp z * exp (K x)
    rw [← exp_add]
    exact exp_lt_exp.mpr ha
  obtain ⟨S,hS,T,hT,hst⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hmem)
  obtain ⟨ε,hε,hball⟩ := EMetric.mem_nhds_iff.mp hS
  have hnear := (hH.comp (continuous_fst (Y := C(ℝ, ℝ)))).continuousAt
    (x := (u,K)) (eball_mem_nhds _ hε)
  filter_upwards [hnear,continuous_snd.continuousAt (x := (u,K)) hT] with p hp ht
  have hdist : hausdorffEDist (H u : Set (ℝ × ℝ)) (H p.1) < ε := by
    rw [← Closeds.edist_eq,edist_comm]
    exact hp
  obtain ⟨q,hq,hq'⟩ := exists_edist_lt_of_hausdorffEDist_lt hb hdist
  have hqS := hball (show q ∈ eball b ε by rwa [mem_eball,edist_comm])
  have hqO : (q,p.2) ∈ O := hst ⟨hqS,ht⟩
  have hqN := (ho.preimage (continuous_id.prodMk (continuous_const (y := p.2)))).mem_nhds
    (x := q) hqO
  obtain ⟨⟨v,w⟩,hvw,_,_,hw⟩ := mem_closure_iff_nhds.mp hq _ hqN
  change exp a < w * exp (p.2 v) at hvw
  change w ≤ if p.1.val i v = ⊥ then 0 else exp (p.1.val i v).toReal at hw
  have hw' : 0 < w := pos_of_mul_pos_left ((exp_pos a).trans hvw) (exp_pos _).le
  split at hw
  · exact False.elim (hw'.not_ge hw)
  rename_i hn
  obtain ⟨r,hr⟩ := (p.1.admissible i).finite_value hn
  rw [hr,EReal.toReal_coe] at hw
  refine ⟨v,r,hr.ge,exp_lt_exp.mp ?_⟩
  rw [exp_add]
  exact hvw.trans_le (mul_le_mul_of_nonneg_right hw (exp_pos _).le)

def upperValue (i : Fin k) (p : UCVector k × C(ℝ, ℝ)) : EReal :=
  ⨆ q : hypo (p.1.val i), ((kpzScore p.2 q : ℝ) : EReal)

theorem measurable_upperValue (i : Fin k) : Measurable (upperValue i) := by
  apply measurable_of_Ioi
  intro a
  suffices upperValue i ⁻¹' Ioi a =
      ⋃ b : {b : ℝ // a < (b : EReal)}, {p : UCVector k × C(ℝ, ℝ) |
        ∃ x z : ℝ, (z : EReal) ≤ p.1.val i x ∧ b.val < z + p.2 x} by
    rw [this]
    exact (isOpen_iUnion fun b : {b : ℝ // a < (b : EReal)} => score_open i b.val).measurableSet
  ext p
  simp only [mem_preimage,mem_Ioi,upperValue,lt_iSup_iff,mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨x,z⟩,h⟩,ha⟩
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real ha
    exact ⟨⟨b,hb⟩,x,z,h,EReal.coe_lt_coe_iff.mp hb'⟩
  · rintro ⟨b,x,z,hz,hb⟩
    exact ⟨⟨(x,z),hz⟩,b.2.trans (EReal.coe_lt_coe_iff.mpr hb)⟩

theorem upperValue_at_exit {i : Fin k} {u : UCVector k} {K : C(ℝ, ℝ)}
    {x : ℝ} (h : IsExitPoint (u.val i) K x) :
    (upperValue i (u,K)).toReal = kpzValue (u.val i) K := by
  obtain ⟨z,hz,he,hu⟩ := value_at_exit h
  suffices upperValue i (u,K) = (kpzValue (u.val i) K : EReal) by
    rw [this,EReal.toReal_coe]
  apply le_antisymm
  · exact iSup_le fun q => EReal.coe_le_coe_iff.mpr (hu _ _ q.property)
  · rw [he]
    exact le_iSup (fun q : hypo (u.val i) => ((kpzScore K q : ℝ) : EReal)) ⟨(x,z),hz.ge⟩

end
end StationaryHorizon
