import StationaryHorizon.WedgeMass
import StationaryHorizon.WienerRestart

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def pairRestart (t : ℝ≥0) (p q : WienerPair) : WienerPair :=
  (restartAt t (p.1,q.1),restartAt t (p.2,q.2))

theorem pairRestart_law (t : ℝ≥0) :
    MeasurePreserving (Function.uncurry (pairRestart t))
      (doubleWiener.prod doubleWiener) doubleWiener := by
  have h := measurePreserving_prodAssoc wiener wiener doubleWiener
  have k := measurePreserving_prodAssoc wiener wiener wiener
  have htr := k.comp (((measurePreserving_swap (μ := wiener) (ν := wiener)).prod
    (MeasurePreserving.id wiener)).comp k.symm)
  have hswap := h.symm.comp (((MeasurePreserving.id wiener).prod htr).comp h)
  exact ((restartAt_law t).prod (restartAt_law t)).comp hswap

theorem restart_below {t u : ℝ≥0} (h : u ≤ t) (p q : WienerPath) :
    restartAt t (p,q) u = p u := by
  simp [restartAt,min_eq_left h,tsub_eq_zero_of_le h]

theorem restart_above (t u : ℝ≥0) (p : WienerPath) {q : WienerPath} (hq : q 0 = 0) :
    restartAt t (p,q) (t+u) = p t + q u := by
  simp [restartAt,hq]

theorem wedge_restart {s t : ℝ≥0} (hst : s ≤ t) (a c : ℝ) (p q : WienerPair) :
    pairRestart t p q ∈ wedge a c s ↔ p ∈ wedge a c s := by
  simp only [wedge,mem_ofPred_eq,survives,pairRestart]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨fun u hu => by simpa only [restart_below (hu.trans hst)] using hx u hu,
      fun u hu => by simpa only [restart_below (hu.trans hst)] using hy u hu⟩
  · rintro ⟨hx,hy⟩
    exact ⟨fun u hu => by rw [restart_below (hu.trans hst)]; exact hx u hu,
      fun u hu => by simp only [restart_below (hu.trans hst)]; exact hy u hu⟩

theorem restart_survives {a : ℝ} {s t : ℝ≥0} {p q : WienerPath}
    (hp : p ∈ survives t a) (hq : q 0 = 0) :
    restartAt t (p,q) ∈ survives (t+s) a ↔ q ∈ survives s (a - p t) := by
  constructor
  · intro h u hu
    have h₁ := h (t+u) (add_le_add_right hu t)
    rw [restart_above _ _ _ hq] at h₁
    exact lt_sub_iff_add_lt'.mpr h₁
  intro h u hu
  rcases le_total u t with hl|hl
  · rw [restart_below hl]
    exact hp u hl
  have hs := h (u-t) (tsub_le_iff_right.mpr (by rwa [add_comm] at hu))
  have he := restart_above t (u-t) p hq
  rw [add_tsub_cancel_of_le hl] at he
  rw [he]
  exact lt_sub_iff_add_lt'.mp hs

end
end StationaryHorizon
