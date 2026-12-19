import StationaryHorizon.GeodesicPath

open Set Filter

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {f : ℝ → ℝ} {d s t u v : ℝ} {σ : BusemannSide}

/-- Every subsegment of any geodesic between calibrated endpoints
is itself calibrated. -/
theorem GeodesicOn.inside (hf : GeodesicOn g f (Icc s v)) (h : BusemannEvent g)
    (hc : Calibrated g d σ (f s,s) (f v,v)) (hst : s ≤ t) (htu : t < u) (huv : u ≤ v) :
    Calibrated g d σ (f t,t) (f u,u) := by
  have hsv := (hst.trans htu.le).trans huv
  have hs : s ∈ Icc s v := left_mem_Icc.mpr hsv
  have ht : t ∈ Icc s v := ⟨hst,htu.le.trans huv⟩
  have hu : u ∈ Icc s v := ⟨hst.trans htu.le,huv⟩
  have hv : v ∈ Icc s v := right_mem_Icc.mpr hsv
  have hw : Calibrated g d σ (f t,t) (f v,v) := by
    rcases hst.eq_or_lt with rfl|hlt
    · exact hc
    exact (hc.split (q := (f t,t)) h hlt (htu.trans_le huv)
      (hf.2 hs ht hv hlt (htu.trans_le huv))).2
  rcases huv.eq_or_lt with rfl|hlt
  · exact hw
  exact (hw.split (q := (f u,u)) h htu hlt (hf.2 ht hu hv htu hlt)).1

/-- Theorem 5.9(ii). No compatibility between successive choices of
maximizers or of point-to-point geodesics is required. -/
theorem BusemannEvent.splice (h : BusemannEvent g) {r : ℕ → ℝ}
    (hr : StrictMono r) (hr₀ : r 0 = p.2) (htop : Tendsto r atTop atTop)
    (hf : f p.2 = p.1)
    (hz : ∀ n, f (r (n+1)) ∈ signedMaxes g d σ (f (r n),r n) (r (n+1)))
    (hg : ∀ n, GeodesicOn g f (Icc (r n) (r (n+1)))) :
    CalibratedRay g d σ p f := by
  have aux (n : ℕ) (t u : ℝ) (ht : p.2 ≤ t) (htu : t < u) (hu : u ≤ r n) :
      Calibrated g d σ (f t,t) (f u,u) := by
    induction n generalizing t u with
    | zero => rw [hr₀] at hu; exact False.elim (htu.not_ge (hu.trans ht))
    | succ n ih =>
      have hstep := (h.maxes_iff (p := (f (r n),r n)) (hr (Nat.lt_succ_self n))).mp (hz n)
      rcases le_or_gt u (r n) with hl|hl
      · exact ih t u ht htu hl
      rcases le_or_gt (r n) t with hv|hv
      · exact (hg n).inside h hstep hv htu hu
      exact (ih t (r n) ht hv le_rfl).join ((hg n).inside h hstep le_rfl hl hu) h hv hl
  refine ⟨hf,?_⟩
  intro t u ht htu
  obtain ⟨n,hn⟩ := (htop.eventually (eventually_ge_atTop u)).exists
  exact aux n t u ht htu hn

end StationaryHorizon
