import RitzPk.Completion.Public.SuppliedMeshes

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Filter Set
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def meshLogRatio (B : SuppliedMappedFamily Ω) (ell : ℝ) (i : ℕ) : ℝ :=
  Real.log (ell/(B.mesh i).minDiameter) / Real.log (ell/(B.mesh i).maxDiameter)

theorem logRatio_bounds {ell H μ : ℝ} (hμ : 0 < μ) (hm : μ ≤ H) (hsmall : H < ell) :
    1 ≤ Real.log (ell/μ) / Real.log (ell/H) ∧
    ∀ p : ℝ, Real.log (ell/μ) / Real.log (ell/H) ≤ p ↔ (H/ell)^p ≤ μ/ell := by
  have hH := hμ.trans_le hm
  have he := hH.trans hsmall
  have ht := Real.log_pos ((one_lt_div hH).mpr hsmall)
  constructor
  · rw [le_div_iff₀ ht, one_mul]
    exact Real.log_le_log (div_pos he hH) (div_le_div_of_nonneg_left he.le hμ hm)
  · intro p
    rw [div_le_iff₀ ht, Real.rpow_def_of_pos (div_pos hH he),
      ← Real.exp_log (div_pos hμ he), Real.exp_le_exp,
      Real.log_div he.ne' hμ.ne', Real.log_div he.ne' hH.ne',
      Real.log_div hH.ne' he.ne', Real.log_div hμ.ne' he.ne']
    constructor <;> intro h <;> nlinarith

theorem real_liminf_one_iff (z : ℕ → ℝ) (h : ∀ᶠ i in atTop, 1 ≤ z i) :
    Filter.liminf z atTop = 1 ↔ ∀ p : ℝ, 1 < p → ∀ N : ℕ, ∃ i, N ≤ i ∧ z i ≤ p := by
  let S : Set ℝ := {a | ∀ᶠ i in atTop, a ≤ z i}
  change sSup S = 1 ↔ _
  constructor
  · intro hsup p hp N
    have hb : BddAbove S := by
      by_contra hn
      rw [Real.sSup_of_not_bddAbove hn] at hsup
      norm_num at hsup
    by_contra! hbad
    have hm : p ∈ S := eventually_atTop.mpr ⟨N, fun i hi => (hbad i hi).le⟩
    exact hp.not_ge ((le_csSup hb hm).trans hsup.le)
  · intro hsub
    have hg : IsGreatest S 1 := by
      refine ⟨h, ?_⟩
      intro a ha
      obtain ⟨N,hN⟩ := eventually_atTop.mp (show ∀ᶠ i in atTop, a ≤ z i from ha)
      by_contra! hlt
      obtain ⟨i,hi,hp⟩ := hsub ((1+a)/2) (by linarith) N
      linarith [hN i hi]
    exact hg.csSup_eq

theorem M06_liminf_iff (hd : 0 < d) (B : SuppliedMappedFamily Ω) (ell : ℝ) (hell : 0 < ell) :
    Filter.liminf (meshLogRatio B ell) atTop = 1 ↔ CofinalSubpower B ell := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (B.fine.eventually (gt_mem_nhds hell))
  have h (i : ℕ) (hi : n ≤ i) := logRatio_bounds
    (Geometry.FixedChart.diameters_pos hd (B.mesh i)).1
    (B.mesh i).minDiameter_le_maxDiameter (hn i hi)
  have htail : ∀ᶠ i in atTop, 1 ≤ meshLogRatio B ell i :=
    eventually_atTop.mpr ⟨n, fun i hi => (h i hi).1⟩
  rw [real_liminf_one_iff (meshLogRatio B ell) htail]
  constructor
  · intro hsub p hp N
    obtain ⟨i,hi,hp'⟩ := hsub p hp (max n N)
    exact ⟨i,(le_max_right _ _).trans hi, ((h i ((le_max_left _ _).trans hi)).2 p).mp hp'⟩
  · intro hsub p hp N
    obtain ⟨i,hi,hp'⟩ := hsub p hp (max n N)
    exact ⟨i,(le_max_right _ _).trans hi, ((h i ((le_max_left _ _).trans hi)).2 p).mpr hp'⟩

theorem M06_liminf_of_operation (hd : 0 < d) (B : SuppliedMappedFamily Ω)
    (ell : ℝ) (hell : 0 < ell) (index : ℕ → ℕ) (hi : Tendsto index atTop atTop)
    (R : ∀ j, OneHostReplacement (B.mesh (index j)))
    (grade : ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ᶠ j in atTop,
      Λ*((R j).mesh.maxDiameter)^ν ≤ (R j).mesh.minDiameter) :
    Filter.liminf (meshLogRatio B ell) atTop = 1 :=
  (M06_liminf_iff hd B ell hell).mpr
    (M06_necessary B ell hell index hi R
      (fun i => Geometry.FixedChart.diameters_pos hd (B.mesh i)) grade)

theorem M06_liminf_iff_family (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) (ell : ℝ) (hell : 0 < ell) :
    Filter.liminf (meshLogRatio B ell) atTop = 1 ↔
      Nonempty (CofinalReplacementFamily B k hd ell) := by
  constructor
  · exact fun h => M06_sufficient hd k hk B N ell hell
      ((M06_liminf_iff (by omega) B ell hell).mp h)
  · rintro ⟨F⟩
    exact M06_liminf_of_operation (by omega) B ell hell F.index F.cofinal
      F.replace F.everyGrading

end RitzPk.Completion.Public
