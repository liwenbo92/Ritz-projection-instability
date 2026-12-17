import RitzPk.StrongInstability

/-!
# Arbitrarily small meshes violating every logarithmic bound

This is a consequence of the full affine sequence theorem. The same
unit input defeats both the proposed projection bound and the proposed
error bound, with a common shape bound for all grading requests.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

private theorem sup_sub_le (u v : H01 Ω) :
    physicalEssentialSup Ω (u-v) ≤ physicalEssentialSup Ω u + physicalEssentialSup Ω v := by
  unfold physicalEssentialSup
  rw [map_sub]
  refine le_trans (le_of_eq (eLpNorm_congr_ae
    ((Lp.coeFn_sub (H01_value Ω u) (H01_value Ω v)).filter_mono
      (ae_mono Measure.restrict_le_self)))) ?_
  exact eLpNorm_sub_le (Lp.aestronglyMeasurable _).restrict
    (Lp.aestronglyMeasurable _).restrict le_top

theorem unit_error_lower (u v : H01 Ω)
    (hu : physicalEssentialSup Ω u = 1) (hv : physicalEssentialSup Ω v ≠ ⊤) :
    physicalEssentialSup Ω (u - v) ≠ ⊤ ∧
    (physicalEssentialSup Ω v).toReal ≤ 1 + (physicalEssentialSup Ω (u - v)).toReal := by
  have hu' : physicalEssentialSup Ω u ≠ ⊤ := by rw [hu]; exact ENNReal.one_ne_top
  have he := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu',hv⟩) (sup_sub_le u v)
  refine ⟨he,?_⟩
  have h := sup_sub_le u (u-v)
  rw [sub_sub_cancel] at h
  have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu',he⟩) h
  rwa [ENNReal.toReal_add hu' he, hu, ENNReal.toReal_one] at hc

/-- For any proposed constant and log exponent one can violate both
bounds on arbitrarily fine meshes, with the same nonnegative unit test.
In dimensions at least three the input can also have arbitrarily small
Dirichlet norm. The compact support set and shape bound are fixed first. -/
theorem logCounterexample (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (initial : BoundaryFittedMesh Ω) (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ (K : Set (E d)) (κ : ℝ), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧ 0 < κ ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ p C ε : ℝ, 0 < ε →
    ∃ (M : BoundaryFittedMesh Ω) (W : TestFunction Ω ℝ ⊤),
      M.ShapeBound κ ∧ M.maxDiameter < ε ∧ 0 < M.minDiameter ∧
      Λ * M.maxDiameter ^ ν ≤ M.minDiameter ∧ tsupport (W : E d → ℝ) ⊆ K ∧
      (∀ x, 0 ≤ W x) ∧ eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1 ∧
      (3 ≤ d → ‖H01_gradient Ω (H01_test Ω W)‖ < ε) ∧
      let u := H01_test Ω W
      let v := meshRitz hd Ω hΩ k M u
      let L := 1 + |Real.log (M.minDiameter / ell)|
      physicalEssentialSup Ω v ≠ ⊤ ∧ physicalEssentialSup Ω (u - v) ≠ ⊤ ∧
      C * L ^ p < (physicalEssentialSup Ω v).toReal ∧
      C * L ^ p < (physicalEssentialSup Ω (u - v)).toReal := by
  obtain ⟨K, c, γ, κ, E₀, hK, hsub, _, _, hκ, _, get⟩ :=
    strongInstability hd Ω hΩ hne initial k hk ell hell
  refine ⟨K,κ,hK,hsub,hκ,?_⟩
  intro Λ ν hΛ hν p C ε hε
  obtain ⟨M,W,B,_,hshape,hsupp,hpos,hone,hfine,hmin,hgrade,_,hfinite,_,henergy,hlog,_⟩ :=
    get Λ ν hΛ hν
  have hdecay : Tendsto (fun j : ℕ => E₀ * (1/2 : ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul E₀
  obtain ⟨j,hj,hh,hg,hp,hzero⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hfine.eventually (gt_mem_nhds hε)).and
    ((hdecay.eventually (gt_mem_nhds hε)).and
    (((hlog p).eventually (eventually_gt_atTop (2*C))).and
      ((hlog 0).eventually (eventually_gt_atTop 2)))))).exists
  refine ⟨M j,W j,hshape j,hh,hmin j hj,hgrade j hj,hsupp j,hpos j,hone j,
    fun hd3 => (henergy hd3 j hj).trans_lt hg,?_⟩
  have hw : physicalEssentialSup Ω (H01_test Ω (W j)) = 1 := by
    have h : (H01_value Ω (H01_test Ω (W j)) : E d → ℝ) =ᵐ[volume] W j :=
      testPairLinear_value_ae Ω (W j)
    exact (eLpNorm_congr_ae (h.filter_mono (ae_mono Measure.restrict_le_self))).trans (hone j)
  obtain ⟨herr,htri⟩ := unit_error_lower _ _ hw (hfinite j)
  refine ⟨hfinite j,herr,?_,?_⟩ <;>
    simp only [Real.rpow_zero, div_one] at hzero <;>
    have hx := (lt_div_iff₀ (Real.rpow_pos_of_pos
      (by positivity : 0 < 1 + |Real.log ((M j).minDiameter / ell)|) p)).mp hp <;>
    linarith only [hx,htri,hzero]

open Completion

/-- Every physical family, including one with varying inner domains,
has the same super-logarithmic divergence for its projection error.
Here the error and its norm are taken on the actual domain of each stage. -/
theorem error_all_real_log_powers {k : ℕ} {hd : 2 ≤ d} {sign : SourceSign}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ} (F : StrongFamily Ω k hd sign C ell Λ ν)
    (p : ℝ) :
    Tendsto (fun J =>
      let T := (F.stage J).trial
      let u := H01_test T.D (F.source J)
      (physicalEssentialSup T.D (u - T.ritz hd u)).toReal /
        (logScale ell (F.stage J).minimum)^p) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [(F.all_real_log_powers p).eventually (eventually_ge_atTop (2*A)),
    (F.all_real_log_powers 0).eventually (eventually_ge_atTop 2)] with J hp hzero
  let T := (F.stage J).trial
  let u := H01_test T.D (F.source J)
  have hu : physicalEssentialSup T.D u = 1 := by
    have hw : (H01_value T.D u : E d → ℝ) =ᵐ[volume] F.source J :=
      testPairLinear_value_ae T.D (F.source J)
    exact (eLpNorm_congr_ae (hw.filter_mono (ae_mono Measure.restrict_le_self))).trans
      (F.sourceUnit J)
  have htri := (unit_error_lower u (T.ritz hd u) hu (F.finite_output J)).2
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le
    (logScale_ge_one ell (F.stage J).minimum)) p
  simp only [Real.rpow_zero, div_one] at hzero
  have hx := (le_div_iff₀ hpos).mp hp
  apply (le_div_iff₀ hpos).mpr
  change (physicalEssentialSup T.D (T.ritz hd u)).toReal ≤
    1 + (physicalEssentialSup T.D (u - T.ritz hd u)).toReal at htri
  change 2 ≤ (physicalEssentialSup T.D (T.ritz hd u)).toReal at hzero
  change 2 * A * _ ≤ (physicalEssentialSup T.D (T.ritz hd u)).toReal at hx
  linarith only [hx,htri,hzero]

end RitzPk
