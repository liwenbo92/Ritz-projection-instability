import RitzPk.Completion.Public.PolynomialTaylorBounds

/-!
# The affine alternative on a raw child

For positive interpolation degree the polynomial agrees with the affine
representative everywhere. Only a single interior point of the raw
simplex is needed to bound its constant derivative by the parent chart
bound. No derivative of the original extension at the boundary is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

private theorem affine_derivative (a : E d →ᵃ[ℝ] E d) :
    fderiv ℝ a = fun _ => a.linear.toContinuousLinearMap := by
  have h : (a : E d → E d) = fun y => a 0 + a.linear.toContinuousLinearMap y := by
    funext y
    change a y = a 0 + a.linear y
    simpa only [Pi.add_apply, add_comm] using congrFun a.decomp y
  funext x
  rw [h]
  exact (a.linear.toContinuousLinearMap.hasFDerivAt.const_add (a 0)).fderiv

private theorem constant_higher_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (v : V) (x : E d) :
    iteratedFDeriv ℝ (n+1) (fun _ : E d => v) x = 0 := by
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply]

theorem affine_higher_zero (a : E d →ᵃ[ℝ] E d) {j : ℕ} (hj : 2 ≤ j) (x : E d) :
    iteratedFDeriv ℝ j a x = 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
  rw [hn,Nat.add_comm 2 n]
  change iteratedFDeriv ℝ (n+1+1) a x = 0
  rw [iteratedFDeriv_succ_eq_comp_right, affine_derivative, Function.comp_apply,
    constant_higher_zero]
  exact (continuousMultilinearCurryRightEquiv' ℝ (n+1) (E d) (E d)).symm.toLinearEquiv.map_zero

/-- The same estimate at every positive derivative order, including for an
affine child of a chart which is curved elsewhere. -/
theorem affine_child_jets {R : FixedRealization Ω} (S : RawSubdivision R)
    (i : Fin S.mesh.n) (a : E d →ᵃ[ℝ] E d)
    (ha : EqOn (S.mesh.T i).forward a (S.mesh.T i).refCell)
    (j : ℕ) (hj : 1 ≤ j) (x : E d) :
    ‖iteratedFDeriv ℝ j a x‖ ≤ commonChartBound R := by
  rcases eq_or_lt_of_le hj with h|h
  · subst j
    have hi : (interior (S.mesh.T i).refCell).Nonempty := by
      rw [← FixedChart.referenceBasis_hull]
      exact affineBasisHull_interior_nonempty (FixedChart.referenceBasis S.mesh i)
    obtain ⟨z,hz⟩ := hi
    have hl : LipschitzOnWith ⟨commonChartBound R,(commonChartBound_pos R).le⟩
        a (S.mesh.T i).refCell := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      rw [← ha hu, ← ha hv, S.forward_eq i]
      exact ((common_biLipschitz R (S.parent i)).2 u (S.referenceInto i hu)
        v (S.referenceInto i hv)).2
    have hb : ‖fderiv ℝ a z‖ ≤ commonChartBound R :=
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hz) hl
    rw [norm_iteratedFDeriv_one, affine_derivative]
    rw [affine_derivative] at hb
    exact hb
  · rw [affine_higher_zero a h, norm_zero]
    exact (commonChartBound_pos R).le

/-- Zero interpolation residual on the closed child and the unscaled
raw-coordinate bound needed before applying `forward_scale`. -/
theorem affine_error {R : FixedRealization Ω} (S : RawSubdivision R)
    (i : Fin S.mesh.n) (hq : 0 < q) (hf : S.mesh.WholeMapAffine i) :
    EqOn (poly S.mesh q i) (S.mesh.T i).forward (S.mesh.T i).refCell ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (S.mesh.T i).refCell,
        ‖iteratedFDeriv ℝ j (poly S.mesh q i) x‖ ≤ commonChartBound R := by
  obtain ⟨a,ha⟩ := hf
  rw [poly_affine S.mesh hq i a ha]
  exact ⟨ha.symm,fun j hj _ x _ => affine_child_jets S i a ha j hj x⟩

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
