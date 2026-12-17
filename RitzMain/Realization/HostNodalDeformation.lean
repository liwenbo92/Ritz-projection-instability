import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Geometry.NearIdentity
import RitzMain.Analysis.BarycentricStiffness

/-! Small collar vertex perturbations as actual ambient Lipschitz fields. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set
open scoped NNReal BigOperators Classical

variable {d : ℕ}

theorem physicalNodalInterpolant_lipschitzOn_convex_topCellUnion
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hconvex : Convex ℝ (⋃ s : simplicialTopCells R, simplicialTopCellHull R s))
    (v : E d → ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (physicalNodalInterpolant R v)
      (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) := by
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  have hcont : ContinuousOn (physicalNodalInterpolant R v)
      (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) :=
    (locallyFinite_of_finite (simplicialTopCellHull R)).continuousOn_iUnion
      (fun s => (simplicialTopCellHull_isCompact R s).isClosed)
      (fun s => (physicalCellNodalAffine R v s).continuous_of_finiteDimensional.continuousOn.congr
        (physicalNodalInterpolant_on_cell R v s))
  let a : simplicialTopCells R → E d →ᴬ[ℝ] ℝ := fun s =>
    ⟨physicalCellNodalAffine R v s, (physicalCellNodalAffine R v s).continuous_of_finiteDimensional⟩
  exact RitzMain.Geometry.Suspension.finiteAffineSelection_lipschitzOn_convex a hconvex hcont
    (fun x hx => by
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨s, physicalNodalInterpolant_on_cell R v s hs⟩)

theorem physical_topCellUnion_eq_simplexHull
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b) :
    (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) = affineBasisHull b := by
  have hdense : R.space ⊆ closure (interior R.space) := by
    rw [hspace]
    exact affineBasisHull_subset_closure_interior b
  have hcover := RitzMain.Geometry.Collar.finite_complex_space_eq_union_full_faces_of_dense_space
    R hfinite hdense
  rw [hspace] at hcover
  ext x
  rw [hcover, mem_iUnion, mem_iUnion₂]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.val, ⟨s.property.1, ?_⟩, hs⟩
    simpa only [E, finrank_euclideanSpace_fin] using s.property.2
  · rintro ⟨s, hs, hx⟩
    exact ⟨⟨s, hs.1, by simpa only [E, finrank_euclideanSpace_fin] using hs.2⟩, hx⟩

theorem exists_nodalHat_global_extensions_on_simplex
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b) :
    ∃ (L : Fin (d + 1) → ℝ≥0) (hat : Fin (d + 1) → E d → ℝ),
      (∀ i, LipschitzWith (L i) (hat i)) ∧
      ∀ i (s : simplicialTopCells R), EqOn (hat i)
        (physicalCellNodalAffine R (fun z => if z = b i then 1 else 0) s)
        (simplicialTopCellHull R s) := by
  classical
  have hcover := physical_topCellUnion_eq_simplexHull R hfinite b hspace
  have hconvex : Convex ℝ (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) := by
    rw [hcover]
    exact convex_convexHull ℝ _
  have h (i : Fin (d + 1)) : ∃ (L : ℝ≥0) (hat : E d → ℝ), LipschitzWith L hat ∧
      EqOn (physicalNodalInterpolant R (fun z => if z = b i then 1 else 0)) hat
        (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) := by
    obtain ⟨L, hL⟩ := physicalNodalInterpolant_lipschitzOn_convex_topCellUnion R hfinite hconvex
      (fun z => if z = b i then 1 else 0)
    obtain ⟨hat, hhat, hEq⟩ := hL.extend_real
    exact ⟨L, hat, hhat, hEq⟩
  choose L hat hLip hEq using h
  refine ⟨L, hat, hLip, ?_⟩
  intro i s x hx
  exact (hEq i (mem_iUnion.mpr ⟨s, hx⟩)).symm.trans
    (physicalNodalInterpolant_on_cell R _ s hx)

theorem exists_small_ambient_nodal_displacement
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (d + 1) → E d, (∀ i, ‖p i - b i‖ ≤ ε) →
      ∃ e : E d → E d,
        LipschitzWith (1 / 2 : ℝ≥0) e ∧
        (∀ (s : simplicialTopCells R) (x : E d), x ∈ s.val →
          e x = ∑ i, if x = b i then p i - b i else 0) ∧
        ∀ s : simplicialTopCells R, ∃ a : E d →ᵃ[ℝ] E d, EqOn e a (simplicialTopCellHull R s) := by
  classical
  obtain ⟨C, hat, hC, hhat⟩ := exists_nodalHat_global_extensions_on_simplex R hfinite b hspace
  let L : ℝ := ∑ i, (C i : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => (C i).coe_nonneg)
  let ε : ℝ := 1 / (4 * (L + 1))
  have hd : 0 < 4 * (L + 1) := by positivity
  have hε : 0 < ε := div_pos one_pos hd
  have hLε : L * ε ≤ 1 / 2 := by
    change L * (1 / (4 * (L + 1))) ≤ 1 / 2
    rw [mul_one_div]
    exact (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨ε, hε, fun p hp => ?_⟩
  let e (x : E d) := ∑ i, hat i x • (p i - b i)
  refine ⟨e, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc
      ‖e x - e y‖ = ‖∑ i, (hat i x • (p i - b i) - hat i y • (p i - b i))‖ := by
        simp only [e, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖hat i x • (p i - b i) - hat i y • (p i - b i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, (C i : ℝ) * ‖x - y‖ * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_smul, norm_smul]
        exact mul_le_mul ((hC i).norm_sub_le x y) (hp i) (norm_nonneg _)
          (mul_nonneg (C i).coe_nonneg (norm_nonneg _))
      _ = (L * ε) * ‖x - y‖ := by
        simp only [L, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hLε (norm_nonneg _)
  · intro s x hx
    have hxH : x ∈ simplicialTopCellHull R s := subset_convexHull ℝ _ hx
    apply Finset.sum_congr rfl
    intro i _
    rw [hhat i s hxH, physicalCellNodalAffine_at_vertex R _ s hx]
    split_ifs <;> simp
  · intro s
    let A (i : Fin (d + 1)) : E d →ᵃ[ℝ] E d :=
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (p i - b i)).toAffineMap.comp
        (physicalCellNodalAffine R (fun z => if z = b i then 1 else 0) s)
    refine ⟨∑ i, A i, fun x hx => ?_⟩
    have hsum (T : Finset (Fin (d + 1))) : (∑ i ∈ T, A i) x = ∑ i ∈ T, A i x := by
      induction T using Finset.induction_on with
      | empty => rfl
      | insert i T hi hT =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change A i x + (∑ j ∈ T, A j) x = A i x + ∑ j ∈ T, A j x
        rw [hT]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    change hat i x • (p i - b i) =
      (physicalCellNodalAffine R (fun z => if z = b i then 1 else 0) s) x • (p i - b i)
    rw [hhat i s hx]

end RitzMain.Analysis.Sobolev
