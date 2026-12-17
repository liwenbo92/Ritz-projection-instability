import RitzPk.IntrinsicInverseOpen
import RitzPk.Completion.Geometry.SuppliedFamilyInteriorHosts

/-!
# Every relative facet interior accumulates at its vertices
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Move precisely the weight at b to a. This procedure maps an
interior point to a point in the open facet opposite b. -/
def collapse (A : AffineBasis (Fin (d+1)) ℝ (E d)) (a b : Fin (d+1)) (x : E d) :=
  A.coord b x • (A a-A b) + x

theorem collapse_coord (A : AffineBasis (Fin (d+1)) ℝ (E d)) (a b j : Fin (d+1)) (x : E d) :
    A.coord j (collapse A a b x) =
      A.coord b x * ((if j = a then 1 else 0)-(if j = b then 1 else 0)) + A.coord j x := by
  have he : (A.coord j).linear (A a-A b) = A.coord j (A a)-A.coord j (A b) :=
    (A.coord j).linearMap_vsub _ _
  simpa only [collapse,vadd_eq_add,map_smul,smul_eq_mul,he,AffineBasis.coord_apply] using!
    (A.coord j).map_vadd x (A.coord b x • (A a-A b))

theorem collapse_facet (A : AffineBasis (Fin (d+1)) ℝ (E d))
    {a b : Fin (d+1)} (hab : b ≠ a) {x : E d}
    (hx : x ∈ interior (convexHull ℝ (range A))) :
    collapse A a b x ∈ convexHull ℝ (range A) ∧
    collapse A a b x ∉ interior (convexHull ℝ (range A)) ∧
    ∀ j, j ≠ b → 0 < A.coord j (collapse A a b x) := by
  have hI : ∀ j, 0 < A.coord j x := by simpa only [A.interior_convexHull,mem_setOf_eq] using hx
  have hb : A.coord b (collapse A a b x) = 0 := by
    rw [collapse_coord,if_neg hab,if_pos rfl]
    ring
  have hj (j) (h : j ≠ b) : 0 < A.coord j (collapse A a b x) := by
    rw [collapse_coord,if_neg h,sub_zero]
    split_ifs
    · exact add_pos (mul_pos (hI b) zero_lt_one) (hI j)
    · simpa only [mul_zero,zero_add] using (hI j)
  refine ⟨?_,?_,hj⟩
  · rw [A.convexHull_eq_nonneg_coord]
    intro j
    by_cases h : j = b
    · exact (h.symm ▸ hb.ge)
    · exact (hj j h).le
  · rw [A.interior_convexHull]
    exact fun h => (h b).ne' hb

theorem exists_facet (R : Frame Ω) (i : Fin R.mesh.n) (a b : Fin (d+1)) (hab : b ≠ a)
    (ha : physicalVertex R.mesh i a ∈ (Ω : Set (E d))) :
    ∃ z ∈ (R.mesh.T i).refCell, z ∉ interior (R.mesh.T i).refCell ∧
      (R.mesh.T i).forward z ∈ (Ω : Set (E d)) ∧
      ∀ j, j ≠ b → 0 < (referenceBasis R.mesh i).coord j z := by
  let A := referenceBasis R.mesh i
  obtain ⟨f,L,hf,hL,_⟩ := Geometry.Intrinsic.forward_extension (R.mesh.T i) (R.chartBiLipschitz i)
  have hc : Continuous (collapse A a b) :=
    ((A.coord b).continuous_of_finiteDimensional.smul continuous_const).add continuous_id
  have hvertex : collapse A a b (A a) = A a := by
    rw [collapse,A.coord_apply_ne hab,zero_smul,zero_add]
  have hne : A a ∈ closure (interior (R.mesh.T i).refCell) := by
    rw [show closure (interior (R.mesh.T i).refCell) = (R.mesh.T i).refCell from
      Geometry.FixedHost.referenceOpen_closure R.mesh i]
    exact reference_vertex_mem _ _ a
  have ho := Ω.isOpen.preimage (hL.continuous.comp hc)
  have hmem : A a ∈ (f ∘ collapse A a b) ⁻¹' (Ω : Set (E d)) := by
    rw [mem_preimage,Function.comp_apply,hvertex,hf (show A a ∈ (R.mesh.T i).refCell from reference_vertex_mem R.mesh i a)]
    exact ha
  obtain ⟨x,hfx,hx⟩ := mem_closure_iff.mp hne _ ho hmem
  rw [← referenceBasis_hull R.mesh i] at hx ⊢
  obtain ⟨h₁,h₂,h₃⟩ := collapse_facet A hab hx
  refine ⟨_,h₁,h₂,?_,h₃⟩
  rw [← hf (show collapse A a b x ∈ (R.mesh.T i).refCell by
    rw [← referenceBasis_hull R.mesh i]
    exact h₁)]
  exact hfx

end RitzPk.Completion.IntrinsicApproximation
