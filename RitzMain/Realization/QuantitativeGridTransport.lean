import RitzMain.Realization.UniformNodalMeshMotion
import RitzMain.Realization.HostPerturbationGeometry
import RitzMain.Realization.AdmissibleRitzBackground
import RitzMain.Realization.SameSequenceAsymptotics
import RitzMain.Realization.ExactOrderedBackground
import RitzMain.Geometry.PhysicalSimilarityInradius
import RitzMain.Realization.PhysicalSupportedCellEnergy
import RitzMain.Realization.WeakPairMollification
import RitzMain.Analysis.BarycentricStiffness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Logic.Relation
import RitzMain.Analysis.H01Energy
import RitzMain.Suspension.SuspensionPhysicalVolumes
import RitzMain.Realization.StageFacetTraceRealization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import RitzMain.Realization.AffineNodalEssentialSup
import RitzMain.Realization.H01ExactUnitSmoothTransfer
import RitzMain.Realization.StageRetainedComparison

/-! Physical transport of a whole enclosing grid by one nodal homeomorphism. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.Collar
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped NNReal Classical

variable {d : ℕ}

set_option maxHeartbeats 1100000 in
theorem exists_uniform_movedGrid [NeZero d]
    (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (U : TopologicalSpace.Opens (E d)) (hU : closure (U : Set (E d)) = affineBasisHull b)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hR : R.faces.Finite)
    (hSpace : R.space = affineBasisHull b)
    (v : E d → E d) {A r a b₀ κ : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hV : ∀ z, ‖v z‖ ≤ A)
    (hBall : ∀ s : simplicialTopCells R, ∃ z, closedBall z r ⊆ simplicialTopCellHull R s)
    (hSupport : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ (U : Set (E d))) (hSmall : 2 * A / r ≤ 1 / 2)
    (hDiam : fullFacePhysicalDiamBounds R a b₀)
    (hShape : fullFacePhysicalShapeBound d R κ) :
    ∃ (f : E d ≃ₜ E d) (Q : _root_.Geometry.SimplicialComplex ℝ (E d)),
      Q.space = affineBasisHull b ∧ Q.faces.Finite ∧
      (∀ s ∈ Q.faces, ∃ t ∈ R.faces, s = t.image f) ∧
      (∀ t ∈ R.faces, ∀ z ∈ t, f z = z + v z) ∧
      fullFacePhysicalDiamBounds Q (a / 2) ((3 / 2) * b₀) ∧
      fullFacePhysicalShapeBound d Q (3 * κ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let e := vectorNodalInterpolant R v
  have hLip : LipschitzWith (1 / 2 : ℝ≥0) e :=
    vectorNodalInterpolant_uniform_lipschitz U R hR (hSpace.trans hU.symm) v hA hr hV hBall
      hSupport (by exact_mod_cast hSmall)
  obtain ⟨f, hf, hF, hInv⟩ := exists_halfLipschitz_ambientHomeomorph hLip
  have hAffine : IsFaceAffine R f := by
    apply isFaceAffine_of_topCells R hR b hSpace f.injective
    intro s
    refine ⟨AffineMap.id ℝ (E d) + vectorCellNodalAffine R v s, ?_⟩
    intro x hx
    rw [hf]
    change x + vectorNodalInterpolant R v x = _
    rw [vectorNodalInterpolant_on_cell R v s hx]
    rfl
  let Q := piecewiseAffineComplexImage R f f.injective hAffine
  have hFix : EqOn f id ((U : Set (E d))ᶜ) := by
    intro x hx
    change f x = x
    rw [hf]
    change x + vectorNodalInterpolant R v x = x
    rw [vectorNodalInterpolant_zero_outside R v U hSupport hx, Pi.zero_apply, add_zero]
  have hComp : f '' ((U : Set (E d))ᶜ) = ((U : Set (E d))ᶜ) := hFix.image_eq_self
  have hUimage : f '' (U : Set (E d)) = (U : Set (E d)) := by
    have h := Set.image_compl_eq (s := (U : Set (E d))) f.bijective
    rw [hComp] at h
    exact compl_injective h.symm
  have hQSpace : Q.space = affineBasisHull b := by
    rw [show Q.space = f '' R.space from piecewiseAffineComplexImage_space R f f.injective hAffine,
      hSpace, ← hU, f.image_closure, hUimage]
  have hVtx (t : Finset (E d)) (ht : t ∈ R.faces) (z : E d) (hz : z ∈ t) :
      f z = z + v z := by
    obtain ⟨s, hs, hts, hc⟩ := finite_complex_face_contained_full_face_of_open_closure R hR
      (U : Set (E d)) U.isOpen (hSpace.trans hU.symm) ht
    let s' : simplicialTopCells R :=
      ⟨s, hs, by simpa only [E, finrank_euclideanSpace_fin] using hc⟩
    rw [hf]
    change z + vectorNodalInterpolant R v z = z + v z
    rw [vectorNodalInterpolant_at_vertex R v s' (hts hz)]
  have hClass (s : Finset (E d)) (hs : s ∈ Q.faces) :
      ∃ t ∈ R.faces, s = t.image f := by
    rw [show Q.faces = (fun s : Finset (E d) => s.image f) '' R.faces from rfl] at hs
    exact ⟨hs.choose, hs.choose_spec.1, hs.choose_spec.2.symm⟩
  have hBounds (s : Finset (E d)) (hs : s ∈ Q.faces) (hc : s.card = d + 1) :
      let S := convexHull ℝ (s : Set (E d))
      a / 2 ≤ diam S ∧ diam S ≤ (3 / 2) * b₀ ∧ 0 < physicalInradius S ∧
        diam S / physicalInradius S ≤ 3 * κ := by
    obtain ⟨t, ht, rfl⟩ := hClass s hs
    have htc : t.card = d + 1 := by rwa [Finset.card_image_of_injective _ f.injective] at hc
    let T := convexHull ℝ (t : Set (E d))
    have hTne : T.Nonempty := by
      obtain ⟨y, hy⟩ := R.nonempty_of_mem_faces ht
      exact ⟨y, subset_convexHull ℝ (t : Set (E d)) hy⟩
    have hTb : Bornology.IsBounded T := (t.finite_toSet.isCompact_convexHull ℝ).isBounded
    obtain ⟨hlo, hhi, hrad⟩ := host_perturbation_diam_inradius f hF hInv hTne hTb
    rw [hAffine.hull_image ht]
    obtain ⟨hDlo, hDhi⟩ := hDiam t ht htc
    obtain ⟨hρ, hRatio⟩ := hShape t ht htc
    have hρ' : 0 < physicalInradius (f '' T) := (half_pos hρ).trans_le hrad
    refine ⟨(div_le_div_of_nonneg_right hDlo (by norm_num)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_left hDhi (by norm_num)), hρ', ?_⟩
    calc
      diam (f '' T) / physicalInradius (f '' T) ≤
          ((3 / 2) * diam T) / physicalInradius (f '' T) :=
        div_le_div_of_nonneg_right hhi hρ'.le
      _ ≤ ((3 / 2) * diam T) / (physicalInradius T / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hρ) hrad
      _ = 3 * (diam T / physicalInradius T) := by ring
      _ ≤ 3 * κ := mul_le_mul_of_nonneg_left hRatio (by norm_num)
  exact ⟨f, Q, hQSpace, piecewiseAffineComplexImage_finite_faces R f f.injective hAffine hR,
    hClass, hVtx, fun s hs hc => ⟨(hBounds s hs hc).1, (hBounds s hs hc).2.1⟩,
    fun s hs hc => (hBounds s hs hc).2.2⟩

end RitzMain.Geometry.Collar
