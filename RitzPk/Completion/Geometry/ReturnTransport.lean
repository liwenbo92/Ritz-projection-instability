import RitzPk.Completion.Geometry.HybridGrid
import RitzPk.Completion.Geometry.TransitionRank
import RitzPk.Completion.Geometry.TransitionShape

/-!
# Transport of the ordered reference chamber to a single active cell

An endpoint test on a collection of boundary vertices would be ambiguous
at corners. We pull each actual face of the filling back through the fixed
affine chart, then apply the reference rim equality on that face.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.ReturnTransport
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical
local instance (priority := high) returnTransportDecEq {d : ℕ} : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def standard (d : ℕ) := orderedUnitSimplex (Equiv.refl (Fin d))

theorem proper (M : MappedMesh D) (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hs : s ≠ Finset.univ) :
    M.referenceFace i s ⊆ frontier (M.T i).refCell := by
  let b := FixedChart.referenceBasis M i
  have hu : s.image b ⊆ basisCellVertices b := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩
  have hne : s.image b ≠ basisCellVertices b := by
    intro h
    apply hs
    apply Finset.eq_univ_of_forall
    intro a
    have ha : b a ∈ s.image b := by
      rw [h,basisCellVertices]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp ha
    exact b.ind.injective hja ▸ hj
  have h := simplex_finset_vertex_face_subset_frontier b _ hu hne
  rw [Finset.coe_image] at h
  rw [M.refSimplex i]
  exact h

def push (B : AffineBasis (Fin (d+1)) ℝ (E d)) (K : Transition.Mesh d) :=
  simplicialComplexAffineImage K (macroReferenceMap B) (macroReferenceMap_injective B)

theorem push_space (B : AffineBasis (Fin (d+1)) ℝ (E d)) {K : Transition.Mesh d}
    (hK : K.space = standard d) : (push B K).space = affineBasisHull B := by
  rw [push,simplicialComplexAffineImage_space,hK]
  exact macroReferenceMap_image_orderedUnitSimplex B

theorem push_finite (B : AffineBasis (Fin (d+1)) ℝ (E d)) {K : Transition.Mesh d}
    (hf : K.faces.Finite) : (push B K).faces.Finite :=
  simplicialComplexAffineImage_finite_faces _ _ _ hf

theorem pull_frontier (B : AffineBasis (Fin (d+1)) ℝ (E d))
    {x : Transition.Point d} (hx : macroReferenceMap B x ∈ frontier (affineBasisHull B)) :
    x ∈ frontier (standard d) := by
  let A := macroReferenceEquiv B
  let e : Transition.Point d ≃ₜ E d := {
    toEquiv := A.toEquiv
    continuous_toFun := A.toAffineMap.continuous_of_finiteDimensional
    continuous_invFun := A.symm.toAffineMap.continuous_of_finiteDimensional }
  have he : e '' standard d = affineBasisHull B :=
    macroReferenceMap_image_orderedUnitSimplex B
  have h : e x ∈ frontier (affineBasisHull B) := hx
  rw [← he,← e.image_frontier] at h
  obtain ⟨y,hy,heq⟩ := h
  exact e.injective heq ▸ hy

variable (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n)
    (N : ℕ) (hN : 0 < N) (K : Transition.Mesh d)

def mixed (hf : K.faces.Finite) (hK : K.space = standard d)
    (hr : restrictComplex K (frontier (standard d)) =
      restrictComplex (orderedGridReferenceComplex N hN) (frontier (standard d))) :
    Hybrid.Filling M O N hN := by
  let B := orderedReferenceBasis M O i
  refine Hybrid.Filling.single M O N hN i (push B K) (push_finite B hf)
    ((push_space B hK).trans (orderedReferenceBasis_hull M O i)) ?_
  intro s hs t ht hts
  obtain ⟨u,hu,rfl⟩ := (simplicialComplexAffineImage_mem_faces K
    (macroReferenceMap B) (macroReferenceMap_injective B) t).mp ht
  have h : u ∈ (restrictComplex K (frontier (standard d))).faces := by
    refine ⟨hu,?_⟩
    intro x hx
    apply pull_frontier B
    rw [show affineBasisHull B = _ from orderedReferenceBasis_hull M O i]
    exact proper M i s hs (hts (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  rw [hr] at h
  exact (macroGridComplex_mem_faces B N hN _).mpr ⟨u,h.1,rfl⟩

variable (hf : K.faces.Finite) (hK : K.space = standard d)
    (hr : restrictComplex K (frontier (standard d)) =
      restrictComplex (orderedGridReferenceComplex N hN) (frontier (standard d)))

theorem central :
    (mixed M O i N hN K hf hK hr).complex i = push (orderedReferenceBasis M O i) K := by
  unfold mixed
  apply Hybrid.Filling.single_host

theorem exterior (j : Fin M.n) (hj : j ≠ i) :
    (mixed M O i N hN K hf hK hr).complex j =
      macroGridComplex (orderedReferenceBasis M O j) N hN := by
  unfold mixed
  apply Hybrid.Filling.single_other
  exact hj

end RitzPk.Completion.Geometry.PersistentReference.ReturnTransport
