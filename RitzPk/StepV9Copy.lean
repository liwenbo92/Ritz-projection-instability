import RitzPk.StepV9Metric
import RitzPk.StepV9Order
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry PersistentReference Set Metric
open RitzPk.FitV8.Step (full hull target site Subdivision lemma_G1_frame)
open scoped Classical
variable {d m a b : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
    {I : Grid.InitialReservoir R}

theorem shift_ne (hd : 0 < d) (I : Grid.InitialReservoir R) (m : ℕ) :
    shiftAt I m false ≠ shiftAt I m true := by
  intro h
  have he := macroReferenceMap_injective I.basis (sub_left_inj.mp h)
  have hx := congrFun he ⟨0,hd⟩
  simp [position,FitV8.Step.site] at hx
  linarith [dyadic_pos m]

theorem index_cell {N : ℕ} {hN : 0 < N} {O : PersistentReference.Order R.mesh}
    (G : Hybrid.Filling R.mesh O N hN)
    {i : Fin R.mesh.n} {K : Transition.Mesh d}
    (he : G.complex i = ReturnTransport.push (orderedReferenceBasis R.mesh O i) K)
    {s : Finset (Transition.Point d)} (hs : s ∈ K.faces) (hc : s.card = d+1) :
    let S := ReturnTransport.subgrid R G
    (S.mesh.T (ReturnTransport.index (R := R) G s hs hc he)).refCell =
      macroReferenceMap (orderedReferenceBasis R.mesh O i) '' hull s := by
  intro S
  rw [S.mesh.refSimplex,ReturnTransport.index_range (R := R) G he hs hc,
    hull,AffineMap.image_convexHull]

def points (I : Grid.InitialReservoir R) (m : ℕ) (t : Bool) (j : Fin (d+1)) :=
  shiftAt I m t + dyadic m • I.basis j

theorem copy_hull (X : Active I m) (t : Bool) :
    macroReferenceMap X.current '' target d a (if t then 2 else 0) =
      convexHull ℝ (range (points I (m+a) t)) := by
  let F := cutPhysicalSimilarity (shiftAt I (m+a) t) (dyadic (m+a)) (dyadic_pos _)
  have he : points I (m+a) t = F.toAffineMap ∘ I.basis := by
    funext j
    exact (cutPhysicalSimilarity_apply _ _ _ _).symm
  rw [he,Set.range_comp,← AffineMap.image_convexHull]
  rw [← macroReferenceMap_image_orderedUnitSimplex,target,image_image,image_image]
  apply image_congr
  intro x _
  exact (X.compose t x).trans (cutPhysicalSimilarity_apply _ _ _ _).symm

theorem copy_order (X : Active I m) (t : Bool) :
    StrictMono (referenceHeight X.subdivision.mesh X.order X.active ∘ points I (m+a) t) := by
  let H := referenceHeight X.subdivision.mesh X.order X.active
  have hH : StrictMono (H ∘ X.current) := by
    intro i j hij
    simpa only [H,Active.current,Function.comp_apply,referenceHeight_ordered_vertex] using
      orderedPhysicalVertex_strictMono X.subdivision.mesh X.order X.active hij
  intro i j hij
  let A := points I (m+a) t
  have h : A j - A i = dyadic a • (X.current j - X.current i) := by
    unfold A points
    rw [X.basis_eq,X.basis_eq,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
      ← smul_sub,← smul_sub,smul_smul,show dyadic (m+a) = dyadic a * dyadic m by
        unfold dyadic; rw [pow_add,mul_comm]]
  change H (A i) < H (A j)
  have he (x y : E d) : H.linear (x-y) = H x-H y := H.linearMap_vsub x y
  apply sub_pos.mp
  rw [← he,h,map_smul,he]
  exact mul_pos (dyadic_pos a) (sub_pos.mpr (hH hij))

end RitzPk.Completion.Public.PolynomialHistory.Centered
