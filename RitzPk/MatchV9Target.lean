import RitzPk.MatchV9Uniform
import RitzPk.BraidV9Lip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace RitzPk.FitV9.Tube.Fold.Match
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology NNReal ContDiff Distributions
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

structure Target (Ω : TopologicalSpace.Opens (E (n+1))) (q : ℕ) where
  R : FixedRealization Ω
  I : Grid.InitialReservoir R
  roots : Centered.Roots I
  affine : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)
  core : Set (E (n+1))
  opened : IsOpen core
  support : I.support ⊆ core
  inside : core ⊆ (Ω : Set (E (n+1)))
  P : ℕ → (E (n+1) ≃ₜ E (n+1))
  r : ℝ
  cost : ℝ≥0
  positive : 0 < (cost:ℝ)
  budget : ∃ (C a : ℝ) (b : ℝ≥0), 0 < C ∧ 0 < a ∧
    ∀ᶠ j in atTop, LipschitzWith cost (P j) ∧ LipschitzWith cost (P j).symm ∧
      EqOn (P j) id (ball 0 r)ᶜ ∧ EqOn (P j) id core ∧
      HasUniformLipschitzBoundary (P j '' (Ω : Set (E (n+1)))) a b ∧
      (∀ x, dist (P j x) x ≤ C * dyadic j) ∧
      ∀ T : RawSubdivision R, (∃ Q : Order T.mesh, ∀ i, T.parent i ≠ I.subdivision.parent I.cell →
        State.Direct roots.order j T Q i) →
        EqOn (P j) (NodalImage.nodal T.mesh q) (closure (Ω : Set (E (n+1))))

theorem target {m : ℕ} {O : TopologicalSpace.Opens (E (n+1))} {M : BoundaryFittedMesh O}
    {L : Layer Ω O M m} {A : Batch Ω L.G} (S : L.Start A) (h : Uniform S q) :
    ∃ V : Target Ω q, V.R = A.fixed ∧ HEq V.I S.I ∧ HEq V.roots S.roots := by
  obtain ⟨r,C,a,b,K,_,hC,ha,hK,he⟩ := h
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp he
  choose P hP using fun j => hj (max j₀ j) (le_max_left _ _)
  have hi := S.I.subdivision.physical_subset S.I.cell
  rw [S.parent] at hi
  refine ⟨⟨A.fixed,S.I,S.roots,by rw [S.parent]; exact S.affine,
    _,Ω.isOpen.inter O.isOpen,subset_inter S.I.support_inside (hi.trans S.inside),
    inter_subset_left,P,r,K,hK,C,a,b,hC,ha,?_⟩,rfl,HEq.rfl,HEq.rfl⟩
  filter_upwards [eventually_ge_atTop j₀] with j h
  have hw := hP j
  rw [max_eq_right h] at hw
  exact hw

end RitzPk.FitV9.Tube.Fold.Match
end
