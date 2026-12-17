import RitzPk.EdgesV9Table
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.PlanarV5.Regular.Reduce
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} {ι : Type} [Fintype ι]
variable {n : ι → V} {b : ι → ℝ}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
theorem extract (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ (s : Finset ι), s.Nonempty ∧ ∃ P : Polygon Ω s, P.Sides ∧
      ∀ i : s, P.n i = ‖n i‖⁻¹ • n i ∧ inner ℝ (n i) (P.p i) = b i ∧
        ∀ j : s, j ≠ i → b j < inner ℝ (n j) (P.p i) := by
  obtain ⟨s,hs,hc,hp⟩ := minimal h hne hb
  choose p h0 h1 using hp
  obtain ⟨P,hP,ht⟩ := table hc hne hb p h0 h1
  refine ⟨s,hs,P,hP,fun i => ⟨(ht i).1,?_⟩⟩
  rw [(ht i).2]
  exact ⟨h0 i,h1 i⟩

theorem appendix_A1 (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V)) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : BoundaryFittedMesh Ω), N.ShapeBound κ →
      ∀ (u : H01 Ω) (A : MatrixL2 Ω), WeakHessian u A → hessianSup A ≠ ⊤ →
      physicalEssentialSup Ω (u - meshRitz (by decide) Ω
        hb 1 N u) ≤
        ENNReal.ofReal (C * N.maxDiameter^2 * (1+|Real.log N.minDiameter|) *
          (hessianSup A).toReal) := by
  obtain ⟨s,hs,P,hP,_⟩ := extract h hne hb
  letI : Nonempty ↥s := hs.to_subtype
  exact Assembly.appendix_A1 P hP κ

theorem appendix_A1_area (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V)) (κ : ℝ) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : BoundaryFittedMesh Ω), N.ShapeBound κ →
      (∀ t : simplicialTopCells N.complex,
        c*N.maxDiameter^α ≤ volume.real (simplicialTopCellHull N.complex t)) →
      ∀ (u : H01 Ω) (A : MatrixL2 Ω), WeakHessian u A → hessianSup A ≠ ⊤ →
      physicalEssentialSup Ω (u - meshRitz (by decide) Ω
        hb 1 N u) ≤
        ENNReal.ofReal (C * N.maxDiameter^2 * (1+|Real.log N.maxDiameter|) *
          (hessianSup A).toReal) := by
  obtain ⟨s,hs,P,hP,_⟩ := extract h hne hb
  letI : Nonempty ↥s := hs.to_subtype
  exact Assembly.appendix_A1_area P hP κ hc α

end RitzPk.PlanarV5.Regular.Reduce
end
