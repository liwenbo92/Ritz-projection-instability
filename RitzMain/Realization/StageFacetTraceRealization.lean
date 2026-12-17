import RitzMain.Suspension.EdgeSplitCoverage
import RitzMain.Geometry.SimplexFaceCut
import RitzMain.Geometry.SupportingFaceCover
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import RitzMain.Geometry.SimplicialComplexFromCells
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RitzMain.Analysis.BarycentricStiffness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Logic.Relation
import RitzMain.Geometry.EuclideanSimilarityEnergy
import RitzMain.Geometry.ConeHullGeometry
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Determinant
import RitzMain.Realization.SimplexFacetPrism
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Data.Fintype.EquivFin

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

variable {m : ℕ}

theorem exists_topCellFacetBasis
    (R : _root_.Geometry.SimplicialComplex ℝ (E (m + 1))) (s : simplicialTopCells R)
    (p : Fin (m + 1) → E (m + 1)) (hp : Function.Injective p) (hs : ∀ i, p i ∈ s.val) :
    ∃ B : AffineBasis (Option (Fin (m + 1))) ℝ (E (m + 1)),
      range B = (s.val : Set (E (m + 1))) ∧ ∀ i, B (some i) = p i := by
  classical
  let k : Fin (m + 1) → ↥s.val := fun i => ⟨p i, hs i⟩
  have hk : Function.Injective k := fun _ _ h => hp (congrArg Subtype.val h)
  have hnot : ¬ Function.Surjective k := by
    intro h
    have hc := Fintype.card_le_of_surjective k h
    rw [Fintype.card_coe, Fintype.card_fin, s.property.2] at hc
    omega
  obtain ⟨v, hv⟩ := not_forall.mp hnot
  let f : Option (Fin (m + 1)) → ↥s.val := fun o => o.elim v k
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some j => exact (hv ⟨j, hab.symm⟩).elim
    | some i =>
        cases b with
        | none => exact (hv ⟨i, hab⟩).elim
        | some j => exact congrArg some (hk hab)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [s.property.2]⟩
  have hi : AffineIndependent ℝ (fun i => (f i : E (m + 1))) :=
    (R.indep s.property.1).comp_embedding ⟨f, hf⟩
  let B : AffineBasis (Option (Fin (m + 1))) ℝ (E (m + 1)) :=
    ⟨_, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩
  refine ⟨B, ?_, fun _ => rfl⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (f i).property
  · intro hx
    obtain ⟨i, hi⟩ := hb.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

end RitzMain.Analysis.Sobolev
