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

/-! A fixed enclosing simplex and its actual globally conforming dyadic grids. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.Collar
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry.OrderedRefinement AffineInterpolation
open scoped Pointwise

variable {d : ℕ}

theorem exists_simplex_enclosing_bounded (S : Set (E d)) (hS : Bornology.IsBounded S) :
    ∃ b : AffineBasis (Fin (d + 1)) ℝ (E d), S ⊆ interior (affineBasisHull b) := by
  obtain ⟨b₀⟩ : Nonempty (AffineBasis (Fin (d + 1)) ℝ (E d)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
  let c := centeredMacroBasis b₀
  have h₀ : (0 : E d) ∈ interior (affineBasisHull c) :=
    zero_mem_interior_centeredMacroBasis b₀
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds h₀)
  obtain ⟨M, hM⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hS
  let L := (|M| + 1) / r
  have hL : 0 < L := by dsimp only [L]; positivity
  let b := scaledTranslatedBasis c (0 : E d) L hL
  have hRange : range b = L • range c := by
    ext x
    simp only [mem_range, b, scaledTranslatedBasis_apply, zero_add, mem_smul_set]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨c i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hHull : affineBasisHull b = L • affineBasisHull c := by
    rw [affineBasisHull, hRange, convexHull_smul]
    rfl
  refine ⟨b, fun x hx => ?_⟩
  rw [hHull, interior_smul₀ hL.ne']
  refine ⟨L⁻¹ • x, hBall ?_, smul_inv_smul₀ hL.ne' x⟩
  have hxM : ‖x‖ < M := by simpa only [mem_ball, dist_zero_right] using hM hx
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  rw [inv_mul_eq_div, div_lt_iff₀ hL]
  have hLR : r * L = |M| + 1 := by
    dsimp only [L]
    rw [mul_div_cancel₀ _ hr.ne']
  linarith [le_abs_self M]

def dyadicResolution (m : ℕ) : ℕ := 2 ^ m

theorem dyadicResolution_pos (m : ℕ) : 0 < dyadicResolution m :=
  pow_pos (by norm_num) _

theorem dyadicResolution_inv (m : ℕ) : (dyadicResolution m : ℝ)⁻¹ = dyadic m := by
  simp only [dyadicResolution, Nat.cast_pow, Nat.cast_ofNat, dyadic, one_div, inv_pow]

def enclosingDyadicGrid (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (m : ℕ) :
    _root_.Geometry.SimplicialComplex ℝ (E d) :=
  macroGridComplex b (dyadicResolution m) (dyadicResolution_pos m)

theorem enclosingDyadicGrid_space (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (m : ℕ) :
    (enclosingDyadicGrid b m).space = affineBasisHull b :=
  macroGridComplex_space b (dyadicResolution m) (dyadicResolution_pos m)

theorem enclosingDyadicGrid_finite (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (m : ℕ) :
    (enclosingDyadicGrid b m).faces.Finite :=
  macroGridComplex_finite_faces b (dyadicResolution m) (dyadicResolution_pos m)

theorem exists_enclosingDyadicGrid_physical_bounds [NeZero d]
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    ∃ a b₀ κ : ℝ, 0 < a ∧ 0 < b₀ ∧ 0 < κ ∧
      ∀ m, fullFacePhysicalDiamBounds (enclosingDyadicGrid b m) (a * dyadic m) (b₀ * dyadic m) ∧
        fullFacePhysicalShapeBound d (enclosingDyadicGrid b m) κ := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨a, b₀, κ, ha, hb, hκ, hShape⟩ := exists_macroGridCell_shape_bounds (fun _ : Unit => b)
  refine ⟨a, b₀, κ, ha, hb, hκ, fun m => ?_⟩
  let n := dyadicResolution m
  let hn := dyadicResolution_pos m
  have hBounds (s : Finset (E d)) (hs : s ∈ (enclosingDyadicGrid b m).faces) (hc : s.card = d + 1) :
      let S := convexHull ℝ (s : Set (E d))
      a * dyadic m ≤ diam S ∧ diam S ≤ b₀ * dyadic m ∧
        0 < physicalInradius S ∧ diam S / physicalInradius S ≤ κ := by
    change s ∈ (simplicialComplexFromBases (macroGridBases b n hn) (macroGridBases_inter b n hn)).faces at hs
    obtain ⟨_, q, hq⟩ := (simplicialComplexFromBases_mem_faces _ _ s).mp hs
    have hSub : s ⊆ basisCellVertices (macroGridBases b n hn q) := by
      rw [← Finset.coe_subset, coe_basisCellVertices]
      exact hq
    have he : s = basisCellVertices (macroGridBases b n hn q) :=
      Finset.eq_of_subset_of_card_le hSub (by rw [physicalBasisCellVertices_card, hc])
    rw [he, coe_basisCellVertices]
    have h := (hShape () n hn q.val.1 q.val.2).2.2
    rw [show (n : ℝ)⁻¹ = dyadic m from dyadicResolution_inv m] at h
    exact h
  exact ⟨fun s hs hc => ⟨(hBounds s hs hc).1, (hBounds s hs hc).2.1⟩,
    fun s hs hc => (hBounds s hs hc).2.2⟩

end RitzMain.Geometry.Collar
