import RitzPk.Completion.Planar.TraceAdaptersReconstruction

/-! Full physical trace coordinates. A finite-rank calculation is used only
after an actual whole-edge linear equivalence has been produced. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set

variable {alpha : ℝ} {p : Parameters} {k : ℕ}

structure FullTraceCoordinates (R : PhysicalModel alpha p) (hk : 0 < k) where
  equiv : R.geometry.Trace R.traceGeometry k ≃ₗ[ℝ] PlanarState k alpha
  wholeEdge : ∀ z e t (ht : t ∈ Icc (0:ℝ) 1),
    (equiv.symm z).val ⟨edgePoint p e t,R.edge_mem e t ht⟩ =
      lineValue (edgePolynomial (planarTraceOfState hk z) e) t

/-- Restriction and reconstruction on the four original edges, with
exactly F(alpha)=0. The reverse inclusion uses actual complete nodal
interpolation; equality of dimensions is not its premise. -/
theorem fullTraceCoordinates_exists (R : PhysicalModel alpha p) (hk : 0 < k) :
    Nonempty (FullTraceCoordinates R hk) := by
  exact ⟨⟨R.physicalStateEquiv hk, R.physicalStateEquiv_wholeEdge hk⟩⟩

noncomputable def physicalCoordinates (R : PhysicalModel alpha p) (hk : 0 < k) :
    FullTraceCoordinates R hk := Classical.choice (fullTraceCoordinates_exists R hk)

theorem physicalTrace_finrank (R : PhysicalModel alpha p) (hk : 0 < k) :
    Module.finrank ℝ (R.geometry.Trace R.traceGeometry k) = 4*k-1 := by
  rw [(physicalCoordinates R hk).equiv.finrank_eq]
  exact planarState_finrank hk alpha

/-- The k=1 degeneracy is exactly the short block, after full reconstruction. -/
theorem physicalTrace_degreeOne_short (R : PhysicalModel alpha p)
    (x : R.geometry.Trace R.traceGeometry 1) :
    ((physicalCoordinates R (by decide : 0 < 1)).equiv x).2.2.2.val = 0 :=
  planarState_H_one alpha _

/-- Conjugate the actual endomorphism, retaining the complete state. -/
def coordinateAggregate (R : PhysicalModel alpha p) (hk : 0 < k) :
    Module.End ℝ (PlanarState k alpha) :=
  ((physicalCoordinates R hk).equiv.toLinearMap.comp (R.aggregate k hk)).comp
    (physicalCoordinates R hk).equiv.symm.toLinearMap

theorem coordinateAggregate_apply (R : PhysicalModel alpha p) (hk : 0 < k)
    (z : PlanarState k alpha) :
    coordinateAggregate R hk z = (physicalCoordinates R hk).equiv
      (R.aggregate k hk ((physicalCoordinates R hk).equiv.symm z)) := rfl

/-- Expansion transports through a genuine intertwining equivalence. -/
def expandingPair_transport {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y)
    (M : Module.End ℝ X) (N : Module.End ℝ Y)
    (h : ∀ x, e (M x) = N (e x)) (v : ExpandingPair N) : ExpandingPair M where
  x := e.symm v.x
  y := e.symm v.y
  a := v.a
  b := v.b
  nonzero := by
    rcases v.nonzero with hx | hy
    · left
      intro hz
      apply hx
      have h' := congrArg e hz
      simpa using h'
    · right
      intro hz
      apply hy
      have h' := congrArg e hz
      simpa using h'
  first := by
    apply e.injective
    rw [h]
    simp only [map_sub,map_smul,e.apply_symm_apply,v.first]
  second := by
    apply e.injective
    rw [h]
    simp only [map_add,map_smul,e.apply_symm_apply,v.second]
  expands := v.expands

theorem actual_expanding_of_coordinate (R : PhysicalModel alpha p) (hk : 0 < k)
    (h : Nonempty (ExpandingPair (X := PlanarState k alpha) (coordinateAggregate R hk))) :
    Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk)) := by
  obtain ⟨v⟩ := h
  exact ⟨expandingPair_transport (X := R.geometry.Trace R.traceGeometry k)
    (Y := PlanarState k alpha) (physicalCoordinates R hk).equiv
    (R.aggregate k hk) (coordinateAggregate R hk)
    (by intro x; rw [coordinateAggregate_apply,LinearEquiv.symm_apply_apply]) v⟩

end RitzPk.Completion.Planar
