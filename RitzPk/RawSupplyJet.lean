import RitzPk.RawSupplyRepresentatives
import RitzPk.Completion.Public.PolynomialLowerTaylor
import RitzPk.SharpInverse

/-!
# Actual polynomial charts and reversible local inverses

Choose a polynomial extension of each forward map and a smooth inverse
extension across its entire physical cell. Only off-cell values may
change. The physical mesh, all full trial spaces and the Ritz operators
remain the original ones.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev Completion Completion.Geometry Completion.Public
open Completion.Public.PolynomialHistory.NodalImage Completion.Public.RegularPhysical
open Set Filter Metric
open scoped Topology

variable {d q m : ℕ} {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
  {L : ℝ} {C : ℕ → ℝ}

/-- Data common to the supplied and completed meshes. At this point
the metric bound has already been derived or transported. -/
structure Jets (M : MappedMesh D) (q : ℕ) (L : ℝ) (C : ℕ → ℝ) : Prop where
  metric : M.MetricBounds L
  small : M.maxDiameter ≤ 1
  polynomial : M.PolynomialGeometryOn q
  higher : ∀ j : ℕ, 2 ≤ j → j ≤ q → ∀ i x, x ∈ interior (M.T i).refCell →
    ‖iteratedFDeriv ℝ j (M.T i).forward x‖ ≤ C j * diam (M.T i).cell ^ j

namespace Jets
variable (H : Jets M q L C)

include H in
theorem polynomial_metric : (ForwardRep.choosePoly M q).mesh.MetricBounds L := by
  refine ⟨H.metric.1,?_⟩
  intro i x hx y hy
  let P := ForwardRep.choosePoly M q
  change diam _ / L * dist x y ≤ dist (P.map i x) (P.map i y) ∧
    dist (P.map i x) (P.map i y) ≤ L * diam _ * dist x y
  rw [P.agrees i hx,P.agrees i hy]
  exact H.metric.2 i x hx y hy

include H in
theorem smooth (i : Fin M.n) :
    ContDiff ℝ ⊤ ((ForwardRep.choosePoly M q).map i) := by
  exact VectorPolynomial.smooth (q := q) (ForwardRep.choosePoly_polynomial H.polynomial i)

include H in
theorem nonsingular (hd : 0 < d) (i : Fin M.n) :
    ∀ x ∈ (M.T i).refCell, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ ((ForwardRep.choosePoly M q).map i) x = A.toContinuousLinearMap :=
  nonsingular_of_metric hd _ H.polynomial_metric i (H.smooth i)

def patch (hd : 0 < d) (i : Fin M.n) :
    InversePatch.Reversible ((ForwardRep.choosePoly M q).mesh.T i) ⊤ :=
  Classical.choice (InversePatch.exists_reversible _ le_top (H.smooth i) (H.nonsingular hd i))

def mesh (hd : 0 < d) : MappedMesh D :=
  InversePatch.mesh (ForwardRep.choosePoly M q).mesh (fun i => (H.patch hd i).toData)

theorem forward_eq (hd : 0 < d) (i : Fin M.n) :
    EqOn ((H.mesh hd).T i).forward (M.T i).forward (M.T i).refCell :=
  (ForwardRep.choosePoly M q).agrees i

theorem inverse_eq (hd : 0 < d) (i : Fin M.n) :
    EqOn ((H.mesh hd).T i).inverse (M.T i).inverse (M.T i).cell := (H.patch hd i).eqOn

theorem forward_jet (hd : 0 < d) (i : Fin M.n) {x : E d}
    (hx : x ∈ interior (M.T i).refCell) (r : ℕ) :
    iteratedFDeriv ℝ r ((H.mesh hd).T i).forward x =
      iteratedFDeriv ℝ r (M.T i).forward x :=
  (((H.forward_eq hd i).eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp hx)).iteratedFDeriv ℝ r).eq_of_nhds

theorem inverse_jet (hd : 0 < d) (i : Fin M.n) {x : E d}
    (hx : x ∈ interior (M.T i).cell) (r : ℕ) :
    iteratedFDeriv ℝ r ((H.mesh hd).T i).inverse x =
      iteratedFDeriv ℝ r (M.T i).inverse x :=
  (((H.inverse_eq hd i).eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp hx)).iteratedFDeriv ℝ r).eq_of_nhds

theorem chart_metric (hd : 0 < d) : (H.mesh hd).MetricBounds L := H.polynomial_metric

theorem chart_poly (hd : 0 < d) : (H.mesh hd).PolynomialGeometry q :=
  ForwardRep.choosePoly_polynomial H.polynomial

theorem face (hd : 0 < d) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    (H.mesh hd).physicalFace i s = M.physicalFace i s :=
  (ForwardRep.choosePoly M q).face i s

theorem conformity (hd : 0 < d) (h : M.FaceToFace) (hc : M.CompatibleMaps)
    (hf : M.BoundaryFitted) :
    (H.mesh hd).FaceToFace ∧ (H.mesh hd).CompatibleMaps ∧ (H.mesh hd).BoundaryFitted :=
  let P := ForwardRep.choosePoly M q
  ⟨P.faceToFace h,P.compatible hc,P.fitted hf⟩

theorem fullSpace (hd : 0 < d) (k : ℕ) : ((H.mesh hd).pkStage k).V = (M.pkStage k).V :=
  InversePatch.range_eq (ForwardRep.choosePoly M q).mesh
    (fun i => (H.patch hd i).toData) (fun _ => k)

private theorem trial_ext {V W : Submodule ℝ (H01 D)} {hb : Bornology.IsBounded (D : Set (E d))}
    {hf : FiniteDimensional ℝ V} {hg : FiniteDimensional ℝ W}
    {hv : ∀ v : V, physicalEssentialSup D v ≠ ⊤}
    {hw : ∀ w : W, physicalEssentialSup D w ≠ ⊤} (he : V = W) :
    TrialStage.mk D hb V hf hv = TrialStage.mk D hb W hg hw := by
  subst W
  rfl

theorem trial (hd : 0 < d) (k : ℕ) : (H.mesh hd).pkStage k = M.pkStage k :=
  trial_ext (H.fullSpace hd k)

private theorem ritz_ext {V W : Submodule ℝ (H01 D)} (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (D : Set (E d)))
    (hV : FiniteDimensional ℝ V) (hW : FiniteDimensional ℝ W) (he : V = W) :
    @finiteTrialRitz d D V hV hd hb = @finiteTrialRitz d D W hW hd hb := by
  subst W
  rfl

private theorem ambient_ext {V W : Submodule ℝ (H01 D)} (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hb : Bornology.IsBounded (D : Set (E d)))
    (hV : FiniteDimensional ℝ V) (hW : FiniteDimensional ℝ W) (he : V = W) :
    @innerFiniteTrialRitz d D Ω h V hV hd hb =
      @innerFiniteTrialRitz d D Ω h W hW hd hb := by
  subst W
  rfl

theorem ritz (hd : 2 ≤ d) (k : ℕ) :
    (show H01 D →L[ℝ] H01 D from TrialStage.ritz ((H.mesh (by omega)).pkStage k) hd) =
      (show H01 D →L[ℝ] H01 D from TrialStage.ritz (M.pkStage k) hd) :=
  ritz_ext hd M.bounded ((H.mesh (by omega)).pkStage k).finite (M.pkStage k).finite
    (H.fullSpace (by omega) k)

theorem ambientRitz (hd : 2 ≤ d) (k : ℕ) (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω) :
    ((H.mesh (by omega)).pkStage k).ambientRitz Ω h hd = (M.pkStage k).ambientRitz Ω h hd :=
  ambient_ext hd Ω h M.bounded ((H.mesh (by omega)).pkStage k).finite (M.pkStage k).finite
    (H.fullSpace (by omega) k)

def regular (hd : 0 < d) (i : Fin M.n) (m : ℕ) : RegularCellExtension ((H.mesh hd).T i) m where
  neighborhood := univ
  neighborhood_open := isOpen_univ
  contains := subset_univ _
  regular := ((H.smooth i).of_le le_top).contDiffOn
  nonsingular := H.nonsingular hd i

def inverseRegular (hd : 0 < d) (i : Fin M.n) (m : ℕ) :
    InverseRegularCellExtension ((H.mesh hd).T i) m where
  neighborhood := (H.patch hd i).V
  neighborhood_open := (H.patch hd i).op
  contains := (H.patch hd i).contains
  regular := (H.patch hd i).regular.of_le le_top

theorem higher_bound (hd : 0 < d) (j : ℕ) (hj : 2 ≤ j) (hjq : j ≤ q)
    (i : Fin M.n) (x : E d) (hx : x ∈ (M.T i).refCell) :
    ‖iteratedFDeriv ℝ j ((H.mesh hd).T i).forward x‖ ≤ C j * diam (M.T i).cell ^ j :=
  (ForwardRep.choosePoly M q).closed_bound
    (ForwardRep.choosePoly_polynomial H.polynomial) i j (H.higher j hj hjq i) x hx

theorem above_degree (hd : 0 < d) (j : ℕ) (hj : q < j) (i : Fin M.n) (x : E d) :
    iteratedFDeriv ℝ j ((H.mesh hd).T i).forward x = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    apply VectorPolynomial.next_zero
    intro t
    exact totalDegreeSpace_mono (Nat.le_of_lt_succ hj) (H.chart_poly hd i t)

end Jets
end RitzPk.RawSupply
