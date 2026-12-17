import RitzPk.ResolutionResults
import RitzPk.CanonicalRate
import RitzPk.Completion.Geometry.SuppliedChildBounds
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized

def refShape (A : AffineBasis (Fin (d+1)) ℝ (E d)) : ℝ :=
  1 + diam (affineBasisHull A) / physicalInradius (affineBasisHull A)

theorem ref_pos [NeZero d] (A : AffineBasis (Fin (d+1)) ℝ (E d)) : 0 < refShape A := by
  have hi := physicalInradius_pos_of_nonempty_interior (affineBasisHull_isCompact A).isBounded
    (affineBasisHull_interior_nonempty A)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg diam_nonneg hi.le)

theorem host_shape (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (A : AffineBasis (Fin (d+1)) ℝ (E d)) (R : FixedRealization D) (i : Fin R.mesh.n)
    (href : (R.mesh.T i).refCell = affineBasisHull A) (hm : Controlled R i L) :
    0 < physicalInradius (R.mesh.T i).cell ∧
    diam (R.mesh.T i).cell / physicalInradius (R.mesh.T i).cell ≤ 2 * L^2 * refShape A := by
  letI : NeZero d := ⟨by omega⟩
  have hp := FixedChart.cell_diameter_pos hd R.mesh i
  have hi := physicalInradius_pos_of_nonempty_interior (affineBasisHull_isCompact A).isBounded
    (affineBasisHull_interior_nonempty A)
  have h := NormalizedReference.image_shape_bound_of_two_constants hd R i
    (div_pos hp hL) (mul_pos hL hp) (ref_pos A) hm (S := affineBasisHull A)
    href.ge (affineBasisHull_isCompact A) ((affineBasisHull_interior_nonempty A).mono interior_subset)
    hi (le_add_of_nonneg_left zero_le_one)
  rw [← href,FixedChart.forward_image,show 2*(L*diam (R.mesh.T i).cell) /
    (diam (R.mesh.T i).cell/L) = 2*L^2 by field_simp] at h
  exact h

variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))

theorem host_metric (hd : 0<d) {L Lr : ℝ} (hL : 0<L) (hLr : 0<Lr)
    (hmetric : Resolution.Controlled R host L) (hA : AffineBounds R host N Lr)
    (s : simplicialTopCells N.complex) :
    ∀ x∈(insertedCell R host N s).refCell,∀ y∈(insertedCell R host N s).refCell,
      (diam (insertedCell R host N s).cell/(L^2*Lr))*dist x y≤
        dist ((insertedCell R host N s).forward x) ((insertedCell R host N s).forward y) ∧
      dist ((insertedCell R host N s).forward x) ((insertedCell R host N s).forward y)≤
        (L^2*Lr)*diam (insertedCell R host N s).cell*dist x y := by
  intro x hx y hy
  let H := diam (R.mesh.T host).cell
  let Hr := diam (simplicialTopCellHull N.complex s)
  let Hp := diam (insertedCell R host N s).cell
  let A := insertedEquiv R host N s
  have hH : 0<H := FixedChart.cell_diameter_pos hd R.mesh host
  have hxA := (Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) A).1.mapsTo hx
  have hyA := (Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) A).1.mapsTo hy
  have hOld := hmetric (A x) (FixedHost.referenceCarrier_subset R host N s hxA)
    (A y) (FixedHost.referenceCarrier_subset R host N s hyA)
  have hsize := NormalizedReference.image_diameter_bounds_of_two_constants
    (R.mesh.T host) (div_pos hH hL) (mul_pos hL hH) (hmetric)
    (FixedHost.referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _)
  have hupper : Hp≤L*H*Hr := hsize.2
  have hlower : H*Hr≤L*Hp := by
    have h := mul_le_mul_of_nonneg_left hsize.1 hL.le
    calc
      H*Hr=L*((H/L)*Hr) := by field_simp [hL.ne']
      _≤L*Hp := h
  constructor
  · change (Hp/(L^2*Lr))*dist x y≤dist ((R.mesh.T host).forward (A x)) ((R.mesh.T host).forward (A y))
    calc
      _≤((L*H*Hr)/(L^2*Lr))*dist x y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hupper (by positivity)) dist_nonneg
      _=(H/L)*((Hr/Lr)*dist x y) := by field_simp [hL.ne',hLr.ne']
      _≤(H/L)*dist (A x) (A y) := mul_le_mul_of_nonneg_left (hA s x y).1 (div_pos hH hL).le
      _≤_ := hOld.1
  · change dist ((R.mesh.T host).forward (A x)) ((R.mesh.T host).forward (A y))≤(L^2*Lr)*Hp*dist x y
    calc
      _≤L*H*dist (A x) (A y) := hOld.2
      _≤L*H*(Lr*Hr*dist x y) := mul_le_mul_of_nonneg_left (hA s x y).2 (mul_pos hL hH).le
      _=(L*Lr*dist x y)*(H*Hr) := by ring
      _≤(L*Lr*dist x y)*(L*Hp) := mul_le_mul_of_nonneg_left hlower (by positivity)
      _=(L^2*Lr)*Hp*dist x y := by ring

end RitzPk.Resolution.V09
