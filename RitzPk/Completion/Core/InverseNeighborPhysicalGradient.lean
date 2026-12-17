import RitzPk.Completion.Core.InverseNeighborPolynomial
import RitzPk.Completion.Core.InverseNeighborTube
import RitzPk.Completion.Geometry.FixedChartBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Geometry.Host CoordinateNecessity
open scoped Classical BigOperators ENNReal NNReal Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem affineEquiv_hasFDerivAt (e : E d ≃ᵃ[ℝ] E d) (x : E d) :
    HasFDerivAt e e.linear.toContinuousLinearMap x := by
  have he : (e : E d → E d) = fun y => e 0+e.linear.toContinuousLinearMap y := by
    funext y
    have h := e.toAffineMap.map_vadd (0 : E d) y
    simpa only [vadd_eq_add,add_zero,add_comm] using! h
  rw [he]
  exact e.linear.toContinuousLinearMap.hasFDerivAt.const_add (e 0)

theorem affineEquiv_linear_norm_le (e : E d ≃ᵃ[ℝ] E d) {A : ℝ} (hA : 0≤A)
    (h : ∀ x y,dist (e x) (e y)≤A*dist x y) :
    ‖e.linear.toContinuousLinearMap‖≤A := by
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro x
  have he : e.linear.toContinuousLinearMap x = e x-e 0 := by
    simpa only [vsub_eq_sub,sub_zero] using! e.toAffineMap.linearMap_vsub x (0:E d)
  rw [he]
  simpa only [dist_eq_norm,sub_zero] using h x 0

/-- A new finite individual chart bound is allowed for analytic
legitimacy; it is never used as the family estimate's constant. -/
theorem reparametrize_closedCellBiLipschitz
    (T : MappedCell d) {L F G : ℝ} (hT : ClosedCellBiLipschitz T L)
    (e : E d ≃ᵃ[ℝ] E d) (hF : 0<F) (hG : 0<G)
    (he : ∀ x y,dist (e x) (e y)≤F*dist x y)
    (hei : ∀ x y,dist (e.symm x) (e.symm y)≤G*dist x y) :
    ClosedCellBiLipschitz (reparametrizeCell T e) (L*(F+G+1)) := by
  have hD : 0<L*(F+G+1) := mul_pos hT.1 (by positivity)
  refine ⟨hD,?_⟩
  intro x hx y hy
  have hxr := (reparametrizeCell_parent T e).1.mapsTo hx
  have hyr := (reparametrizeCell_parent T e).1.mapsTo hy
  have hback : dist x y ≤ (G*L)*dist (T.forward (e x)) (T.forward (e y)) := by
    have hi := hei (e x) (e y)
    simp only [e.symm_apply_apply] at hi
    have hlow := (div_le_iff₀ hT.1).mp (hT.2 (e x) hxr (e y) hyr).1
    calc
      _ ≤ G*dist (e x) (e y) := hi
      _ ≤ G*(dist (T.forward (e x)) (T.forward (e y))*L) :=
        mul_le_mul_of_nonneg_left hlow hG.le
      _ = _ := by ring
  constructor
  · apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ (G*L)*dist (T.forward (e x)) (T.forward (e y)) := hback
      _ ≤ dist (T.forward (e x)) (T.forward (e y))*(L*(F+G+1)) := by
        have hGL : G*L≤L*(F+G+1) := by nlinarith [hT.1]
        rw [mul_comm (dist _ _) (L*(F+G+1))]
        exact mul_le_mul_of_nonneg_right hGL dist_nonneg
  · calc
      _ ≤ L*dist (e x) (e y) := (hT.2 _ hxr _ hyr).2
      _ ≤ L*(F*dist x y) := mul_le_mul_of_nonneg_left (he x y) hT.1.le
      _ ≤ (L*(F+G+1))*dist x y := by
        have hLF : L*F≤L*(F+G+1) := by nlinarith [hT.1]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hLF dist_nonneg

theorem reparametrize_inverse_fderiv_bound
    (T : MappedCell d) {L G K : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell)
    (e : E d ≃ᵃ[ℝ] E d) (hG : 0≤G) (hK : 0≤K)
    (hei : ∀ x y,dist (e.symm x) (e.symm y)≤G*dist x y)
    (hInv : ∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤K) :
    ∀ᵐ x ∂volume.restrict T.cell,
      ‖fderiv ℝ (reparametrizeCell T e).inverse x‖≤G*K := by
  have hn := affineEquiv_linear_norm_le e.symm hG hei
  filter_upwards [closedCell_ae_inverse_differentiable T hT,hInt,hInv] with x hx hi hb
  have hderiv := (affineEquiv_hasFDerivAt e.symm (T.inverse x)).comp x (hx hi).hasFDerivAt
  change ‖fderiv ℝ (e.symm ∘ T.inverse) x‖≤G*K
  rw [hderiv.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hn hb (norm_nonneg _) hG)

def diameterVolumeConstant (d : ℕ) : ℝ :=
  (2:ℝ)^d*(volume (ball (0:E d) 1)).toReal

theorem diameterVolumeConstant_nonneg : 0≤diameterVolumeConstant d := by
  unfold diameterVolumeConstant
  positivity

theorem volume_le_diameter_power (S : Set (E d)) (hS : IsCompact S)
    (hne : S.Nonempty) (hh : 0<diam S) :
    (volume S).toReal≤diameterVolumeConstant d*(diam S)^d := by
  obtain ⟨z,hz⟩ := hne
  have hsub : S⊆ball z (2*diam S) := by
    intro x hx
    exact (dist_le_diam_of_mem hS.isBounded hx hz).trans_lt (by linarith)
  calc
    _ ≤ (volume (ball z (2*diam S))).toReal :=
      ENNReal.toReal_mono isBounded_ball.measure_lt_top.ne (measure_mono hsub)
    _ = (2*diam S)^d*(volume (ball (0:E d) 1)).toReal := by
      rw [ball_volume_center,ball_volume_scale (by positivity : 0<2*diam S)]
    _ = _ := by rw [mul_pow]; unfold diameterVolumeConstant; ring

/-- P18 (2.4), in squared form, on every original supplied cell.  Its
constant is selected before the realization, cell and full polynomial.
The source does NOT contain a uniform forward-map premise. -/
theorem exists_uniform_physical_gradient_square_bound
    (hd : 2≤d) (k : ℕ) {r R L : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) :
    ∃ C : ℝ,1≤C ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (i : Fin M.mesh.n),
      r≤physicalInradius (M.mesh.T i).refCell →
      diam (M.mesh.T i).refCell≤R →
      (∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ p : totalDegreeSpace d k,
      ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        ‖fderiv ℝ (physicalPull (M.mesh.T i) p.val) x‖^2 ≤
          (C/(diam (M.mesh.T i).cell)^d)*
            (∫ y in (M.mesh.T i).cell,
              ‖fderiv ℝ (physicalPull (M.mesh.T i) p.val) y‖^2) := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨A,hA,hBasis⟩ := exists_reference_basis_uniform_bounds (by omega : 0<d) q hr hR
  let G : ℝ := A/(2*r)
  have hG : 0<G := by dsimp only [G]; positivity
  obtain ⟨P,hP,hPhysical⟩ := physical_gradient_square_bound (affineBasisHull q)
    (affineBasisHull_isCompact q) (affineBasisHull_interior_nonempty q)
    (convex_convexHull ℝ _) hd k
  let C : ℝ := max 1 (P*(G*L)^(2*d)*diameterVolumeConstant d)
  have hC : 1≤C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro Ω M i hrefRad hrefDiam hInv p
  let T := M.mesh.T i
  let b := CompatibleNodal.referenceBasis M.mesh i
  let e := AffineSimplexNormalization.basisEquiv q b
  let N := referenceChart T q b
  let h : ℝ := diam T.cell
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh i
  have href : affineBasisHull b=T.refCell := CompatibleNodal.referenceBasis_hull M.mesh i
  obtain ⟨he,hei⟩ := hBasis b (by rwa [href]) (by rwa [href])
  have hN : ClosedCellBiLipschitz N ((M.chartBound i)*(A*R+G+1)) :=
    reparametrize_closedCellBiLipschitz T (M.chartBiLipschitz i) e
      (mul_pos hA hR) hG he hei
  have hInt : ∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell :=
    CompatibleNodal.ae_cell_interior M i
  have hK : ∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤L/h := by
    filter_upwards [hInv] with x hx
    exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm,h,T] using hx)
  have hNK : ∀ᵐ x ∂volume.restrict N.cell,
      ‖fderiv ℝ N.inverse x‖≤G*L/h := by
    have hb := reparametrize_inverse_fderiv_bound T (M.chartBiLipschitz i) hInt e
      hG.le (div_pos hL hh).le hei hK
    simpa only [N,referenceChart,mul_div_assoc] using! hb
  let pn := affinePolynomialPull q b p
  have hestimate := hPhysical N _ hN (referenceChart_refCell T q b href)
    hInt (G*L/h) (by positivity) hNK pn
  have hident : physicalPull N pn.val=physicalPull T p.val :=
    referenceChart_polynomialPull T q b p
  rw [hident] at hestimate
  have hvol := volume_le_diameter_power T.cell T.compactCell
    ((M.mesh.interiorsNonempty i).mono interior_subset) hh
  have henergy : 0≤∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  filter_upwards [hestimate] with x hx
  calc
    _ ≤ P*(G*L/h)^(2*d)*(volume T.cell).toReal*
        (∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2) := hx
    _ ≤ P*(G*L/h)^(2*d)*(diameterVolumeConstant d*h^d)*
        (∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvol (by positivity)) henergy
    _ = ((P*(G*L)^(2*d)*diameterVolumeConstant d)/h^d)*
        (∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2) := by
      rw [div_pow,show 2*d=d+d by omega,pow_add]
      field_simp [hh.ne']
      ring
    _ ≤ (C/h^d)*(∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.le _)) henergy

end RitzPk.Completion.InverseNeighbor
