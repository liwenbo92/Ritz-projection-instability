import RitzPk.Completion.Core.AffineInsertionSupply
import RitzPk.Completion.Core.ConnectedFiniteClearanceInsertions
import RitzPk.Completion.Core.AffineSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzPk.Completion.Geometry
open Set Metric MeasureTheory Filter
open scoped Classical Distributions ENNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ConnectedFiniteClearanceSupplyData (Q : ConnectedFiniteClearanceHierarchy Ω) (k : ℕ) where
  K : Set (E d)
  compact : IsCompact K
  inAmbient : K ⊆ (Ω : Set (E d))
  start : ℕ
  (a b rho B c gamma reaction shape energy : ℝ)
  a_pos : 0 < a
  a_le_one : a ≤ 1
  b_pos : 0 < b
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  B_nonneg : 0 ≤ B
  c_pos : 0 < c
  gamma_gt_one : 1 < gamma
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy
  complete : ∀ m, start ≤ m → ∀ J : ℕ,
    AffineCompletion (Q.domain m) (Q.domain_bounded m) k K (c*gamma^J) reaction shape
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    M.minDiameter ≤ M.maxDiameter ∧ a*Q.scale m*rho^J ≤ M.minDiameter ∧
      M.maxDiameter ≤ b*Q.scale m
  sourceEnergy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (Q.domain m) (H01_test _ (complete m hm J).certificate.input)‖^2 ≤
      energy^2*Q.scale m*B^J
  boundaryContact : ∀ m (hm : start ≤ m) J,
    topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (complete m hm J).mesh.complex =
      topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (Q.mesh m).complex

namespace ConnectedFiniteClearanceSupplyData
variable {Q : ConnectedFiniteClearanceHierarchy Ω} {k : ℕ} (P : ConnectedFiniteClearanceSupplyData Q k)

def constants : StructuralConstants d Ω where
  support := P.K
  compact := P.compact
  inside := P.inAmbient
  signal := P.c/P.reaction
  growth := P.gamma
  shape := P.shape
  sourceEnergy := P.energy
  signal_pos := div_pos P.c_pos P.reaction_pos
  growth_gt_one := P.gamma_gt_one
  shape_pos := P.shape_pos
  sourceEnergy_nonneg := P.energy_nonneg

/-- A retained boundary-contact cell gives a depth-independent lower
bound on the ACTUAL final maximum. The inserted minimum is not used as
a surrogate for that maximum, and vertex-only contact is included. -/
theorem completed_maximum_lower (m : ℕ) (hm : P.start ≤ m) (J : ℕ) :
    Q.a*Q.scale m ≤ (P.complete m hm J).mesh.maxDiameter := by
  let N := (P.complete m hm J).mesh
  have hlower {s : simplicialTopCells N.complex}
      (hs : (simplicialTopCellHull N.complex s ∩
        frontier (Q.domain m : Set (E d))).Nonempty) :
      Q.a*Q.scale m ≤ Metric.diam (simplicialTopCellHull N.complex s) := by
    have hsN : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d)) N.complex :=
      ⟨⟨s.property.1, hs⟩, s.property.2⟩
    rw [P.boundaryContact m hm J] at hsN
    exact ((Q.mesh_bounds m).1 ⟨s.val, hsN.1.1, hsN.2⟩).1
  obtain ⟨x, hx⟩ := Q.domain_frontier_nonempty m
  obtain ⟨s, hs⟩ := N.exists_top_cell_of_closure (frontier_subset_closure hx)
  exact (hlower ⟨x, hs, hx⟩).trans
    ((N.maxDiameter_isGreatest (Q.domain_nonempty m)).2 ⟨s, rfl⟩)

end ConnectedFiniteClearanceSupplyData

variable {n k : ℕ}

namespace EnclosedSeed
variable (S : EnclosedSeed (n+1) k) (hk : 0<k) (I : S.CanonicalInputs hk)

/-- The shape, signal, reaction and growth fields are fixed before the
varying domain. The energy coefficient is produced from actual source
scaling and is subsequently normalized by a proved finite-tail step. -/
theorem uniformShape_connected_finite_clearance_supply (hd : 2≤n+1) (κold : ℝ) (hκold : 0<κold) :
    ∃ κ : ℝ, 0<κ ∧
      ∀ (Ω : TopologicalSpace.Opens (E (n+1))) (Q : ConnectedFiniteClearanceHierarchy Ω),
        Q.shape≤κold → ∃ P : ConnectedFiniteClearanceSupplyData Q k,
          P.c=I.signal ∧ P.gamma=I.growth ∧ P.reaction=I.reaction ∧ P.shape=κ := by
  obtain ⟨center,ρ,κ,hρ,hκ,hcenter,hgeometry⟩ :=
    S.uniformShape_connected_finite_clearance_insertions hk I κold hκold
  refine ⟨κ,hκ,?_⟩
  intro Ω Q hQ
  obtain ⟨x,R,start,a,b,hR,hK,hKΩ,ha,ha1,hb,hfamily⟩ := hgeometry Ω Q hQ
  let η := Q.b*ρ
  have hη : 0<η := mul_pos Q.b_pos hρ
  let K₀ := closure (S.geometry.outer : Set (E (n+1)))
  have hK₀ : IsCompact K₀ := (I.input 0).bounded.isCompact_closure
  let C := I.sourceGradient*‖compactIndicatorL2 K₀ hK₀‖
  have hcomplete : ∀ m, start≤m → ∀ J,
      ∃ P : AffineCompletion (Q.domain m) (Q.domain_bounded m)
          k (closedBall x R) (I.signal*I.growth^J) I.reaction κ,
        P.mesh.minDiameter≤P.mesh.maxDiameter ∧
        a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J))≤P.mesh.minDiameter ∧
        P.mesh.maxDiameter≤b*Q.scale m ∧
        ‖H01_gradient (Q.domain m) (H01_test _ P.certificate.input)‖^2≤
          (Q.scale m*η)^((n+1)-2)*(C/I.ratio^(2*(I.intercept+I.slope*J)))^2 ∧
        topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) P.mesh.complex =
          topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
            (Q.mesh m).complex := by
    intro m hm J
    obtain ⟨hKD,host,hhost,hmesh⟩ := hfamily m hm
    obtain ⟨N,hr,hretain,hbody,hshape,hminmax,hmin,hmax,hcontact⟩ := hmesh J
    let H := Metric.diam (simplicialTopCellHull (Q.mesh m).complex host)
    let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
    let r := H*ρ
    let t := c-r • center
    have hretain' : (affinePlacedMesh (I.input J).mesh t hr).complex≤N.complex := by
      change physicalPlacedStageComplex
        (physicalPlacedStageComplex (I.input J).mesh.complex (-center) 1 (by norm_num))
        c r hr ≤ N.complex at hretain
      rw [affinePlacement_after_center] at hretain
      exact hretain
    have hbody' : physicalSectionScale t r '' K₀ ⊆ closedBall x R := by
      change physicalSectionScale c r '' (physicalSectionScale (-center) 1 '' K₀) ⊆
        closedBall x R at hbody
      rw [affineSectionScale_after_center] at hbody
      exact hbody
    have hD : affinePlacedOpen t hr S.geometry.outer ≤ Q.domain m := by
      intro y hy
      change y ∈ physicalSectionScale t r '' (S.geometry.outer : Set (E (n+1))) at hy
      exact hKD (hbody' (Set.image_mono subset_closure hy))
    have hsupp₀ : tsupport ((I.input J).w : E (n+1) → ℝ) ⊆ K₀ :=
      (I.input J).w.tsupport_subset.trans subset_closure
    have hsupp : physicalSectionScale t r '' tsupport ((I.input J).w : E (n+1) → ℝ) ⊆
        closedBall x R := (Set.image_mono hsupp₀).trans hbody'
    letI : Fintype (simplicialTopCells (I.input J).mesh.complex) :=
      (simplicialTopCells_finite _ (I.input J).mesh.finite_faces).fintype
    let cover : ConvexCellCover S.geometry.outer
        (simplicialTopCellHull (I.input J).mesh.complex) :=
      affineMeshConvexCover (I.input J).mesh S.outerConvex S.outerActual ⟨center,hcenter⟩
    let P : AffineCompletion (Q.domain m) (Q.domain_bounded m)
        k (closedBall x R) (I.signal*I.growth^J) I.reaction κ := {
      mesh := N
      certificate := affineCanonical_placedGlobalCertificate hd (Q.domain_bounded m)
        (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J)
      shape := hshape
      K_interior := hKD }
    refine ⟨P,hminmax,hmin,hmax,?_,hcontact⟩
    have hE := affineCanonical_placedGlobalCertificate_energy hd (Q.domain_bounded m)
      (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J) K₀ hK₀ hsupp₀
    have hE' : ‖H01_gradient (Q.domain m) (H01_test _ P.certificate.input)‖^2≤
        r^((n+1)-2)*(C/I.ratio^(2*(I.intercept+I.slope*J)))^2 := by
      simpa only [P,C,div_mul_eq_mul_div] using hE
    have hrupper : r≤Q.scale m*η := by
      calc
        H*ρ ≤ (Q.b*Q.scale m)*ρ :=
          mul_le_mul_of_nonneg_right ((Q.mesh_bounds m).1 host).2 hρ.le
        _ = Q.scale m*η := by dsimp only [η]; ring
    exact hE'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le hrupper _) (sq_nonneg _))
  let complete : ∀ m, start≤m → ∀ J,
      AffineCompletion (Q.domain m) (Q.domain_bounded m)
        k (closedBall x R) (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => (hcomplete m hm J).choose
  refine ⟨{
    K := closedBall x R
    compact := hK
    inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal
    gamma := I.growth
    reaction := I.reaction
    shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := AffineInsertionScale.minConstant_pos I.intercept ha I.ratio_pos
    a_le_one := AffineInsertionScale.minConstant_le_one I.intercept ha.le ha1
      I.ratio_pos.le I.ratio_lt_one.le
    b_pos := hb
    rho_pos := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    rho_lt_one := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    B_nonneg := AffineInsertionScale.energyBase_nonneg I.slope I.ratio_pos.le
    c_pos := I.signal_pos
    gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos
    shape_pos := hκ
    energy_nonneg := AffineInsertionScale.energyConstant_nonneg C I.ratio
      I.intercept (n+1) hη.le
    complete := complete
    minmax := ?_
    sourceEnergy := ?_
    boundaryContact := ?_ },rfl,rfl,rfl,rfl⟩
  · intro m hm J
    have hp := (hcomplete m hm J).choose_spec
    refine ⟨hp.1,?_,hp.2.2.1⟩
    change AffineInsertionScale.minConstant a I.ratio I.intercept *
      dyadic (Q.level m)*(AffineInsertionScale.ratio I.ratio I.slope)^J≤_
    rw [AffineInsertionScale.min_identity]
    exact hp.2.1
  · intro hd3 m hm J
    have hp := (hcomplete m hm J).choose_spec
    exact hp.2.2.2.1.trans
      (AffineInsertionScale.energy_bound C I.intercept I.slope (n+1) (Q.level m) J
        hη.le I.ratio_pos.le hd3)
  · intro m hm J
    exact (hcomplete m hm J).choose_spec.2.2.2.2

end EnclosedSeed
end RitzPk.Completion
