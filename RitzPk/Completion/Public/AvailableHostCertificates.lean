import RitzPk.Completion.Public.AvailableHostGeometry
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Core.AvailableScaleBudgets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter basisCellVertices coe_basisCellVertices)
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- A finite simplex attains its diameter on an actual original edge.
The finite maximum is derived before choosing a containing boundary face. -/
theorem basis_diameter_edge (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ i j, Metric.diam (affineBasisHull b)=dist (b i) (b j) := by
  let f : Fin (d+1) × Fin (d+1) → ℝ := fun ij => dist (b ij.1) (b ij.2)
  obtain ⟨r,hr⟩ := (finite_range f).isCompact.exists_isGreatest
    (show (range f).Nonempty from ⟨f (0,0),mem_range_self (0,0)⟩)
  obtain ⟨⟨i,j⟩,hij⟩ := hr.1
  refine ⟨i,j,le_antisymm ?_ ?_⟩
  · rw [affineBasisHull,convexHull_diam]
    apply Metric.diam_le_of_forall_dist_le dist_nonneg
    rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
    exact (hr.2 (mem_range_self (u,v))).trans_eq hij.symm
  · exact Metric.dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded
      (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j))

/-- A whole boundary trace preserves the exact maximum in dimension at
least two: an original longest edge remains in one complete filling cell.
The assertion would be false for a subdivided one-dimensional interval. -/
theorem fittedHostMesh_maximum_eq (hd : 2 ≤ d)
    (M : MappedMesh D) (host : Fin M.n) (haffine : M.WholeMapAffine host)
    (F : _root_.Geometry.SimplicialComplex ℝ (E d)) (hF : F.faces.Finite)
    (hspace : F.space=(M.T host).cell)
    (htrace : restrictComplex F (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine)) :
    (fittedHostMesh M host haffine F hF hspace htrace).maxDiameter=
      Metric.diam (M.T host).cell := by
  let b := physicalBasis M host haffine
  let N := fittedHostMesh M host haffine F hF hspace htrace
  have hne : (hostOpen M host : Set (E d)).Nonempty := M.interiorsNonempty host
  have hupper (s : simplicialTopCells F) :
      Metric.diam (simplicialTopCellHull F s) ≤ Metric.diam (M.T host).cell :=
    Metric.diam_mono ((F.convexHull_subset_space s.property.1).trans_eq hspace)
      (M.T host).compactCell.isBounded
  have hmax : N.maxDiameter ≤ Metric.diam (M.T host).cell := by
    obtain ⟨s,hs⟩ := (N.maxDiameter_isGreatest hne).1
    exact hs ▸ hupper s
  obtain ⟨i,j,hij⟩ := basis_diameter_edge b
  let edge : Finset (E d) := {b i,b j}
  have hedge : edge ⊆ basisCellVertices b := by
    intro x hx
    rw [← Finset.mem_coe,coe_basisCellVertices]
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact ⟨i,hx.symm⟩
    · exact ⟨j,(Finset.mem_singleton.mp hx).symm⟩
  have hcard : (basisCellVertices b).card=d+1 := by
    rw [← Set.ncard_coe_finset,coe_basisCellVertices,Set.ncard_range_of_injective b.ind.injective]
    simp
  have hecard : edge.card ≤ 2 := by
    by_cases he : b i=b j
    · simp [edge,he]
    · simp [edge,he]
  have hproper : edge ≠ basisCellVertices b := by
    intro he
    rw [he,hcard] at hecard
    omega
  have heBoundary : edge ∈ (simplexBoundaryComplex b).faces :=
    (simplexBoundaryComplex_mem_faces b edge).mpr ⟨by simp [edge],hedge,hproper⟩
  have heF : edge ∈ F.faces := by
    change edge ∈ (simplexBoundaryComplex (physicalBasis M host haffine)).faces at heBoundary
    rw [← htrace] at heBoundary
    exact heBoundary.1
  have hFspace : F.space=convexHull ℝ (range b) :=
    hspace.trans (physicalBasis_hull M host haffine).symm
  obtain ⟨s,hs,hes,hsc⟩ := simplex_filling_face_contained_full_face b F hF hFspace heF
  let t : simplicialTopCells F := ⟨s,hs,hsc⟩
  have hi : b i ∈ convexHull ℝ (s : Set (E d)) :=
    subset_convexHull ℝ _ (hes (by simp [edge]))
  have hj : b j ∈ convexHull ℝ (s : Set (E d)) :=
    subset_convexHull ℝ _ (hes (by simp [edge]))
  have hlower : Metric.diam (M.T host).cell ≤ N.maxDiameter := by
    rw [← physicalBasis_hull M host haffine]
    change Metric.diam (affineBasisHull b) ≤ _
    rw [hij]
    exact (Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hi hj).trans
      ((N.maxDiameter_isGreatest hne).2 ⟨t,rfl⟩)
  exact le_antisymm hmax hlower

/-- Encode the literal doubled canonical depth in the logarithmic bank
budget. Clipping only the fixed intercept makes A nonnegative; the slope
is strictly positive and no factor of two is dropped. -/
theorem canonical_logarithmic_minimum {a τ : ℝ} {L : ℕ}
    (ha : 0<a) (hτ : 0<τ) (hτ1 : τ<1) (hL : 1≤L) (A₀ : ℕ) :
    let A := max 0 (-AvailableScales.log₂ (a*τ^(2*A₀)))
    let b := -AvailableScales.log₂ (τ^(2*L))
    0≤A ∧ 0<b ∧ ∀ J : ℕ,
      AvailableScales.exp₂ (-(A+b*(J : ℝ))) ≤ a*τ^(2*(A₀+L*J)) := by
  let c := a*τ^(2*A₀)
  let q := τ^(2*L)
  have hc : 0<c := mul_pos ha (pow_pos hτ _)
  have hq : 0<q := pow_pos hτ _
  have hq1 : q<1 := AffineInsertionScale.ratio_lt_one hτ hτ1 hL
  have hlog : AvailableScales.log₂ q<0 :=
    div_neg_of_neg_of_pos (Real.log_neg hq hq1) AvailableScales.log_two_pos
  refine ⟨le_max_left _ _,neg_pos.mpr hlog,?_⟩
  intro J
  have hfixed := le_max_right (0 : ℝ) (-AvailableScales.log₂ c)
  calc
    AvailableScales.exp₂ (-(max 0 (-AvailableScales.log₂ c)+
        (-AvailableScales.log₂ q)*(J : ℝ))) ≤
        AvailableScales.exp₂ (AvailableScales.log₂ c+(J : ℝ)*AvailableScales.log₂ q) := by
      apply AvailableScales.exp₂_mono
      nlinarith
    _ = c*q^J := by
      rw [AvailableScales.exp₂_add,AvailableScales.exp₂_log₂ hc,
        AvailableScales.exp₂_nat_mul,AvailableScales.exp₂_log₂ hq]
    _ = a*τ^(2*(A₀+L*J)) := by
      rw [AffineInsertionScale.depth_power_factor]
      dsimp [c,q]
      ring

end RitzPk.Completion.Public.AvailableHost

namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric MeasureTheory
open Public.AvailableHost
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open scoped Classical Distributions ENNReal

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

def scale (_F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH) : ℝ :=
  Metric.diam (M.T host).cell*ρ

theorem scale_pos : 0<F.scale := mul_pos hH hρ

def placement : E (n+1) :=
  simplexHostCenter (physicalBasis M host haffine)-F.scale • center

def mesh (J : ℕ) : BoundaryFittedMesh (hostOpen M host) :=
  fittedHostMesh M host haffine (F.fill J) (F.finite J) (F.space J) (F.outer J)

theorem mesh_shape (J : ℕ) : (F.mesh J).ShapeBound κ :=
  fun s => F.shape J s.val s.property.1 s.property.2

theorem mesh_maximum_eq (hd : 2 ≤ n+1) (J : ℕ) :
    (F.mesh J).maxDiameter=Metric.diam (M.T host).cell :=
  fittedHostMesh_maximum_eq hd M host haffine (F.fill J) (F.finite J) (F.space J) (F.outer J)

theorem mesh_minimum_lower (J : ℕ) :
    a*Metric.diam (M.T host).cell*I.ratio^(2*(I.intercept+I.slope*J)) ≤
      (F.mesh J).minDiameter := by
  obtain ⟨s,hs⟩ := ((F.mesh J).minDiameter_isLeast (M.interiorsNonempty host)).1
  exact hs ▸ (F.diameter J s.val s.property.1 s.property.2).1

theorem mesh_minimum_positive (ha : 0<a) (J : ℕ) : 0<(F.mesh J).minDiameter :=
  (mul_pos (mul_pos ha hH) (pow_pos I.ratio_pos _)).trans_le (F.mesh_minimum_lower J)

/-- The entire placed closed canonical body is strictly inside the
original host. The composite is one literal positive similarity. -/
theorem placed_body_inside :
    physicalSectionScale F.placement F.scale '' closure (S.geometry.outer : Set (E (n+1))) ⊆
      (hostOpen M host : Set (E (n+1))) := by
  have h := F.coreInside
  rw [affineSectionScale_after_center] at h
  exact h

theorem placed_open_inside : affinePlacedOpen F.placement F.scale_pos S.geometry.outer ≤ hostOpen M host := by
  intro x hx
  exact F.placed_body_inside (Set.image_mono subset_closure hx)

/-- The literal placed top-cell complex is retained, rather than merely
a geometrically coincident carrier or a smaller interpolation subspace. -/
theorem placed_complex_le (J : ℕ) :
    (affinePlacedMesh (I.input J).mesh F.placement F.scale_pos).complex ≤ (F.mesh J).complex := by
  have h := F.retained J
  rw [centeredCanonicalComplex,affinePlacement_after_center] at h
  intro s hs
  have hs' : s ∈ (restrictComplex (F.fill J)
      (physicalSectionScale (simplexHostCenter (physicalBasis M host haffine))
        F.scale '' (physicalSectionScale (-center) 1 ''
          closure (S.geometry.outer : Set (E (n+1)))))).faces := by
    unfold scale
    rw [h]
    exact hs
  exact hs'.1

theorem source_inside (J : ℕ) :
    physicalSectionScale F.placement F.scale '' tsupport ((I.input J).w : E (n+1) → ℝ) ⊆
      (hostOpen M host : Set (E (n+1))) :=
  (Set.image_mono ((I.input J).w.tsupport_subset.trans subset_closure)).trans F.placed_body_inside

/-- Every filling cell touching the actual computational frontier lies
in the fixed collar, so its scale does not decay with canonical depth. -/
theorem boundary_cell_in_collar (J : ℕ) (s : simplicialTopCells (F.fill J))
    (hcontact : (simplicialTopCellHull (F.fill J) s ∩ frontier (D : Set (E (n+1)))).Nonempty) :
    s.val ∈ F.collar.faces := by
  have hs := s.property.1
  rw [F.faces J] at hs
  rcases hs with hs | hs
  · obtain ⟨x,hxs,hxD⟩ := hcontact
    have hxcore := _root_.Geometry.SimplicialComplex.convexHull_subset_space hs hxs
    rw [physicalPlacedStageComplex_space,centeredCanonicalComplex,
      physicalPlacedStageComplex_space,(I.input J).mesh.carrier_eq] at hxcore
    have hxHost := F.coreInside hxcore
    have hx : x ∈ (D : Set (E (n+1))) := M.interiorsFit host hxHost
    exact False.elim (hxD.2 (by simpa only [D.isOpen.interior_eq] using hx))
  · exact hs

theorem boundary_cell_diameter (J : ℕ) (s : simplicialTopCells (F.fill J))
    (hcontact : (simplicialTopCellHull (F.fill J) s ∩ frontier (D : Set (E (n+1)))).Nonempty) :
    a*Metric.diam (M.T host).cell ≤ Metric.diam (simplicialTopCellHull (F.fill J) s) :=
  (F.collarBounds.2 ⟨s.val,F.boundary_cell_in_collar J s hcontact,s.property.2⟩).1

theorem parent_boundary (J : ℕ) (s : simplicialTopCells (F.fill J))
    (x : E (n+1)) (hx : x ∈ simplicialTopCellHull (F.fill J) s)
    (hxD : x ∈ frontier (D : Set (E (n+1)))) : x ∈ frontier (M.T host).cell := by
  refine ⟨?_,?_⟩
  · exact subset_closure (((F.fill J).convexHull_subset_space s.property.1).trans_eq (F.space J) hx)
  · intro hxHost
    exact hxD.2 (by simpa only [D.isOpen.interior_eq] using M.interiorsFit host hxHost)

def convexCover (_F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)
    (J : ℕ) :
    letI : Fintype (simplicialTopCells (I.input J).mesh.complex) :=
      (simplicialTopCells_finite _ (I.input J).mesh.finite_faces).fintype
    ConvexCellCover S.geometry.outer (simplicialTopCellHull (I.input J).mesh.complex) := by
  apply affineMeshConvexCover (I.input J).mesh S.outerConvex S.outerActual
  obtain ⟨x,hx⟩ := S.geometry.parentNonempty
  exact ⟨x,S.geometry.parentCompactInOuter (subset_closure hx)⟩

def hostBounded (_F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH) :
    Bornology.IsBounded (hostOpen M host : Set (E (n+1))) :=
  (M.T host).compactCell.isBounded.subset interior_subset

/-- The actual local positive certificate is used only to supply its
signed component below. This does not strengthen the original host bank. -/
def positiveCertificate (hd : 2≤n+1) (J : ℕ) :
    PositiveStageCertificate (affineTrialStage (hostOpen M host) F.hostBounded k (F.mesh J))
      (hostOpen M host : Set (E (n+1))) (I.signal*I.growth^J) I.reaction :=
  affineCanonical_placedGlobalCertificate hd F.hostBounded (I.input J) (F.convexCover J)
    F.placement F.scale_pos (F.mesh J) F.placed_open_inside (F.placed_complex_le J)
    (hostOpen M host : Set (E (n+1))) (F.source_inside J) (I.positive J)

private def rescalePositive {d : ℕ} {T : TrialStage d} {K : Set (E d)}
    {s g C : ℝ} (hC : 0 < C) (P : PositiveStageCertificate T K (s*g) C) :
    SignedStageCertificate T K ((s/C)*g) 1 where
  input := P.input
  support := P.support
  unit := P.unit
  dual := C⁻¹ • P.dual
  signal_bound := by
    change _ ≤ |H01_dirichlet T.D
      (H01_test _ P.input)
      (C⁻¹ • (P.dual : H01 _))|
    rw [show H01_dirichlet T.D
        (H01_test _ P.input)
        (C⁻¹ • (P.dual : H01 _)) =
        C⁻¹ * H01_dirichlet T.D
          (H01_test _ P.input) P.dual by
      simp only [H01_dirichlet,map_smul,real_inner_smul_right],
      abs_mul,abs_of_pos (inv_pos.mpr hC)]
    have h := mul_le_mul_of_nonneg_left P.signal_bound
      (inv_pos.mpr hC).le
    convert! h using 1 <;> simp only [div_eq_mul_inv] <;> ring
  allProbe := by
    intro v
    change |H01_dirichlet T.D v
      (C⁻¹ • (P.dual : H01 _))| ≤ _
    rw [show H01_dirichlet T.D v
        (C⁻¹ • (P.dual : H01 _)) =
        C⁻¹ * H01_dirichlet T.D v P.dual by
      simp only [H01_dirichlet,map_smul,real_inner_smul_right],
      abs_mul,abs_of_pos (inv_pos.mpr hC)]
    have h := mul_le_mul_of_nonneg_left (P.allProbe v)
      (inv_pos.mpr hC).le
    simpa only [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] using h

/-- Normalize only the dual by the actual positive reaction constant.
The smooth source, its support and its squared energy are unchanged. -/
def certificate (hd : 2≤n+1) (J : ℕ) :
    SignedStageCertificate (affineTrialStage (hostOpen M host) F.hostBounded k (F.mesh J))
      (hostOpen M host : Set (E (n+1))) ((I.signal/I.reaction)*I.growth^J) 1 :=
  rescalePositive I.reaction_pos (F.positiveCertificate hd J)

theorem certificate_energy (hd : 2≤n+1) (J : ℕ) :
    ‖H01_gradient (hostOpen M host) (H01_test _ (F.certificate hd J).input)‖^2 ≤
      F.scale^((n+1)-2) *
        ((I.sourceGradient/I.ratio^(2*(I.intercept+I.slope*J))) *
          ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
            (I.input 0).bounded.isCompact_closure‖)^2 :=
  affineCanonical_placedGlobalCertificate_energy hd F.hostBounded (I.input J) (F.convexCover J)
    F.placement F.scale_pos (F.mesh J) F.placed_open_inside (F.placed_complex_le J)
    (hostOpen M host : Set (E (n+1))) (F.source_inside J) (I.positive J)
    (closure (S.geometry.outer : Set (E (n+1)))) (I.input 0).bounded.isCompact_closure
    ((I.input J).w.tsupport_subset.trans subset_closure)

/-- Exact separation of the actual host scale, one fixed source-energy
coefficient and one generation base. This is a squared-energy statement. -/
theorem certificate_energy_generation (hd : 2≤n+1) (J : ℕ) :
    let C₀ := I.sourceGradient *
      ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
        (I.input 0).bounded.isCompact_closure‖
    ‖H01_gradient (hostOpen M host) (H01_test _ (F.certificate hd J).input)‖^2 ≤
      (ρ^((n+1)-2)*(C₀/I.ratio^(2*I.intercept))^2) *
        (Metric.diam (M.T host).cell)^((n+1)-2) *
        (AffineInsertionScale.energyBase I.ratio I.slope)^J := by
  let C₀ := I.sourceGradient *
    ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
      (I.input 0).bounded.isCompact_closure‖
  have h := F.certificate_energy hd J
  have he :
      F.scale^((n+1)-2) *
        ((I.sourceGradient/I.ratio^(2*(I.intercept+I.slope*J))) *
          ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
            (I.input 0).bounded.isCompact_closure‖)^2 =
      (ρ^((n+1)-2)*(C₀/I.ratio^(2*I.intercept))^2) *
        (Metric.diam (M.T host).cell)^((n+1)-2) *
        (AffineInsertionScale.energyBase I.ratio I.slope)^J := by
    have hc : (I.sourceGradient/I.ratio^(2*(I.intercept+I.slope*J))) *
          ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
            (I.input 0).bounded.isCompact_closure‖ =
        C₀/I.ratio^(2*(I.intercept+I.slope*J)) := by dsimp [C₀]; ring
    rw [hc,AffineInsertionScale.squared_generation_identity]
    dsimp [scale]
    rw [mul_pow]
    ring
  exact h.trans_eq he

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
