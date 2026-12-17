import RitzPk.Geometry.CanonicalDualFields
import RitzPk.Interface.FullFieldSobolev
import RitzMain.Suspension.SuspensionPhysicalVolumes

/-!
Actual same-domain Sobolev realization of the completed canonical dual.

The literal completed mesh supplies all cell facts, closed coverage, and
the AE-disjoint partition. The only added outer-domain geometry is
convexity of its closure and the separate exact identity
`outer = interior (closure outer)`. The second condition is essential:
convexity of the closed carrier alone does not remove internal cracks.

The whole-frontier-zero kernel is identified using every incident cell,
then composed with the constructed FullFieldSobolev equivalence. No H01
membership, equivalence, or desired energy identity is accepted as input.
The resulting mixed pairing quantifies over every actual fullAffineP
probe on this same outer domain and retains the complete collar term.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal

variable {d : ℕ}

/-- Finite actual top cells cover the closed carrier as well as the
actual open domain. Closedness of their finite union supplies the extra
closure step; it supplies no equality of open domains. -/
theorem boundaryFittedTopCellUnion_eq_closure
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) :
    (⋃ s : simplicialTopCells M.complex, simplicialTopCellHull M.complex s) =
      closure (D : Set (E d)) := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx
    rw [← M.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1 hs
  · exact closure_minimal
      (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq)
      (isCompact_iUnion (simplicialTopCellHull_isCompact M.complex)).isClosed

/-- The actual common-face identity, distinct top-cell vertex sets, and
null lower-dimensional faces derive the AE partition. -/
theorem boundaryFittedTopCells_aeDisjoint
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) :
    Pairwise (fun s t : simplicialTopCells M.complex => AEDisjoint volume
      (simplicialTopCellHull M.complex s) (simplicialTopCellHull M.complex t)) := by
  intro s t hst
  have hHull (a : simplicialTopCells M.complex) :
      affineBasisHull (physicalTopCellBasis M.complex a) = simplicialTopCellHull M.complex a := by
    simp only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull]
  rw [← hHull s,← hHull t]
  apply affineBasisHulls_aedisjoint_of_common_face
    (physicalTopCellBasis M.complex s) (physicalTopCellBasis M.complex t)
  · rw [hHull s,hHull t,range_physicalTopCellBasis,range_physicalTopCellBasis]
    simpa only [simplicialTopCellHull,Finset.coe_inter] using
      M.complex.convexHull_inter_convexHull s.property.1 t.property.1
  · intro he
    apply hst
    apply Subtype.ext
    apply Finset.coe_injective
    simpa only [range_physicalTopCellBasis] using he

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

abbrev CompletedCell (n : ℕ) := simplicialTopCells (G.completedMesh n).complex

noncomputable instance completedCellFintype (n : ℕ) : Fintype (G.CompletedCell n) :=
  (simplicialTopCells_finite _ (G.completedMesh n).finite_faces).fintype

abbrev completedCells (n : ℕ) := simplicialTopCellHull (G.completedMesh n).complex

theorem completedCells_union (n : ℕ) :
    (⋃ s : G.CompletedCell n, G.completedCells n s) = closure (G.outer : Set (E d)) :=
  boundaryFittedTopCellUnion_eq_closure (G.completedMesh n)

theorem completedCells_aeDisjoint (n : ℕ) :
    Pairwise (fun s t : G.CompletedCell n => AEDisjoint volume
      (G.completedCells n s) (G.completedCells n t)) :=
  boundaryFittedTopCells_aeDisjoint (G.completedMesh n)

/-- A selected actual outer incidence represents the entire matched
trace: matching transports its value to every other incident top cell. -/
theorem completedOuterCell_incident (n : ℕ)
    (x : frontier (G.outer : Set (E d))) :
    x.val ∈ G.completedCells n
      (G.completedSumIndex n (Sum.inr (G.outerCollarTopCell x))) := by
  unfold completedCells
  rw [← G.completedSumIndex_cell n (Sum.inr (G.outerCollarTopCell x))]
  exact G.outerCollarTopCell_incident x

theorem completedOuterZero_iff_boundaryZero (n k : ℕ)
    (p : meshMatchedPk (G.completedMesh n) k) :
    p ∈ G.completedOuterZero n k ↔
      p ∈ boundaryZeroMatchedPk G.outer (fun _ : G.CompletedCell n => k) (G.completedCells n) := by
  constructor
  · intro hp s y hsy hy
    let x : frontier (G.outer : Set (E d)) := ⟨y,hy⟩
    change G.completedOuterTrace n k p = 0 at hp
    have hz := congrFun hp x
    change (p.val (G.completedSumIndex n (Sum.inr (G.outerCollarTopCell x)))).val y = 0 at hz
    exact (p.property s (G.completedSumIndex n (Sum.inr (G.outerCollarTopCell x))) y
      hsy (G.completedOuterCell_incident n x)).trans hz
  · intro hp
    change G.completedOuterTrace n k p = 0
    funext x
    exact hp (G.completedSumIndex n (Sum.inr (G.outerCollarTopCell x))) x.val
      (G.completedOuterCell_incident n x) x.property

/-- This equivalence changes only the proven boundary predicate. Its
underlying complete matched polynomial field is unchanged. -/
def completedOuterZeroBoundaryEquiv (n k : ℕ) :
    G.completedOuterZero n k ≃ₗ[ℝ]
      boundaryZeroMatchedPk G.outer (fun _ : G.CompletedCell n => k) (G.completedCells n) where
  toFun p := ⟨p.val,(G.completedOuterZero_iff_boundaryZero n k p.val).mp p.property⟩
  invFun p := ⟨p.val,(G.completedOuterZero_iff_boundaryZero n k p.val).mpr p.property⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl
  map_add' p q := Subtype.ext rfl
  map_smul' a p := Subtype.ext rfl

/-- The actual mesh discharges every cell/cover premise. Both remaining
premises concern the actual outer open set, explicitly including the
condition which rules out internal cracks. -/
def completedConvexCellCover
    (hconv : Convex ℝ (closure (G.outer : Set (E d))))
    (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))
    (n : ℕ) : ConvexCellCover G.outer (G.completedCells n) where
  cellCompact := simplicialTopCellHull_isCompact (G.completedMesh n).complex
  cellConvex := fun _ => convex_convexHull ℝ _
  cellInterior := topCellInterior_nonempty (G.completedMesh n).complex
  unionConvex := by rw [G.completedCells_union n]; exact hconv
  unionInterior := by
    rw [G.completedCells_union n,← hactual]
    obtain ⟨x,hx⟩ := G.parentNonempty
    exact ⟨x,G.parentCompactInOuter (subset_closure hx)⟩
  domain_eq := by rw [G.completedCells_union n]; exact hactual

abbrev completedFullPk (n k : ℕ) :=
  fullAffinePk G.outer k (G.completedCells n)
    (simplicialTopCellHull_measurableSet (G.completedMesh n).complex)
    (simplicialTopCellHull_isBounded (G.completedMesh n).complex)

variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- The actual full Dirichlet space on the literal completed mesh is
equivalent to its complete actual outer-zero matched-field kernel. -/
def completedSobolevEquiv (n k : ℕ) :
    G.completedFullPk n k ≃ₗ[ℝ] G.completedOuterZero n k :=
  ((G.completedConvexCellCover hconv hactual n).fullBoundaryEquiv
    (fun _ : G.CompletedCell n => k)).trans (G.completedOuterZeroBoundaryEquiv n k).symm

theorem completedSobolevEquiv_symm_value (n k : ℕ) (p : G.completedOuterZero n k) :
    (H01_value G.outer ((G.completedSobolevEquiv hconv hactual n k).symm p : H01 G.outer) :
      E d → ℝ) =ᵐ[volume] gluedPk p.val :=
  (G.completedConvexCellCover hconv hactual n).fullBoundaryEquiv_symm_value
    (fun _ : G.CompletedCell n => k) (G.completedOuterZeroBoundaryEquiv n k p)

theorem completedSobolevEquiv_symm_gradient (n k : ℕ) (p : G.completedOuterZero n k) :
    (H01_gradient G.outer ((G.completedSobolevEquiv hconv hactual n k).symm p : H01 G.outer) :
      E d → E d) =ᵐ[volume] gradient (gluedPk p.val) :=
  (G.completedConvexCellCover hconv hactual n).fullBoundaryEquiv_symm_gradient
    (fun _ : G.CompletedCell n => k) (G.completedOuterZeroBoundaryEquiv n k p)

theorem completedSobolevEquiv_energy (n k : ℕ) (u v : G.completedFullPk n k) :
    H01_dirichlet G.outer (u : H01 G.outer) (v : H01 G.outer) =
      meshFieldEnergy (G.completedMesh n) k
        (G.completedSobolevEquiv hconv hactual n k u).val
        (G.completedSobolevEquiv hconv hactual n k v).val :=
  (G.completedConvexCellCover hconv hactual n).fullBoundaryEquiv_energy
    (fun _ : G.CompletedCell n => k) (G.completedCells_aeDisjoint n) u v

theorem completedSobolevEquiv_symm_energy (n k : ℕ)
    (p q : G.completedOuterZero n k) :
    H01_dirichlet G.outer ((G.completedSobolevEquiv hconv hactual n k).symm p : H01 G.outer)
      ((G.completedSobolevEquiv hconv hactual n k).symm q : H01 G.outer) =
      meshFieldEnergy (G.completedMesh n) k p.val q.val := by
  rw [G.completedSobolevEquiv_energy hconv hactual n k,
    (G.completedSobolevEquiv hconv hactual n k).apply_symm_apply,
    (G.completedSobolevEquiv hconv hactual n k).apply_symm_apply]

variable (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- The ordinary-cap core and complete collar now give an actual member
of the whole same-domain finite-element trial space. -/
def canonicalDualFull (n : ℕ) (x : G.Trace g k) (c : ℝ) : G.completedFullPk n k :=
  (G.completedSobolevEquiv hconv hactual n k).symm
    (G.canonicalDualOuterZero g k hk hconn n x c)

abbrev canonicalDualH01 (n : ℕ) (x : G.Trace g k) (c : ℝ) : H01 G.outer :=
  (G.canonicalDualFull hconv hactual g k hk hconn n x c : H01 G.outer)

theorem canonicalDualH01_value (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    (H01_value G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) : E d → ℝ) =ᵐ[volume]
      gluedPk (G.canonicalDualField g k hk hconn n x c) :=
  G.completedSobolevEquiv_symm_value hconv hactual n k
    (G.canonicalDualOuterZero g k hk hconn n x c)

theorem canonicalDualH01_gradient (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    (H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) : E d → E d) =ᵐ[volume]
      gradient (gluedPk (G.canonicalDualField g k hk hconn n x c)) :=
  G.completedSobolevEquiv_symm_gradient hconv hactual n k
    (G.canonicalDualOuterZero g k hk hconn n x c)

theorem canonicalDualH01_cellRep (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (s : G.CompletedCell n) :
    H01_value G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) =ᵐ[volume.restrict (G.completedCells n s)]
      ((G.canonicalDualField g k hk hconn n x c).val s).val := by
  filter_upwards [ae_restrict_of_ae (G.canonicalDualH01_value hconv hactual g k hk hconn n x c),
    ae_restrict_mem (simplicialTopCellHull_measurableSet (G.completedMesh n).complex s)] with y hy hys
  exact hy.trans (gluedPk_on_cell (G.canonicalDualField g k hk hconn n x c) s hys)

/-- The exact physical H01 energy retains the actual collar energy.
No uniform collar or reaction bound is inferred from this identity. -/
theorem canonicalDualH01_energy (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    H01_dirichlet G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c)
      (G.canonicalDualH01 hconv hactual g k hk hconn n x c) =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val x x +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) (G.collarRawSection g k (c,x)) := by
  have he := G.completedSobolevEquiv_symm_energy hconv hactual n k
    (G.canonicalDualOuterZero g k hk hconn n x c) (G.canonicalDualOuterZero g k hk hconn n x c)
  exact he.trans (G.canonicalDualField_energy g k hk hconn hd n x c)

/-- This fixed quadratic bound retains the actual collar term and does
not depend on the terminal depth. -/
def canonicalDualEnergyUpper (x : G.Trace g k) (c : ℝ) : ℝ :=
  (G.meshResponseFrame g k hk).upper x x +
    meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) (G.collarRawSection g k (c,x))

theorem canonicalDualEnergyUpper_nonneg (x : G.Trace g k) (c : ℝ) :
    0 ≤ G.canonicalDualEnergyUpper g k hk x c := by
  apply add_nonneg
  · exact actionPositive_psd _ (G.meshResponseFrame g k hk).barePos
      ((G.meshResponseFrame g k hk).zeroChild x)
  · exact G.collarEnergyAction_psd k (G.collarRawSection g k (c,x))

/-- The actual assembled dual has its own depth-uniform energy bound.
Only positive depth is used for the ordinary-cap response upper bound;
no PhysicalTreeDepth root/collar energy identity is assumed. -/
theorem canonicalDualH01_energy_upper (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (c : ℝ) :
    H01_dirichlet G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c)
      (G.canonicalDualH01 hconv hactual g k hk hconn n x c) ≤
      G.canonicalDualEnergyUpper g k hk x c := by
  have hcore := G.ordinaryCapTree_energy_upper g k hk hconn n hn x
  rw [G.ordinaryCapTree_energy] at hcore
  rw [G.canonicalDualH01_energy hconv hactual g k hk hconn hd]
  exact add_le_add hcore le_rfl

theorem canonicalDualH01_gradient_bound (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (c : ℝ) :
    ‖H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c)‖ ≤
      Real.sqrt (G.canonicalDualEnergyUpper g k hk x c) := by
  apply Real.le_sqrt_of_sq_le
  rw [← H01_dirichlet_self_eq_norm_gradient_sq]
  exact G.canonicalDualH01_energy_upper hconv hactual g k hk hconn hd n hn x c

/-- A single actual gradient norm bound for two fixed root states with
the same raw constant zero, uniform over every positive terminal depth.
Both fixed collar quadratic terms remain present in the bound. -/
theorem canonicalDualH01_pair_gradient_bound (hd : 2 ≤ d)
    (x y : G.Trace g k) (n : ℕ) (hn : 0 < n) (z : G.Trace g k)
    (hz : z = x ∨ z = y) :
    ‖H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n z 0)‖ ≤
      Real.sqrt (G.canonicalDualEnergyUpper g k hk x 0+G.canonicalDualEnergyUpper g k hk y 0) := by
  apply Real.le_sqrt_of_sq_le
  rw [← H01_dirichlet_self_eq_norm_gradient_sq]
  apply (G.canonicalDualH01_energy_upper hconv hactual g k hk hconn hd n hn z 0).trans
  rcases hz with rfl | rfl
  · exact le_add_of_nonneg_right (G.canonicalDualEnergyUpper_nonneg g k hk y 0)
  · exact le_add_of_nonneg_left (G.canonicalDualEnergyUpper_nonneg g k hk x 0)

/-- Every actual full Dirichlet probe is allowed. Its complete core and
collar fields are read by the genuine inverse assembly; neither a chosen
trace lift nor a cap-minimizing probe restriction is substituted. -/
theorem canonicalDualH01_allProbe_pairing (hd : 2 ≤ d) (n : ℕ)
    (x : G.Trace g k) (c : ℝ) (u : G.completedFullPk n k) :
    let P := (G.completedFieldAssembly n k).symm
      (G.completedSobolevEquiv hconv hactual n k u).val
    H01_dirichlet G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) (u : H01 G.outer) =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val
        x ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
          (G.finiteCoreFullCapTreeEquiv g k hk n P.val.1).2.val) +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2 := by
  have he := G.completedSobolevEquiv_energy hconv hactual n k
    (G.canonicalDualFull hconv hactual g k hk hconn n x c) u
  have hread : G.completedSobolevEquiv hconv hactual n k
      (G.canonicalDualFull hconv hactual g k hk hconn n x c) =
      G.canonicalDualOuterZero g k hk hconn n x c :=
    (G.completedSobolevEquiv hconv hactual n k).apply_symm_apply _
  rw [hread,G.canonicalDualOuterZero_val] at he
  exact he.trans (G.canonicalDualField_allProbe_pairing g k hk hconn hd n x c
    (G.completedSobolevEquiv hconv hactual n k u).val)

end PhysicalFrameGeometry
end RitzPk
