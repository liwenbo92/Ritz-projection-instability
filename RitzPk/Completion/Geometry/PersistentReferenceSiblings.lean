import RitzPk.Completion.Geometry.PersistentReferenceInheritedOrder

/-!
# Actual corner reservoir and fresh sibling in a persistent grid

The zero and constant-one integer bases, both with the identity chain,
are genuine cells of the current ordered grid. Their complete ordered
reference bases are identified, and the two actual current indices are
proved distinct. Replacing the sibling therefore retains the reservoir
as a literal exterior cell. No mesh containing an unrelated grid is
assumed. The sibling uses the last vertex of the original ordered basis.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

variable {d : ℕ}

/-- The second constant integer base exists at every resolution N≥2. -/
def oneGridBase (N : ℕ) (hN : 2 ≤ N) : Fin d → Fin N :=
  fun _ => ⟨1, by omega⟩

theorem orderedCellAdmissible_oneGridBase (N : ℕ) (hN : 2 ≤ N) :
    orderedCellAdmissible N (by omega) (oneGridBase (d := d) N hN)
      (Equiv.refl (Fin d)) := by
  apply (orderedCellAdmissible_iff_base_rank_order N (by omega) _ _).mpr
  exact ⟨fun _ _ _ => le_rfl, fun _ _ hij _ => hij⟩

def cornerLabel (N : ℕ) (hN : 0 < N) : OrderedGridCellLabel d N hN :=
  ⟨(zeroGridBase N hN, Equiv.refl _), orderedCellAdmissible_zeroGridBase N hN⟩

def siblingLabel (N : ℕ) (hN : 2 ≤ N) : OrderedGridCellLabel d N (by omega) :=
  ⟨(oneGridBase N hN, Equiv.refl _), orderedCellAdmissible_oneGridBase N hN⟩

theorem gridOrigin_oneGridBase (N : ℕ) (hN : 2 ≤ N) :
    gridOrigin (oneGridBase (d := d) N hN) =
      (N : ℝ)⁻¹ • chainVertex (Equiv.refl (Fin d)) (Fin.last d) := by
  ext j
  simp only [gridOrigin, oneGridBase, Nat.cast_one, chainVertex_last,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, one_div]

section Affine
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The chosen sibling is a translated copy of the corner reservoir,
with exactly the same scale. Its shift uses the last ordered vertex. -/
theorem sibling_basis_apply (b : AffineBasis (Fin (d+1)) ℝ V)
    (N : ℕ) (hN : 2 ≤ N) (j : Fin (d+1)) :
    macroGridBases b N (by omega) (siblingLabel N hN) j =
      b 0 + (N : ℝ)⁻¹ • (b (Fin.last d)-b 0) +
        (N : ℝ)⁻¹ • (b j-b 0) := by
  let A := macroReferenceMap b
  have hzero : A (0 : Fin d → ℝ) = b 0 := by
    simpa only [A, chainVertex_zero] using
      macroReferenceMap_chainVertex b (0 : Fin (d+1))
  have hlin (i : Fin (d+1)) :
      A.linear (chainVertex (Equiv.refl (Fin d)) i) = b i-b 0 := by
    simpa only [A, vsub_eq_sub, sub_zero, macroReferenceMap_chainVertex,
      hzero] using A.linearMap_vsub (chainVertex (Equiv.refl (Fin d)) i) 0
  change A (gridCellBasis N (by omega) (oneGridBase N hN) (Equiv.refl _) j) = _
  rw [gridCellBasis_apply, gridOrigin_oneGridBase]
  have hA (z : Fin d → ℝ) : A z = A.linear z + A 0 := by
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Fin d → ℝ) z
  rw [hA, map_add, map_smul, map_smul, hlin, hlin, hzero]
  abel

theorem corner_basis_apply (b : AffineBasis (Fin (d+1)) ℝ V)
    (N : ℕ) (hN : 0 < N) (j : Fin (d+1)) :
    macroGridBases b N hN (cornerLabel N hN) j =
      b 0 + (N : ℝ)⁻¹ • (b j-b 0) :=
  markedMacroCellBasis_apply b N hN j

/-- This argument proves a difference of actual vertices, rather than
relying on uniqueness of the possibly redundant generating labels. -/
theorem corner_sibling_basis_ne (hd : 0 < d)
    (b : AffineBasis (Fin (d+1)) ℝ V) (N : ℕ) (hN : 2 ≤ N) :
    macroGridBases b N (by omega) (cornerLabel N (by omega)) ≠
      macroGridBases b N (by omega) (siblingLabel N hN) := by
  intro he
  have h0 := congrArg (fun B : AffineBasis (Fin (d+1)) ℝ V => B 0) he
  rw [corner_basis_apply, sibling_basis_apply] at h0
  simp only [sub_self, smul_zero, add_zero] at h0
  have hz : (N : ℝ)⁻¹ • (b (Fin.last d)-b 0) = 0 := by
    apply add_left_cancel (a := b 0)
    simpa only [add_zero] using h0.symm
  have hNpos : 0 < (N : ℝ)⁻¹ := gridScale_pos N (by omega)
  have hb : b (Fin.last d) = b 0 := sub_eq_zero.mp
    ((smul_eq_zero.mp hz).resolve_left hNpos.ne')
  have heq := congrArg Fin.val (b.ind.injective hb)
  simp only [Fin.val_last, Fin.val_zero] at heq
  omega

end Affine

namespace Grid
variable {D : TopologicalSpace.Opens (E d)}

local instance siblingGridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

/-- The actual finite index of a declared generating label. -/
def labelIndex (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    Fin (rawMesh R O N hN).n :=
  enumeration R.mesh O N hN
    ⟨i, basisTopIndex (bases R.mesh O i N hN)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O i) N hN) q⟩

@[simp] theorem labelIndex_parent (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    rawParent R O N hN (labelIndex R O N hN i q) = i := by
  simp only [rawParent, labelIndex, Equiv.symm_apply_apply]

theorem labelIndex_reference (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    ((rawMesh R O N hN).T (labelIndex R O N hN i q)).refCell =
      affineBasisHull (bases R.mesh O i N hN q) := by
  let a : Index R.mesh O N hN :=
    ⟨i,basisTopIndex (bases R.mesh O i N hN)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O i) N hN) q⟩
  change carrier R.mesh O N hN
    ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN a)) = _
  rw [Equiv.symm_apply_apply]
  simp only [a, carrier, referenceMesh, basisTopIndex_hull, basisHull, affineBasisHull]

@[simp] theorem labelIndex_forward (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    ((rawMesh R O N hN).T (labelIndex R O N hN i q)).forward =
      (R.mesh.T i).forward := by
  simp only [rawMesh, labelIndex, Equiv.symm_apply_apply, cell, Host.restrictCell]

theorem labelIndex_basis (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    orderedReferenceBasis (rawMesh R O N hN) (inheritedOrder R O N hN)
      (labelIndex R O N hN i q) = bases R.mesh O i N hN q :=
  inherited_orderedReferenceBasis_of_label R O N hN i q

def reservoirIndex (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin R.mesh.n) : Fin (rawMesh R O N hN).n :=
  labelIndex R O N hN i (cornerLabel N hN)

def siblingIndex (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 2 ≤ N) (i : Fin R.mesh.n) :
    Fin (rawMesh R O N (by omega)).n :=
  labelIndex R O N (by omega) i (siblingLabel N hN)

theorem reservoirIndex_ne_siblingIndex (hd : 0 < d)
    (R : FixedRealization D) (O : Order R.mesh) (N : ℕ) (hN : 2 ≤ N)
    (i : Fin R.mesh.n) : reservoirIndex R O N (by omega) i ≠ siblingIndex R O N hN i := by
  intro he
  have hb := congrArg
    (orderedReferenceBasis (rawMesh R O N (by omega)) (inheritedOrder R O N (by omega))) he
  change orderedReferenceBasis _ _ (labelIndex R O N (by omega) i (cornerLabel N (by omega))) =
    orderedReferenceBasis _ _ (labelIndex R O N (by omega) i (siblingLabel N hN)) at hb
  rw [labelIndex_basis, labelIndex_basis] at hb
  exact corner_sibling_basis_ne hd (orderedReferenceBasis R.mesh O i) N hN hb

/-- After replacing the actual sibling, the actual reservoir is retained
with precisely the same whole chart and reference carrier. The filling
may depend on all later analytic choices; retention does not. -/
def reservoirAfterReplacement (hd : 0 < d) (R : FixedRealization D)
    (O : Order R.mesh) (N : ℕ) (hN : 2 ≤ N) (i : Fin R.mesh.n)
    (P : BoundaryFittedMesh (FixedHost.referenceOpen (rawMesh R O N (by omega))
      (siblingIndex R O N hN i))) :
    Fin (FixedHost.mesh (rawFixedSubdivision R O N (by omega)).realization
      (siblingIndex R O N hN i) P).n :=
  FixedHost.exteriorIndex (rawFixedSubdivision R O N (by omega)).realization
    (siblingIndex R O N hN i) P (reservoirIndex R O N (by omega) i)
    (reservoirIndex_ne_siblingIndex hd R O N hN i)

theorem reservoirAfterReplacement_cell (hd : 0 < d) (R : FixedRealization D)
    (O : Order R.mesh) (N : ℕ) (hN : 2 ≤ N) (i : Fin R.mesh.n)
    (P : BoundaryFittedMesh (FixedHost.referenceOpen (rawMesh R O N (by omega))
      (siblingIndex R O N hN i))) :
    (FixedHost.mesh (rawFixedSubdivision R O N (by omega)).realization
      (siblingIndex R O N hN i) P).T (reservoirAfterReplacement hd R O N hN i P) =
      (rawMesh R O N (by omega)).T (reservoirIndex R O N (by omega) i) :=
  FixedHost.exterior_cell _ _ _ _ _

end Grid
end RitzPk.Completion.Geometry.PersistentReference
