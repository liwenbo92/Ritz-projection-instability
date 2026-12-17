import RitzPk.Completion.Geometry.PersistentReferenceInheritedOrder
import RitzPk.Completion.Geometry.PersistentReferenceBirthBounds
import RitzPk.Completion.Geometry.PersistentReplacementOrder
import RitzPk.Completion.Core.PersistentFixedClock

/-!
# Constructed birth history of actual persistent cells

Initial cells start a birth record, actual ordered grids preserve that
record and add their dyadic gap, and a whole-boundary replacement retains
all exterior records literally while only inserted cells start new
births. The recorded affine identity and scalar are proved by the
constructors. No existence of a complete mesh history is assumed here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Geometry.Collar (simplexBoundaryComplex)
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Analysis.ScaleSelection Set
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

structure CellLineage (level : ℕ) (current : AffineBasis (Fin (d+1)) ℝ (E d)) where
  birthStage : ℕ
  birthLevel : ℕ
  age : ℕ
  clock : birthLevel + age = level
  birth : AffineBasis (Fin (d+1)) ℝ (E d)
  descendant : BirthDescendant birth
  basis_eq : descendant.basis = current
  scale_eq : descendant.coordinates.scale = dyadic age

namespace CellLineage

def root (stage level : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) : CellLineage level b where
  birthStage := stage
  birthLevel := level
  age := 0
  clock := Nat.add_zero level
  birth := b
  descendant := BirthDescendant.root b
  basis_eq := rfl
  scale_eq := by simp only [BirthDescendant.root, CoordinateSimilarity.refl, dyadic, pow_zero]

/-- Re-express the current basis by a proved equality; no birth or
metric information is changed. -/
def rebase {level : ℕ} {b c : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) (he : b = c) : CellLineage level c where
  birthStage := L.birthStage
  birthLevel := L.birthLevel
  age := L.age
  clock := L.clock
  birth := L.birth
  descendant := L.descendant
  basis_eq := L.basis_eq.trans he
  scale_eq := L.scale_eq

theorem birthLevel_le {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) : L.birthLevel ≤ level := by
  exact (Nat.le_add_right L.birthLevel L.age).trans_eq L.clock

theorem age_eq_sub {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) : L.age = level - L.birthLevel := by
  have h := L.clock
  omega

theorem scale_eq_gap {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) : L.descendant.coordinates.scale = dyadic (level-L.birthLevel) := by
  rw [L.scale_eq, L.age_eq_sub]

theorem scale_mul_birthLevel {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) : L.descendant.coordinates.scale * dyadic L.birthLevel = dyadic level := by
  rw [L.scale_eq, dyadic, dyadic, dyadic, ← pow_add]
  congr 1
  exact (Nat.add_comm _ _).trans L.clock

/-- The exact actual child basis is descended from the same birth chart.
The only numerical change is multiplication by the dyadic grid scale. -/
def refine {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) (q : ℕ) (v : Fin d → Fin (2^q))
    (σ : Equiv.Perm (Fin d)) :
    CellLineage (level+q) (macroGridCellBasis b (2^q) (pow_pos (by norm_num) q) v σ) where
  birthStage := L.birthStage
  birthLevel := L.birthLevel
  age := L.age+q
  clock := by rw [← Nat.add_assoc, L.clock]
  birth := L.birth
  descendant := L.descendant.refine (2^q) (pow_pos (by norm_num) q) v σ
  basis_eq := by
    change macroGridCellBasis L.descendant.basis _ _ _ _ = _
    rw [L.basis_eq]
  scale_eq := by
    change L.descendant.coordinates.scale * (((2^q : ℕ) : ℝ)⁻¹) = dyadic (L.age+q)
    rw [L.scale_eq]
    simp only [dyadic, Nat.cast_pow, Nat.cast_ofNat, pow_add, one_div, inv_pow]

/-- A reference lower bound obtained once at creation stays valid after
all inherited refinements, with the current stage's smaller geometric
factor. The retained scalar clock lemma supplies the arithmetic. -/
theorem lower_of_birth {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) {J : ℕ} {a c rho : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hstage : L.birthStage ≤ J)
    (hbirth : a*dyadic L.birthLevel*rho^L.birthStage ≤ Metric.diam (affineBasisHull L.birth))
    (hdesc : c*(L.descendant.coordinates.scale*Metric.diam (affineBasisHull L.birth)) ≤
      Metric.diam (affineBasisHull b)) :
    (c*a)*dyadic level*rho^J ≤ Metric.diam (affineBasisHull b) := by
  apply RitzPk.Completion.PersistentFixed.descendant_minimum_of_creation
    ha hc hrho hrho1 L.birthLevel_le hstage hbirth
  simpa only [L.scale_eq_gap, mul_assoc] using hdesc

theorem upper_of_birth {level : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level b) {a c : ℝ} (hc : 0 ≤ c)
    (hbirth : Metric.diam (affineBasisHull L.birth) ≤ a*dyadic L.birthLevel)
    (hdesc : Metric.diam (affineBasisHull b) ≤
      c*(L.descendant.coordinates.scale*Metric.diam (affineBasisHull L.birth))) :
    Metric.diam (affineBasisHull b) ≤ (c*a)*dyadic level := by
  calc
    _ ≤ c*(L.descendant.coordinates.scale*Metric.diam (affineBasisHull L.birth)) := hdesc
    _ ≤ c*(L.descendant.coordinates.scale*(a*dyadic L.birthLevel)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbirth L.descendant.coordinates.scale_pos.le) hc
    _ = (c*a)*(L.descendant.coordinates.scale*dyadic L.birthLevel) := by ring
    _ = _ := by rw [L.scale_mul_birthLevel]

end CellLineage

abbrev MeshLineage (R : FixedRealization D) (O : Order R.mesh) (level : ℕ) :=
  ∀ i : Fin R.mesh.n, CellLineage level (orderedReferenceBasis R.mesh O i)

def initialLineage (R : FixedRealization D) (O : Order R.mesh) : MeshLineage R O 0 :=
  fun i => CellLineage.root 0 0 (orderedReferenceBasis R.mesh O i)

namespace Grid

/-- Every actual fine cell inherits its actual old parent birth record.
The ordered-basis equality is the bridge from grid labels to mesh cells. -/
def lineageRefine (R : FixedRealization D) (O : Order R.mesh) {level : ℕ}
    (L : MeshLineage R O level) (q : ℕ) :
    MeshLineage (rawFixedSubdivision R O (2^q) (pow_pos (by norm_num) q)).realization
      (inheritedOrder R O (2^q) (pow_pos (by norm_num) q)) (level+q) := by
  intro i
  let hN : 0 < 2^q := pow_pos (by norm_num) q
  let a := (enumeration R.mesh O (2^q) hN).symm i
  let r := chainLabel R.mesh O (2^q) hN a
  have he : bases R.mesh O a.1 (2^q) hN r =
      orderedReferenceBasis (rawMesh R O (2^q) hN)
        (inheritedOrder R O (2^q) hN) i := by
    simpa only [a, Equiv.apply_symm_apply] using
      (inherited_orderedReferenceBasis R O (2^q) hN a).symm
  exact ((L a.1).refine q r.val.1 r.val.2).rebase he

end Grid

section Replacement
variable (R : FixedRealization D) (O : Order R.mesh) {level : ℕ}
  (L : MeshLineage R O level) (stage : ℕ) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))

/-- Sum indices make the Type-valued construction explicit. In
particular no Prop-valued index case disjunction is eliminated into
the Type-valued lineage record. -/
def replacementLineageAt (a : FixedHost.Index R host N) :
    CellLineage level
      (orderedReferenceBasis (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
        (FixedHost.enumeration R host N a)) :=
  match a with
  | .inl i => (L i.val).rebase
      (wholeBoundaryOrder_orderedBasis_exterior R O host N i.val i.property).symm
  | .inr s => CellLineage.root stage level
      (orderedReferenceBasis (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
        (FixedHost.insertedIndex R host N s))

/-- Only genuinely inserted cells acquire a new birth; retained exterior
cells keep their exact original birth and accumulated grid contraction. -/
def replacementLineage
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex) :
    MeshLineage (replacementRawSubdivision R host N hboundary).realization
      (wholeBoundaryOrder R O host N) level := by
  intro j
  exact (replacementLineageAt R O L stage host N
    ((FixedHost.enumeration R host N).symm j)).rebase
      (by rw [Equiv.apply_symm_apply] <;> rfl)

@[simp] theorem replacementLineage_exterior_birthStage
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex)
    (i : Fin R.mesh.n) (hi : i ≠ host) :
    (replacementLineage R O L stage host N hboundary
      (FixedHost.exteriorIndex R host N i hi)).birthStage = (L i).birthStage := by
  change (replacementLineageAt R O L stage host N ((FixedHost.enumeration R host N).symm
    (FixedHost.enumeration R host N (.inl ⟨i,hi⟩)))).birthStage = _
  rw [Equiv.symm_apply_apply] <;> rfl

@[simp] theorem replacementLineage_inserted_birthStage
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex)
    (s : simplicialTopCells N.complex) :
    (replacementLineage R O L stage host N hboundary
      (FixedHost.insertedIndex R host N s)).birthStage = stage := by
  change (replacementLineageAt R O L stage host N ((FixedHost.enumeration R host N).symm
    (FixedHost.enumeration R host N (.inr s)))).birthStage = _
  rw [Equiv.symm_apply_apply] <;> rfl

end Replacement
end RitzPk.Completion.Geometry.PersistentReference
