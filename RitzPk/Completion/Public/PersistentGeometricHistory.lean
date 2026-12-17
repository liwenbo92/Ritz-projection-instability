import RitzPk.Completion.Public.PersistentPatchCertificate
import RitzPk.Completion.Public.PersistentPatchBirth
import RitzPk.Completion.Public.PersistentReferenceLineage
import RitzPk.Completion.Public.PolynomialAssembly

/-! From local geometric data to an actual infinite history.
This file has no geometric existence postulate. Refinement, interpolation
and H01 comparison on the specified meshes still need construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory
open scoped Classical ENNReal Distributions Topology

variable {n q k start gap : ℕ} {err : ℝ → ℝ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {W : Levels q err start gap}

structure GeometricRun (Ω : TopologicalSpace.Opens (E (n+1))) (A : Calibration H B)
    (W : Levels q err start gap) where
  domain : ℕ → TopologicalSpace.Opens (E (n+1))
  mesh : ∀ J, MappedMesh (domain J)
  inner : ∀ J, domain J ≤ B
  supportInside : ∀ J, A.support ⊆ (domain J : Set (E (n+1)))
  shape : ∀ J, (mesh J).ShapeBound A.shape
  faces : ∀ J, (mesh J).FaceToFace
  reference : ℕ → MappedMesh Ω
  transitions : Adjacent k reference
  ledger : Ledger transitions W.r H.descendantLower
  physicalCell : ∀ J, Fin (reference J).n ≃ Fin (mesh J).n
  physicalCellLower : ∀ J i, H.liftLower * Metric.diam ((reference J).T i).cell ≤
    Metric.diam ((mesh J).T (physicalCell J i)).cell
  boundaryWitness : ∀ J, ∃ i : Fin (mesh J).n,
    (((mesh J).T i).cell ∩ frontier (domain J : Set (E (n+1)))).Nonempty
  boundary : ∀ J i,
    (((mesh J).T i).cell ∩ frontier (domain J : Set (E (n+1)))).Nonempty →
    H.boundaryLower * dyadic (W.r J) ≤ Metric.diam ((mesh J).T i).cell ∧
      Metric.diam ((mesh J).T i).cell ≤ H.boundaryUpper * dyadic (W.r J)
  maximum : ∀ J, H.coarseLower * dyadic (W.m J) ≤ (mesh J).maxDiameter ∧
    (mesh J).maxDiameter ≤ H.coarseUpper * dyadic (W.m J)
  patch : ∀ J, RetainedPatch A J (W.m J) (reference J) (mesh J) (physicalCell J)
  inserted : ∀ J, range (patch J).embed ⊆ ledger.fresh J
  wrapper : ∀ J t, t ∈ ledger.fresh J → t ∉ range (patch J).embed →
    H.creationLower * dyadic (W.r J) ≤ Metric.diam ((reference J).T t).cell

namespace GeometricRun
variable (Y : GeometricRun Ω A W) (hd : 2 ≤ n+1)

def birth (i : ℕ) : PersistentAmplifierBirth (Y.reference i) H i :=
  (Y.patch i).birth.choose

theorem birth_range (i : ℕ) : range (Y.birth i).cell = range (Y.patch i).embed :=
  (Y.patch i).birth.choose_spec.1

theorem actual_birth (i : ℕ) (t : simplicialTopCells
    (H.seed.geometry.completedMesh (H.creationTreeDepth i)).complex) :
    (Y.ledger.origin i ((Y.birth i).cell t)).val = i := by
  apply Y.ledger.origin_fresh
  apply Y.inserted
  rw [← Y.birth_range i]
  exact ⟨t, rfl⟩

def history : History Ω A.structural H W (Calibration.base H) where
  domain := Y.domain
  mesh := Y.mesh
  inner := Y.inner
  supportInside := Y.supportInside
  shape := Y.shape
  reaction := H.catalogue.reaction
  reaction_pos := H.catalogue.reaction_pos
  certificate j := ((Y.patch j).signed_certificate hd (Y.faces j) (Y.supportInside j)).choose
  positive j :=
    ((Y.patch j).signed_certificate hd (Y.faces j) (Y.supportInside j)).choose_spec.1
  energySquared j :=
    ((Y.patch j).signed_certificate hd (Y.faces j) (Y.supportInside j)).choose_spec.2.2
  reference := Y.reference
  referenceNested := Y.transitions.between
  referenceParentSelf := Y.transitions.self
  referenceParentComp := Y.transitions.comp
  physicalCell := Y.physicalCell
  physicalCellLower := Y.physicalCellLower
  boundaryWitness := Y.boundaryWitness
  actualBoundaryScale := Y.boundary
  actualMaximum := Y.maximum
  birth := Y.birth
  birthCellLower i := (Y.patch i).birth.choose_spec.2
  creationStage := Y.ledger.origin
  creationAncestor := Y.ledger.ancestor
  ancestorParent _ _ := rfl
  actualBirthStage := Y.actual_birth
  otherCreationLower j t h := by
    apply Y.wrapper _ _ (Y.ledger.spec j t).1
    rw [← Y.birth_range]
    exact h
  descendantFromCreation := Y.ledger.descendant

theorem signal (j : ℕ) :
    H01_dirichlet (Y.domain j) (H01_test _ ((Y.history hd).certificate j).input)
      ((Y.history hd).certificate j).dual.val =
        H.catalogue.signal * H.catalogue.growth^(j+1) :=
  ((Y.patch j).signed_certificate hd (Y.faces j) (Y.supportInside j)).choose_spec.2.1

end GeometricRun

/-- Uniform geometry and the physical comparison on those very runs
suffice for all clocks. No analytic amplifier or birth records are inputs. -/
def geometricSupply {R : FixedRealization Ω} {core seams : Set (E (n+1))}
    (hd : 2 ≤ n+1) (q : ℕ) (err : ℝ → ℝ) (A : Calibration H B)
    (G : PolynomialGeometryConstants) (hs : A.support ⊆ core) (first : ℕ)
    (build : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g →
      ∀ W : Levels q err s g, ∃ Y : GeometricRun Ω A W,
        Nonempty (Comparison (Y.history hd) R seams G)) :
    Supply R core seams B q k err where
  C := A.structural
  G := G
  H := H
  support := hs
  beta := Calibration.base H
  beta_nonneg := Calibration.base_nonneg H
  first := first
  produce := by
    intro s g hs hg W
    obtain ⟨Y, hY⟩ := build hs hg W
    exact ⟨Y.history hd, hY⟩

end RitzPk.Completion.Public.PolynomialHistory
