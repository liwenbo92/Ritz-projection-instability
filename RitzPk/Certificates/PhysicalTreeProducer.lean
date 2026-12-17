import RitzPk.Geometry.StationaryPhysicalFields
import RitzPk.Certificates.PhysicalFreeReaction
import RitzPk.Certificates.FreeTreeReaction

/-! # Produced physical tree interfaces

This file fills the inherited PhysicalTreeDepth and FreeTreeReaction
records with the actual completed mesh, the full polynomial trial space,
the ordinary-cap minimizer, and the stationary comparison field. Every
record identity and estimate is proved from the physical constructions.
In particular, no split-pairing, difference-energy, root-bound, or
collar-bound hypothesis is accepted here.

The free-probe reader first reads the whole matched core, including all
terminal cap kernels. Only the subsequent response pairing condenses its
terminal traces. No inverse or injectivity of that condensation is claimed.
The H01 specialization retains convex closure and actual regular openness
of the enclosing domain. No assumptions on a later host domain are added.
All declarations are source candidates awaiting local compilation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)

def completedFreeRead (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k) :
    TreeField (G.Gauge g k) (G.Trace g k) (Fin G.count) n :=
  ResponseFrame.fullTreeRead (G.capRoot g k hk)
    (G.finiteCoreFullCapTreeEquiv g k hk n
      ((G.completedFieldAssembly n k).symm p).val.1).2.val

theorem completedFreeRead_legal (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k) :
    (G.meshResponseFrame g k hk).treeLegal (G.completedFreeRead g k hk n p) :=
  (G.finiteCoreFullCapTreeEquiv g k hk n
    ((G.completedFieldAssembly n k).symm p).val.1).2.property

theorem completedFreeRead_root (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k) :
    (G.meshResponseFrame g k hk).treeRoot (G.completedFreeRead g k hk n p) =
      G.coreReadRoot g k hk n ((G.completedFieldAssembly n k).symm p).val.1 := rfl

def completedFreeCollar (n : ℕ) (x : G.Trace g k)
    (p : meshMatchedPk (G.completedMesh n) k) : ℝ :=
  meshFieldEnergy G.collarMesh k (G.collarRawSection g k (0,x))
    ((G.completedFieldAssembly n k).symm p).val.2

theorem completedFreeCore_abs_le (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M)
    (s : simplicialTopCells (G.finiteCore n).val.complex) (y : E d)
    (hy : y ∈ simplicialTopCellHull (G.finiteCore n).val.complex s) :
    |(((G.completedFieldAssembly n k).symm p).val.1.val s).val y| ≤ M := by
  rw [G.completedFieldAssembly_restrict_core n k p s]
  apply hp
  unfold completedCells
  rw [← G.completedSumIndex_cell n (Sum.inl s)]
  exact hy

theorem completedFreeCollar_abs_le (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M)
    (s : simplicialTopCells G.collarMesh.complex) (y : E d)
    (hy : y ∈ simplicialTopCellHull G.collarMesh.complex s) :
    |(((G.completedFieldAssembly n k).symm p).val.2.val s).val y| ≤ M := by
  rw [G.completedFieldAssembly_restrict_collar n k p s]
  apply hp
  unfold completedCells
  rw [← G.completedSumIndex_cell n (Sum.inr s)]
  exact hy

theorem completedFreeRead_upper (n : ℕ) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    (G.meshResponseFrame g k hk).upper
      ((G.meshResponseFrame g k hk).treeRoot (G.completedFreeRead g k hk n p))
      ((G.meshResponseFrame g k hk).treeRoot (G.completedFreeRead g k hk n p)) ≤
        (G.rootEvaluationRadius g k hk*M)^2 := by
  rw [G.completedFreeRead_root]
  exact G.coreReadRoot_upper g k hk n _ M hM (G.completedFreeCore_abs_le k n p M hp)

theorem completedFreeCollar_bound (n : ℕ) (x : G.Trace g k)
    (p : meshMatchedPk (G.completedMesh n) k) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    |G.completedFreeCollar g k n x p| ≤
      G.collarUniformRadius g k hk*Real.sqrt ((G.meshResponseFrame g k hk).upper x x)*M :=
  G.collarPairing_uniform g k hk x _ M hM (G.completedFreeCollar_abs_le k n p M hp)

variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

theorem completedFree_splitPairing (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k)
    (p : meshMatchedPk (G.completedMesh n) k) :
    meshFieldEnergy (G.completedMesh n) k (G.canonicalDualField g k hk hconn n x 0) p =
      (G.meshResponseFrame g k hk).treePair (G.ordinaryCapResponse g k hk hconn)
        ((G.meshResponseFrame g k hk).treeMinimizer (G.ordinaryCapResponse g k hk hconn)
          (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n x)
        (G.completedFreeRead g k hk n p) + G.completedFreeCollar g k n x p := by
  rw [(G.meshResponseFrame g k hk).treeMinimizer_pairing
    (G.ordinaryCapResponse g k hk hconn)
    (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    (G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    x _ (G.completedFreeRead_legal g k hk n p)]
  exact G.canonicalDualField_allProbe_pairing g k hk hconn hd n x 0 p

/-- The complete free-field interface is now constructed from physical
data. It is available at depth zero too; its uniform response estimate
is used only at positive depth by the inherited consumer. -/
def physicalFreeTreeReaction (hd : 2 ≤ d) (n : ℕ) :
    FreeTreeReaction (G.meshResponseFrame g k hk) (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      n (fun _ : G.CompletedCell n => k) (G.completedCells n)
      (G.rootEvaluationRadius g k hk) (G.collarUniformRadius g k hk) where
  dual := (G.completedOuterZero n k).subtype.comp
    (G.ordinaryCompletedLinear g k hk hconn n)
  read := G.completedFreeRead g k hk n
  legal := G.completedFreeRead_legal g k hk n
  collar := G.completedFreeCollar g k n
  splitPairing := by
    intro x p
    change meshFieldEnergy (G.completedMesh n) k
      (G.ordinaryCompletedLinear g k hk hconn n x).val p = _
    rw [G.ordinaryCompletedLinear_apply,G.canonicalDualOuterZero_val]
    exact G.completedFree_splitPairing g k hk hconn hd n x p
  rootBound := G.completedFreeRead_upper g k hk n
  collarBound := G.completedFreeCollar_bound g k hk n

variable (S : (G.meshResponseFrame g k hk).FixedResponse)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- All physical bridge fields are discharged. The hypotheses describe
the fixed literal geometry, degree, cap connectivity and stationary
response; they do not assume any amplification, detector, or instability.
-/
def physicalTreeDepth (hd : 2 ≤ d) (n : ℕ) :
    PhysicalTreeDepth (G.meshResponseFrame g k hk) S (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      n (G.completedTrialStage k n)
      (G.rootEvaluationRadius g k hk) (G.collarUniformRadius g k hk) where
  actual := G.ordinaryDualLinear g k hk hconn hconv hactual n
  stationary := G.stationaryH01Linear g k hk hconn S hconv hactual n
  read := fun u => G.completedFreeRead g k hk n
    (G.completedSobolevEquiv hconv hactual n k u).val
  legal := fun u => G.completedFreeRead_legal g k hk n
    (G.completedSobolevEquiv hconv hactual n k u).val
  collarPair := fun x u => G.completedFreeCollar g k n x
    (G.completedSobolevEquiv hconv hactual n k u).val
  splitPairing := by
    intro x u
    change G.completedFullPk n k at u
    change H01_dirichlet G.outer
      (G.ordinaryDualLinear g k hk hconn hconv hactual n x : H01 G.outer) u = _
    rw [G.ordinaryDualLinear_apply,G.completedSobolevEquiv_energy hconv hactual n k]
    rw [show G.completedSobolevEquiv hconv hactual n k
        (G.canonicalDualFull hconv hactual g k hk hconn n x 0) =
        G.canonicalDualOuterZero g k hk hconn n x 0 from
      (G.completedSobolevEquiv hconv hactual n k).apply_symm_apply _]
    exact G.completedFree_splitPairing g k hk hconn hd n x _
  differenceEnergy := by
    intro x
    exact G.physical_stationary_difference_energy g k hk hconn S hconv hactual hd n x
  rootBound := by
    intro u
    change G.completedFullPk n k at u
    exact G.completedFreeRead_upper g k hk n _
      (physicalEssentialSup G.outer (u : H01 G.outer)).toReal ENNReal.toReal_nonneg
      (G.completedSobolevEquiv_abs_le_essentialSup k hconv hactual n u)
  collarBound := by
    intro x u
    change G.completedFullPk n k at u
    exact G.completedFreeCollar_bound g k hk n x _
      (physicalEssentialSup G.outer (u : H01 G.outer)).toReal ENNReal.toReal_nonneg
      (G.completedSobolevEquiv_abs_le_essentialSup k hconv hactual n u)

@[simp] theorem physicalTreeDepth_actual (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) :
    ((G.physicalTreeDepth g k hk hconn S hconv hactual hd n).actual x).val =
      G.canonicalDualH01 hconv hactual g k hk hconn n x 0 := by
  exact G.ordinaryH01Linear_apply g k hk hconn hconv hactual n x

end PhysicalFrameGeometry
end RitzPk
