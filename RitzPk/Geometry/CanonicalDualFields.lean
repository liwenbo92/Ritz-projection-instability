import RitzPk.Geometry.GaugedCoreTree
import RitzPk.Interface.PhysicalCollar

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- Both components contain all full polynomial modes. The interface
constraint is literal equality of their raw traces, including c. -/
def canonicalDualCoreCollarPair (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    G.coreCollarFieldPair (G.finiteCore n) k :=
  ⟨(G.ordinaryCapCoreField g k hk hconn n x c,G.collarRawSection g k (c,x)),by
    change G.coreRawTrace (G.finiteCore n) k (G.ordinaryCapCoreField g k hk hconn n x c) =
      G.collarInnerTrace k (G.collarRawSection g k (c,x))
    rw [G.collarRawSection_innerTrace g k hk c x]
    funext y
    exact G.ordinaryCapCoreField_root g k hk hconn n x c y⟩

def canonicalDualCoreCollarOuterZero (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    G.coreCollarOuterZero n k :=
  ⟨G.canonicalDualCoreCollarPair g k hk hconn n x c,by
    change G.collarOuterTrace k (G.collarRawSection g k (c,x)) = 0
    exact G.collarRawSection_outerTrace g k hk c x⟩

def canonicalDualField (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    meshMatchedPk (G.completedMesh n) k :=
  G.completedFieldAssembly n k (G.canonicalDualCoreCollarPair g k hk hconn n x c)

/-- The outer-zero element is produced by the actual full-field
equivalence; it does not impose a zero root or child quotient trace. -/
def canonicalDualOuterZero (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    G.completedOuterZero n k :=
  G.completedOuterZeroEquiv n k (G.canonicalDualCoreCollarOuterZero g k hk hconn n x c)

@[simp] theorem canonicalDualOuterZero_val (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    (G.canonicalDualOuterZero g k hk hconn n x c).val =
      G.canonicalDualField g k hk hconn n x c := rfl

theorem canonicalDualField_outerTrace (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    G.completedOuterTrace n k (G.canonicalDualField g k hk hconn n x c) = 0 :=
  (G.canonicalDualOuterZero g k hk hconn n x c).property

theorem canonicalDualField_core (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    (G.canonicalDualField g k hk hconn n x c).val (G.completedSumIndex n (Sum.inl s)) =
      (G.ordinaryCapCoreField g k hk hconn n x c).val s :=
  G.completedFieldAssembly_core n k (G.canonicalDualCoreCollarPair g k hk hconn n x c) s

theorem canonicalDualField_collar (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (s : simplicialTopCells G.collarMesh.complex) :
    (G.canonicalDualField g k hk hconn n x c).val (G.completedSumIndex n (Sum.inr s)) =
      (G.collarRawSection g k (c,x)).val s :=
  G.completedFieldAssembly_collar n k (G.canonicalDualCoreCollarPair g k hk hconn n x c) s

theorem canonicalDualField_energy (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    meshFieldEnergy (G.completedMesh n) k
      (G.canonicalDualField g k hk hconn n x c) (G.canonicalDualField g k hk hconn n x c) =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val x x +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) (G.collarRawSection g k (c,x)) := by
  unfold canonicalDualField
  rw [G.completedFieldAssembly_energy]
  change meshFieldEnergy (G.finiteCore n).val k
      (G.ordinaryCapCoreField g k hk hconn n x c) (G.ordinaryCapCoreField g k hk hconn n x c) +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) (G.collarRawSection g k (c,x)) = _
  rw [G.ordinaryCapCoreField_energy g k hk hconn hd]

/-- The full completed field pairs against every actual matched free
probe. Its core restriction is read by the true full-cap-tree inverse;
the arbitrary collar restriction remains in the physical collar term. -/
theorem canonicalDualField_allProbe_pairing (hd : 2 ≤ d) (n : ℕ)
    (x : G.Trace g k) (c : ℝ) (p : meshMatchedPk (G.completedMesh n) k) :
    let P := (G.completedFieldAssembly n k).symm p
    meshFieldEnergy (G.completedMesh n) k (G.canonicalDualField g k hk hconn n x c) p =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val
        x ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
          (G.finiteCoreFullCapTreeEquiv g k hk n P.val.1).2.val) +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2 := by
  let P := (G.completedFieldAssembly n k).symm p
  change meshFieldEnergy (G.completedMesh n) k (G.canonicalDualField g k hk hconn n x c) p =
    ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val
      x ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
        (G.finiteCoreFullCapTreeEquiv g k hk n P.val.1).2.val) +
    meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2
  have hp : G.completedFieldAssembly n k P = p := (G.completedFieldAssembly n k).apply_symm_apply p
  conv_lhs => rw [← hp]
  unfold canonicalDualField
  rw [G.completedFieldAssembly_energy]
  change meshFieldEnergy (G.finiteCore n).val k
      (G.ordinaryCapCoreField g k hk hconn n x c) P.val.1 +
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2 = _
  rw [G.ordinaryCapCoreField_pairing g k hk hconn hd]

end PhysicalFrameGeometry
end RitzPk
