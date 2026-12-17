import RitzPk.Geometry.FullTreeSobolev

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

def minimizingGaugeTuple : (n : ℕ) → G.Trace g k →ₗ[ℝ] G.GaugeTuple g k n
  | 0 => G.ordinaryCapLift g k hk hconn
  | n+1 =>
    let F := G.meshResponseFrame g k hk
    let A := F.responseIter (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n
    let U := F.lift A.val A.property
    { toFun := fun x => (U x,fun i => minimizingGaugeTuple n (F.child i (U x)))
      map_add' := by
        intro x y
        apply Prod.ext
        · exact U.map_add x y
        · funext i
          exact ((minimizingGaugeTuple n).comp ((F.child i).comp U)).map_add x y
      map_smul' := by
        intro a x
        apply Prod.ext
        · exact U.map_smul a x
        · funext i
          exact ((minimizingGaugeTuple n).comp ((F.child i).comp U)).map_smul a x }

theorem minimizingGaugeTuple_tree (n : ℕ) (x : G.Trace g k) :
    G.gaugeTupleToTree g k n (G.minimizingGaugeTuple g k hk hconn n x) =
      G.ordinaryCapTree g k hk hconn n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change TreeField.frame _ (fun i => G.gaugeTupleToTree g k n
        (G.minimizingGaugeTuple g k hk hconn n _)) = TreeField.frame _ _
    congr 1
    funext i
    exact ih _

def minimizingLegalGaugeTuple (n : ℕ) :
    G.Trace g k →ₗ[ℝ] G.gaugedCoreTreeFields g k n :=
  (G.minimizingGaugeTuple g k hk hconn n).codRestrict _ (fun x => by
    apply (G.gaugeTupleToTree_legal_iff g k hk n _).mpr
    rw [G.minimizingGaugeTuple_tree]
    exact G.ordinaryCapTree_legal g k hk hconn n x)

def ordinaryLegalTree (n : ℕ) (x : G.Trace g k) : G.LegalPhysicalCapTree g k hk n :=
  ⟨G.ordinaryCapTree g k hk hconn n x,G.ordinaryCapTree_legal g k hk hconn n x⟩

@[simp] theorem ordinaryLegalTree_root (n : ℕ) (x : G.Trace g k) :
    G.fullCapRoot g k hk (G.ordinaryLegalTree g k hk hconn n x) = x :=
  G.ordinaryCapTree_root g k hk hconn n x

theorem minimizingLegalGaugeTuple_tree (n : ℕ) (x : G.Trace g k) :
    G.legalGaugeTupleTreeEquiv g k hk n (G.minimizingLegalGaugeTuple g k hk hconn n x) =
      G.ordinaryLegalTree g k hk hconn n x :=
  Subtype.ext (G.minimizingGaugeTuple_tree g k hk hconn n x)

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

def stationaryGaugeTuple : (n : ℕ) → G.Trace g k →ₗ[ℝ] G.GaugeTuple g k n
  | 0 => G.ordinaryCapLift g k hk hconn
  | n+1 =>
    let F := G.meshResponseFrame g k hk
    { toFun := fun x => (F.lift S.S S.psd x,
        fun i => stationaryGaugeTuple n (F.transfer S i x))
      map_add' := by
        intro x y
        apply Prod.ext
        · exact (F.lift S.S S.psd).map_add x y
        · funext i
          exact ((stationaryGaugeTuple n).comp (F.transfer S i)).map_add x y
      map_smul' := by
        intro a x
        apply Prod.ext
        · exact (F.lift S.S S.psd).map_smul a x
        · funext i
          exact ((stationaryGaugeTuple n).comp (F.transfer S i)).map_smul a x }

def stationaryCapTree (n : ℕ) (x : G.Trace g k) : G.PhysicalCapTree g k n :=
  ResponseFrame.fullTreeLift (G.ordinaryCapLift g k hk hconn)
    ((G.meshResponseFrame g k hk).stationaryTree S n x)

theorem stationaryGaugeTuple_tree (n : ℕ) (x : G.Trace g k) :
    G.gaugeTupleToTree g k n (G.stationaryGaugeTuple g k hk hconn S n x) =
      G.stationaryCapTree g k hk hconn S n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change TreeField.frame _ (fun i => G.gaugeTupleToTree g k n
        (G.stationaryGaugeTuple g k hk hconn S n _)) = TreeField.frame _ _
    congr 1
    funext i
    exact ih _

theorem stationaryCapTree_legal (n : ℕ) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk)
      (G.stationaryCapTree g k hk hconn S n x) :=
  (G.meshResponseFrame g k hk).fullTreeLegal_lift (G.capRoot g k hk)
    (G.ordinaryCapLift g k hk hconn) (G.ordinaryCapLift_trace g k hk hconn) _
    ((G.meshResponseFrame g k hk).stationaryTree_legal S n x)

theorem stationaryCapTree_root (n : ℕ) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
      (G.stationaryCapTree g k hk hconn S n x) = x := by
  rw [stationaryCapTree,(G.meshResponseFrame g k hk).fullTreeRoot_lift _ _
    (G.ordinaryCapLift_trace g k hk hconn),(G.meshResponseFrame g k hk).stationaryTree_root]

def stationaryLegalGaugeTuple (n : ℕ) :
    G.Trace g k →ₗ[ℝ] G.gaugedCoreTreeFields g k n :=
  (G.stationaryGaugeTuple g k hk hconn S n).codRestrict _ (fun x => by
    apply (G.gaugeTupleToTree_legal_iff g k hk n _).mpr
    rw [G.stationaryGaugeTuple_tree]
    exact G.stationaryCapTree_legal g k hk hconn S n x)

def stationaryLegalTree (n : ℕ) (x : G.Trace g k) : G.LegalPhysicalCapTree g k hk n :=
  ⟨G.stationaryCapTree g k hk hconn S n x,G.stationaryCapTree_legal g k hk hconn S n x⟩

@[simp] theorem stationaryLegalTree_root (n : ℕ) (x : G.Trace g k) :
    G.fullCapRoot g k hk (G.stationaryLegalTree g k hk hconn S n x) = x :=
  G.stationaryCapTree_root g k hk hconn S n x

theorem stationaryLegalGaugeTuple_tree (n : ℕ) (x : G.Trace g k) :
    G.legalGaugeTupleTreeEquiv g k hk n (G.stationaryLegalGaugeTuple g k hk hconn S n x) =
      G.stationaryLegalTree g k hk hconn S n x :=
  Subtype.ext (G.stationaryGaugeTuple_tree g k hk hconn S n x)

/-- Reuse the proved raw-constant/local-gauge linear equivalence. -/
def gaugeCoreLinear (n : ℕ)
    (L : G.Trace g k →ₗ[ℝ] G.gaugedCoreTreeFields g k n) :
    G.Trace g k →ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k :=
  (G.finiteCoreLocalGaugeEquiv g k n).symm.toLinearMap.comp
    ((0 : G.Trace g k →ₗ[ℝ] ℝ).prod L)

theorem gaugeCoreLinear_eq_assemble (n : ℕ)
    (L : G.Trace g k →ₗ[ℝ] G.gaugedCoreTreeFields g k n) (x : G.Trace g k) :
    G.gaugeCoreLinear g k n L x = G.assemblePhysicalCapTree g k hk n 0
      (G.legalGaugeTupleTreeEquiv g k hk n (L x)) := by
  change G.recursiveCoreFieldEquiv g k n (G.restoreCoreTree g k n (0,L x)) =
    G.recursiveCoreFieldEquiv g k n (G.restoreCoreTree g k n
      (0,(G.legalGaugeTupleTreeEquiv g k hk n).symm
        (G.legalGaugeTupleTreeEquiv g k hk n (L x))))
  rw [Equiv.symm_apply_apply]

/-- A complete root-correct core map is joined linearly to the actual
fixed collar. Root correctness is a trace identity, not an energy or
instability outcome; both uses below prove it from their tree lifts. -/
def rootCorrectCompletedLinear (n : ℕ)
    (L : G.Trace g k →ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k)
    (hroot : ∀ x y, G.coreRawTrace (G.finiteCore n) k (L x) y = x.val y) :
    G.Trace g k →ₗ[ℝ] G.completedOuterZero n k :=
  (G.completedOuterZeroEquiv n k).toLinearMap.comp
    ({toFun := fun x => ⟨⟨(L x,G.collarSection g k x),by
          change G.coreRawTrace (G.finiteCore n) k (L x) = G.collarInnerTrace k (G.collarSection g k x)
          rw [G.collarSection_innerTrace g k hk]
          exact funext (hroot x)⟩,by
        change G.collarOuterTrace k (G.collarSection g k x) = 0
        exact G.collarSection_outerTrace g k hk x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (L.map_add x y) ((G.collarSection g k).map_add x y)
      map_smul' := by
        intro a x
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (L.map_smul a x) ((G.collarSection g k).map_smul a x) } : G.Trace g k →ₗ[ℝ] G.coreCollarOuterZero n k)

def ordinaryCoreLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k :=
  G.gaugeCoreLinear g k n (G.minimizingLegalGaugeTuple g k hk hconn n)

theorem ordinaryCoreLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.ordinaryCoreLinear g k hk hconn n x = G.ordinaryCapCoreField g k hk hconn n x 0 := by
  rw [ordinaryCoreLinear,G.gaugeCoreLinear_eq_assemble,G.minimizingLegalGaugeTuple_tree]
  rfl

def stationaryCoreLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k :=
  G.gaugeCoreLinear g k n (G.stationaryLegalGaugeTuple g k hk hconn S n)

theorem stationaryCoreLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.stationaryCoreLinear g k hk hconn S n x =
      G.assemblePhysicalCapTree g k hk n 0 (G.stationaryLegalTree g k hk hconn S n x) := by
  rw [stationaryCoreLinear,G.gaugeCoreLinear_eq_assemble,G.stationaryLegalGaugeTuple_tree]

theorem stationaryCoreLinear_root (n : ℕ) (x : G.Trace g k) (y : G.Boundary) :
    G.coreRawTrace (G.finiteCore n) k (G.stationaryCoreLinear g k hk hconn S n x) y = x.val y := by
  rw [G.stationaryCoreLinear_apply,G.assemblePhysicalCapTree_root,add_zero]
  exact congrArg (fun z : G.Trace g k => z.val y) (G.stationaryLegalTree_root g k hk hconn S n x)

def ordinaryCompletedLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] G.completedOuterZero n k :=
  G.rootCorrectCompletedLinear g k hk n (G.ordinaryCoreLinear g k hk hconn n) (by
    intro x y
    rw [G.ordinaryCoreLinear_apply,G.ordinaryCapCoreField_root,add_zero])

def stationaryCompletedLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] G.completedOuterZero n k :=
  G.rootCorrectCompletedLinear g k hk n (G.stationaryCoreLinear g k hk hconn S n)
    (G.stationaryCoreLinear_root g k hk hconn S n)

/-- The zero raw constant is removed propositionally.  Function-valued
root data containing x(y)+0 is not definitionally the function x. -/
theorem collarSection_eq_rawZero (x : G.Trace g k) :
    G.collarSection g k x = G.collarRawSection g k (0,x) := by
  change G.collarInterpolation k x.val =
    G.collarInterpolation k (G.rootTraceWithConstant g k (0,x))
  apply congrArg (G.collarInterpolation k)
  funext y
  exact (add_zero _).symm

theorem ordinaryCompletedLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.ordinaryCompletedLinear g k hk hconn n x = G.canonicalDualOuterZero g k hk hconn n x 0 := by
  simp only [ordinaryCompletedLinear, rootCorrectCompletedLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, canonicalDualOuterZero]
  apply congrArg (G.completedOuterZeroEquiv n k)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact G.ordinaryCoreLinear_apply g k hk hconn n x
  · exact G.collarSection_eq_rawZero g k x

theorem ordinaryCompletedLinear_fullTree (n : ℕ) (x : G.Trace g k) :
    G.ordinaryCompletedLinear g k hk hconn n x =
      G.fullTreeDualOuterZero g k hk n 0 (G.ordinaryLegalTree g k hk hconn n x) := by
  simp only [ordinaryCompletedLinear, rootCorrectCompletedLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, fullTreeDualOuterZero]
  apply congrArg (G.completedOuterZeroEquiv n k)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact G.ordinaryCoreLinear_apply g k hk hconn n x
  · change G.collarSection g k x = G.collarRawSection g k (0,G.fullCapRoot g k hk (G.ordinaryLegalTree g k hk hconn n x))
    rw [G.collarSection_eq_rawZero g k x,G.ordinaryLegalTree_root]

theorem stationaryCompletedLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.stationaryCompletedLinear g k hk hconn S n x =
      G.fullTreeDualOuterZero g k hk n 0 (G.stationaryLegalTree g k hk hconn S n x) := by
  simp only [stationaryCompletedLinear, rootCorrectCompletedLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, fullTreeDualOuterZero]
  apply congrArg (G.completedOuterZeroEquiv n k)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact G.stationaryCoreLinear_apply g k hk hconn S n x
  · change G.collarSection g k x = G.collarRawSection g k (0,G.fullCapRoot g k hk (G.stationaryLegalTree g k hk hconn S n x))
    rw [G.collarSection_eq_rawZero g k x,G.stationaryLegalTree_root]

variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

def ordinaryDualLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] G.completedFullPk n k :=
  (G.completedSobolevEquiv hconv hactual n k).symm.toLinearMap.comp
    (G.ordinaryCompletedLinear g k hk hconn n)

def stationaryDualLinear (n : ℕ) : G.Trace g k →ₗ[ℝ] G.completedFullPk n k :=
  (G.completedSobolevEquiv hconv hactual n k).symm.toLinearMap.comp
    (G.stationaryCompletedLinear g k hk hconn S n)

theorem ordinaryDualLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.ordinaryDualLinear g k hk hconn hconv hactual n x =
      G.canonicalDualFull hconv hactual g k hk hconn n x 0 := by
  change (G.completedSobolevEquiv hconv hactual n k).symm _ =
    (G.completedSobolevEquiv hconv hactual n k).symm _
  rw [G.ordinaryCompletedLinear_apply]

theorem stationaryDualLinear_apply (n : ℕ) (x : G.Trace g k) :
    G.stationaryDualLinear g k hk hconn S hconv hactual n x =
      G.fullTreeDualFull g k hk hconv hactual n 0 (G.stationaryLegalTree g k hk hconn S n x) := by
  change (G.completedSobolevEquiv hconv hactual n k).symm _ =
    (G.completedSobolevEquiv hconv hactual n k).symm _
  rw [G.stationaryCompletedLinear_apply]

theorem ordinaryDualLinear_fullTree (n : ℕ) (x : G.Trace g k) :
    G.ordinaryDualLinear g k hk hconn hconv hactual n x =
      G.fullTreeDualFull g k hk hconv hactual n 0 (G.ordinaryLegalTree g k hk hconn n x) := by
  change (G.completedSobolevEquiv hconv hactual n k).symm _ =
    (G.completedSobolevEquiv hconv hactual n k).symm _
  rw [G.ordinaryCompletedLinear_fullTree]

end PhysicalFrameGeometry
end RitzPk
