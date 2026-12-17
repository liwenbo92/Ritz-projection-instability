import RitzPk.Geometry.StationaryPhysicalFields

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Classical

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

def coreFrameTopIndex (n : ℕ) (s : G.Cell) :
    simplicialTopCells (G.finiteCore (n+1)).val.complex :=
  G.coreStepTopIndex (G.finiteCore n) ⟨none,s⟩

def coreChildTopIndex (n : ℕ) (i : Fin G.count)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    simplicialTopCells (G.finiteCore (n+1)).val.complex :=
  G.coreStepTopIndex (G.finiteCore n)
    ⟨some i,(G.child i).meshImageTopIndex (G.finiteCore n).val s⟩

theorem coreFrameTopIndex_injective (n : ℕ) : Function.Injective (G.coreFrameTopIndex n) := by
  intro s t h
  apply Subtype.ext
  exact congrArg (fun t : simplicialTopCells (G.finiteCore (n+1)).val.complex => t.val) h

theorem coreChildTopIndex_injective (n : ℕ) (i : Fin G.count) :
    Function.Injective (G.coreChildTopIndex n i) := by
  intro s t h
  apply (G.child i).meshImageTopIndex_injective (G.finiteCore n).val
  apply Subtype.ext
  exact congrArg (fun t : simplicialTopCells (G.finiteCore (n+1)).val.complex => t.val) h

@[simp] theorem coreFrameTopIndex_cell (n : ℕ) (s : G.Cell) :
    simplicialTopCellHull (G.finiteCore (n+1)).val.complex (G.coreFrameTopIndex n s) =
      G.cells s := rfl

theorem coreChildTopIndex_cell (n : ℕ) (i : Fin G.count)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    simplicialTopCellHull (G.finiteCore (n+1)).val.complex (G.coreChildTopIndex n i s) =
      (G.child i).apply '' simplicialTopCellHull (G.finiteCore n).val.complex s :=
  ((G.child i).meshImageTopIndex_cell (G.finiteCore n).val s).symm

/-- Exact actual top-cell injection for a fixed ordered descendant.
The additive depth convention makes each successor a literal core step. -/
def descendantFrameTopIndex (n : ℕ) : (J : ℕ) → Word (Fin G.count) J → G.Cell →
    simplicialTopCells (G.finiteCore (n+J+1)).val.complex
  | 0, _, s => G.coreFrameTopIndex n s
  | J+1, w, s => G.coreChildTopIndex (n+J+1) (w 0)
      (descendantFrameTopIndex n J (fun j => w j.succ) s)

theorem descendantFrameTopIndex_injective (n J : ℕ) (w : Word (Fin G.count) J) :
    Function.Injective (G.descendantFrameTopIndex n J w) := by
  induction J with
  | zero => exact G.coreFrameTopIndex_injective n
  | succ J ih =>
    exact (G.coreChildTopIndex_injective (n+J+1) (w 0)).comp
      (ih (fun j => w j.succ))

theorem descendantFrameTopIndex_cell (n J : ℕ) (w : Word (Fin G.count) J) (s : G.Cell) :
    simplicialTopCellHull (G.finiteCore (n+J+1)).val.complex
      (G.descendantFrameTopIndex n J w s) = wordMap G.child J w '' G.cells s := by
  induction J with
  | zero => change G.cells s = id '' G.cells s; exact (Set.image_id _).symm
  | succ J ih =>
    refine (G.coreChildTopIndex_cell (n+J+1) (w 0) (G.descendantFrameTopIndex n J (fun j => w j.succ) s)).trans ?_
    rw [ih]
    rw [Set.image_image]
    rfl

def completedDescendantFrameTopIndex (n J : ℕ) (w : Word (Fin G.count) J) (s : G.Cell) :
    G.CompletedCell (n+J+1) :=
  G.completedSumIndex (n+J+1) (Sum.inl (G.descendantFrameTopIndex n J w s))

theorem completedDescendantFrameTopIndex_injective (n J : ℕ) (w : Word (Fin G.count) J) :
    Function.Injective (G.completedDescendantFrameTopIndex n J w) := by
  intro s t h
  apply G.descendantFrameTopIndex_injective n J w
  exact Sum.inl.inj (G.completedSumIndex_injective (n+J+1) h)

theorem completedDescendantFrameTopIndex_cell (n J : ℕ)
    (w : Word (Fin G.count) J) (s : G.Cell) :
    G.completedCells (n+J+1) (G.completedDescendantFrameTopIndex n J w s) =
      wordMap G.child J w '' G.cells s := by
  change G.completedCells (n+J+1)
    (G.completedSumIndex (n+J+1) (Sum.inl (G.descendantFrameTopIndex n J w s))) = _
  unfold completedCells
  rw [← G.completedSumIndex_cell]
  exact G.descendantFrameTopIndex_cell n J w s

variable (g : G.TraceGeometry) (k : ℕ)

/-- The root frame polynomial of any full raw legal tree is unchanged
by actual assembly. -/
theorem recursiveCoreFieldEquiv_frame_polynomial (n : ℕ)
    (p : G.coreTreeFields g k (n+1)) (s : G.Cell) :
    (G.recursiveCoreFieldEquiv g k (n+1) p).val (G.coreFrameTopIndex n s) = p.val.1.val s := by
  let prev := G.coreTreeAssemblyData g k n
  let q := G.coreTreeStepEquiv g k n prev.val prev.property p
  change (G.coreStepTraceAssembly g (G.finiteCore n) k q).val
    (G.coreStepTopIndex (G.finiteCore n) ⟨none,s⟩) = _
  exact G.coreStepTraceAssembly_frame g (G.finiteCore n) k q s

/-- The entire child polynomial is transported by the true inverse
similarity, with no constant-gradient or vertex-only substitute. -/
theorem recursiveCoreFieldEquiv_child_polynomial (n : ℕ)
    (p : G.coreTreeFields g k (n+1)) (i : Fin G.count)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    (G.recursiveCoreFieldEquiv g k (n+1) p).val (G.coreChildTopIndex n i s) =
      (G.child i).polynomialEquiv k
        ((G.recursiveCoreFieldEquiv g k n ⟨p.val.2 i,p.property.1 i⟩).val s) := by
  let prev := G.coreTreeAssemblyData g k n
  let q := G.coreTreeStepEquiv g k n prev.val prev.property p
  change (G.coreStepTraceAssembly g (G.finiteCore n) k q).val
    (G.coreStepTopIndex (G.finiteCore n)
      ⟨some i,(G.child i).meshImageTopIndex (G.finiteCore n).val s⟩) = _
  rw [G.coreStepTraceAssembly_child,(G.child i).meshFieldsEquiv_polynomial]
  rfl

variable (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)

/-- The stationary complete local gauges with their one raw root
constant restored through all actual child interfaces. -/
def stationaryRawCore (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    meshMatchedPk (G.finiteCore n).val k :=
  G.recursiveCoreFieldEquiv g k n
    (G.restoreCoreTree g k n (c,G.stationaryLegalGaugeTuple g k hk hconn S n x))

@[simp] theorem stationaryRawCore_zero (n : ℕ) (x : G.Trace g k) :
    G.stationaryRawCore g k hk hconn S n x 0 = G.stationaryCoreLinear g k hk hconn S n x := rfl

theorem stationaryRawCore_frame_polynomial (n : ℕ) (x : G.Trace g k) (c : ℝ) (s : G.Cell) :
    (G.stationaryRawCore g k hk hconn S (n+1) x c).val (G.coreFrameTopIndex n s) =
      (G.restoreFrame g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c).val s := by
  unfold stationaryRawCore
  rw [G.recursiveCoreFieldEquiv_frame_polynomial]
  rfl

theorem stationaryRawCore_child_polynomial (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (i : Fin G.count) (s : simplicialTopCells (G.finiteCore n).val.complex) :
    (G.stationaryRawCore g k hk hconn S (n+1) x c).val (G.coreChildTopIndex n i s) =
      (G.child i).polynomialEquiv k
        ((G.stationaryRawCore g k hk hconn S n ((G.meshResponseFrame g k hk).transfer S i x)
          (G.inheritedChildConstant g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c i)).val s) := by
  unfold stationaryRawCore
  rw [G.recursiveCoreFieldEquiv_child_polynomial]
  rfl

/-- Accumulated raw constant along the same ordered descent as the
physical word and state transfer. It is independent of terminal depth. -/
def stationaryDescendantConstant : (J : ℕ) → Word (Fin G.count) J → G.Trace g k → ℝ → ℝ
  | 0, _, _, c => c
  | J+1, w, x, c => stationaryDescendantConstant J (fun j => w j.succ)
      ((G.meshResponseFrame g k hk).transfer S (w 0) x)
      (G.inheritedChildConstant g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c (w 0))

/-- Exact all-space polynomial evaluation on every descendant frame.
The source frame state is ordered, and the restored constant is literal. -/
theorem stationaryRawCore_descendant_value (n J : ℕ) (w : Word (Fin G.count) J)
    (x : G.Trace g k) (c : ℝ) (s : G.Cell) (y : E d) :
    ((G.stationaryRawCore g k hk hconn S (n+J+1) x c).val
      (G.descendantFrameTopIndex n J w s)).val y =
      wordTransport G.child J w
        (((G.meshResponseFrame g k hk).lift S.S S.psd
          (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val.val s).val y +
        G.stationaryDescendantConstant g k hk S J w x c := by
  induction J generalizing x c y with
  | zero =>
    change ((G.stationaryRawCore g k hk hconn S (n+1) x c).val
      (G.coreFrameTopIndex n s)).val y = _
    rw [G.stationaryRawCore_frame_polynomial]
    rfl
  | succ J ih =>
    change ((G.stationaryRawCore g k hk hconn S ((n+J+1)+1) x c).val
      (G.coreChildTopIndex (n+J+1) (w 0)
        (G.descendantFrameTopIndex n J (fun j => w j.succ) s))).val y = _
    rw [G.stationaryRawCore_child_polynomial]
    change ((G.stationaryRawCore g k hk hconn S (n+J+1)
      ((G.meshResponseFrame g k hk).transfer S (w 0) x)
      (G.inheritedChildConstant g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c (w 0))).val
      (G.descendantFrameTopIndex n J (fun j => w j.succ) s)).val ((G.child (w 0)).inv y) = _
    exact ih (fun j => w j.succ)
      ((G.meshResponseFrame g k hk).transfer S (w 0) x)
      (G.inheritedChildConstant g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c (w 0))
      ((G.child (w 0)).inv y)

theorem stationaryCoreLinear_descendant_polynomial (n J : ℕ) (w : Word (Fin G.count) J)
    (x : G.Trace g k) (s : G.Cell) :
    ((G.stationaryCoreLinear g k hk hconn S (n+J+1) x).val
      (G.descendantFrameTopIndex n J w s)).val =
      fun y => wordTransport G.child J w
        (((G.meshResponseFrame g k hk).lift S.S S.psd
          (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val.val s).val y +
        G.stationaryDescendantConstant g k hk S J w x 0 := by
  rw [← G.stationaryRawCore_zero]
  funext y
  exact G.stationaryRawCore_descendant_value g k hk hconn S n J w x 0 s y

theorem stationaryCompletedLinear_core_polynomial (D : ℕ) (x : G.Trace g k)
    (s : simplicialTopCells (G.finiteCore D).val.complex) :
    ((G.stationaryCompletedLinear g k hk hconn S D x).val).val
      (G.completedSumIndex D (Sum.inl s)) =
      (G.stationaryCoreLinear g k hk hconn S D x).val s := by
  change (G.completedFieldAssembly D k _).val (G.completedSumIndex D (Sum.inl s)) = _
  exact G.completedFieldAssembly_core D k _ s

theorem stationaryCompletedLinear_descendant_polynomial (n J : ℕ)
    (w : Word (Fin G.count) J) (x : G.Trace g k) (s : G.Cell) :
    (((G.stationaryCompletedLinear g k hk hconn S (n+J+1) x).val).val
      (G.completedDescendantFrameTopIndex n J w s)).val =
      fun y => wordTransport G.child J w
        (((G.meshResponseFrame g k hk).lift S.S S.psd
          (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val.val s).val y +
        G.stationaryDescendantConstant g k hk S J w x 0 := by
  unfold completedDescendantFrameTopIndex
  rw [G.stationaryCompletedLinear_core_polynomial]
  exact G.stationaryCoreLinear_descendant_polynomial g k hk hconn S n J w x s

variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

@[simp] theorem completedSobolevEquiv_stationaryDualLinear (D : ℕ) (x : G.Trace g k) :
    G.completedSobolevEquiv hconv hactual D k
      (G.stationaryDualLinear g k hk hconn S hconv hactual D x) =
      G.stationaryCompletedLinear g k hk hconn S D x :=
  (G.completedSobolevEquiv hconv hactual D k).apply_symm_apply _

/-- Literal polynomial restriction in precisely the forward-read form
used by the physical word-pairing consumer. -/
theorem stationaryDualLinear_descendant_polynomial (n J : ℕ)
    (w : Word (Fin G.count) J) (x : G.Trace g k) (s : G.Cell) :
    (((G.completedSobolevEquiv hconv hactual (n+J+1) k
      (G.stationaryDualLinear g k hk hconn S hconv hactual (n+J+1) x)).val).val
      (G.completedDescendantFrameTopIndex n J w s)).val =
      fun y => wordTransport G.child J w
        (((G.meshResponseFrame g k hk).lift S.S S.psd
          (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val.val s).val y +
        G.stationaryDescendantConstant g k hk S J w x 0 := by
  rw [G.completedSobolevEquiv_stationaryDualLinear]
  exact G.stationaryCompletedLinear_descendant_polynomial g k hk hconn S n J w x s

/-- Actual stationary H01 cell values, obtained through the constructed
same-domain equivalence. -/
theorem stationaryH01Linear_cellRep (D : ℕ) (x : G.Trace g k) (s : G.CompletedCell D) :
    H01_value G.outer (G.stationaryH01Linear g k hk hconn S hconv hactual D x)
      =ᵐ[volume.restrict (G.completedCells D s)]
        (((G.stationaryCompletedLinear g k hk hconn S D x).val).val s).val := by
  have he := G.completedSobolevEquiv_symm_value hconv hactual D k
    (G.stationaryCompletedLinear g k hk hconn S D x)
  filter_upwards [ae_restrict_of_ae he,
    ae_restrict_mem (simplicialTopCellHull_measurableSet (G.completedMesh D).complex s)] with y hy hys
  exact hy.trans (gluedPk_on_cell (G.stationaryCompletedLinear g k hk hconn S D x).val s hys)

/-- The exact descendant polynomial plus inherited constant represents
the actual stationary H01 field on the actual transported closed cell. -/
theorem stationaryH01Linear_descendant_cellRep (n J : ℕ)
    (w : Word (Fin G.count) J) (x : G.Trace g k) (s : G.Cell) :
    H01_value G.outer (G.stationaryH01Linear g k hk hconn S hconv hactual (n+J+1) x)
      =ᵐ[volume.restrict (wordMap G.child J w '' G.cells s)]
        (fun y => wordTransport G.child J w
          (((G.meshResponseFrame g k hk).lift S.S S.psd
            (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val.val s).val y +
          G.stationaryDescendantConstant g k hk S J w x 0) := by
  have h := G.stationaryH01Linear_cellRep g k hk hconn S hconv hactual (n+J+1) x
    (G.completedDescendantFrameTopIndex n J w s)
  rw [G.completedDescendantFrameTopIndex_cell,
    G.stationaryCompletedLinear_descendant_polynomial] at h
  exact h

end PhysicalFrameGeometry
end RitzPk
