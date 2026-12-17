import RitzPk.Geometry.RecursiveCoreFields
import RitzPk.Geometry.PhysicalCapTree
import RitzPk.Interface.RawTraceRestore

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped Classical BigOperators

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

/-- All local gauges, including the complete cap gauge at every leaf. -/
def GaugeTuple : ℕ → Type
  | 0 => G.CapGauge g k
  | n+1 => G.Gauge g k × (Fin G.count → GaugeTuple n)

instance gaugeTupleAddCommGroup (n : ℕ) : AddCommGroup (G.GaugeTuple g k n) := by
  induction n with
  | zero => exact inferInstanceAs (AddCommGroup (G.CapGauge g k))
  | succ n ih =>
    letI : AddCommGroup (G.GaugeTuple g k n) := ih
    exact inferInstanceAs (AddCommGroup (G.Gauge g k × (Fin G.count → G.GaugeTuple g k n)))

instance gaugeTupleModule (n : ℕ) : Module ℝ (G.GaugeTuple g k n) := by
  induction n with
  | zero => exact inferInstanceAs (Module ℝ (G.CapGauge g k))
  | succ n ih =>
    letI : Module ℝ (G.GaugeTuple g k n) := ih
    exact inferInstanceAs (Module ℝ (G.Gauge g k × (Fin G.count → G.GaugeTuple g k n)))

def gaugeTupleRoot : (n : ℕ) → G.GaugeTuple g k n →ₗ[ℝ] (G.Boundary → ℝ)
  | 0 => G.capRawRoot g k
  | _+1 => (G.rawRoot g k).comp (LinearMap.fst ℝ _ _)

@[simp] theorem gaugeTupleRoot_anchor (n : ℕ) (u : G.GaugeTuple g k n) :
    G.gaugeTupleRoot g k n u g.anchor = 0 := by
  cases n with
  | zero => exact u.property
  | succ n => exact u.1.property

def GaugeTupleLegal : (n : ℕ) → G.GaugeTuple g k n → Prop
  | 0, _ => True
  | n+1, u => (∀ i, GaugeTupleLegal n (u.2 i)) ∧
      ∀ i, G.gaugeTupleRoot g k n (u.2 i) = G.quotientChild g k i u.1

theorem gaugeTupleLegal_zero (n : ℕ) : G.GaugeTupleLegal g k n 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun _ => ih,?_⟩
    intro i
    change G.gaugeTupleRoot g k n 0 = G.quotientChild g k i 0
    rw [map_zero,map_zero]

theorem gaugeTupleLegal_add (n : ℕ) {u v : G.GaugeTuple g k n}
    (hu : G.GaugeTupleLegal g k n u) (hv : G.GaugeTupleLegal g k n v) :
    G.GaugeTupleLegal g k n (u+v) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (hu.1 i) (hv.1 i),?_⟩
    intro i
    change G.gaugeTupleRoot g k n (u.2 i+v.2 i) = G.quotientChild g k i (u.1+v.1)
    rw [map_add,map_add,hu.2 i,hv.2 i]

theorem gaugeTupleLegal_smul (n : ℕ) (r : ℝ) {u : G.GaugeTuple g k n}
    (hu : G.GaugeTupleLegal g k n u) : G.GaugeTupleLegal g k n (r • u) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (hu.1 i),?_⟩
    intro i
    change G.gaugeTupleRoot g k n (r • u.2 i) = G.quotientChild g k i (r • u.1)
    rw [map_smul,map_smul,hu.2 i]

def gaugedCoreTreeFields (n : ℕ) : Submodule ℝ (G.GaugeTuple g k n) where
  carrier := {u | G.GaugeTupleLegal g k n u}
  zero_mem' := G.gaugeTupleLegal_zero g k n
  add_mem' := G.gaugeTupleLegal_add g k n
  smul_mem' r u hu := G.gaugeTupleLegal_smul g k n r hu

def rawTupleAnchor (n : ℕ) : G.CoreTuple k n →ₗ[ℝ] ℝ where
  toFun p := G.coreTupleRoot g k n p g.anchor
  map_add' p q := by simp only [map_add,Pi.add_apply]
  map_smul' r p := by simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

/-- Normalize each complete local field. Independent local constants
are not forgotten: they are recovered from raw matching during inversion. -/
def normalizeCoreTuple : (n : ℕ) → G.CoreTuple k n →ₗ[ℝ] G.GaugeTuple g k n
  | 0 => G.capGaugeProjection g k
  | n+1 => {
      toFun := fun p =>
        (gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val p.1,
          fun i => normalizeCoreTuple n (p.2 i))
      map_add' := by
        intro p q
        apply Prod.ext
        · exact (gaugeSplit (fun _ : G.Cell => k) G.cells
            (g.rootCell g.anchor) g.anchor.val).map_add _ _
        · funext i
          exact (normalizeCoreTuple n).map_add _ _
      map_smul' := by
        intro r p
        apply Prod.ext
        · exact (gaugeSplit (fun _ : G.Cell => k) G.cells
            (g.rootCell g.anchor) g.anchor.val).map_smul _ _
        · funext i
          exact (normalizeCoreTuple n).map_smul _ _ }

theorem normalizeCoreTuple_root (n : ℕ) (p : G.CoreTuple k n) (x : G.Boundary) :
    G.gaugeTupleRoot g k n (G.normalizeCoreTuple g k n p) x =
      G.coreTupleRoot g k n p x-G.rawTupleAnchor g k n p := by
  cases n with
  | zero =>
    change G.capRawRoot g k (G.capGaugeProjection g k p) x =
      G.coreTupleRoot g k 0 p x-G.coreTupleRoot g k 0 p g.anchor
    rw [G.coreTupleRoot_zero_eq_capRawTrace] <;> rfl
  | succ n => rfl

/-- The input to one child restorer. The scalar is inherited from the
full parent trace, and every remaining child coordinate is retained. -/
def inheritedChildData (n : ℕ) (i : Fin G.count) :
    (ℝ × (G.Gauge g k × (Fin G.count → G.GaugeTuple g k n))) →ₗ[ℝ]
      ℝ × G.GaugeTuple g k n where
  toFun q := (G.inheritedChildConstant g k q.2.1 q.1 i,q.2.2 i)
  map_add' p q := by
    apply Prod.ext
    · change G.rawChild g k i (p.2.1+q.2.1) g.anchor+(p.1+q.1) =
        (G.rawChild g k i p.2.1 g.anchor+p.1)+(G.rawChild g k i q.2.1 g.anchor+q.1)
      rw [map_add]
      rw [Pi.add_apply]
      ring
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · change G.rawChild g k i (r • p.2.1) g.anchor+r*p.1 =
        r*(G.rawChild g k i p.2.1 g.anchor+p.1)
      rw [map_smul]
      change r*_+r*_ = r*(_+_)
      ring
    · rfl

/-- Restore all full polynomials using the common root constant and
the uniquely inherited child constants, recursively down to the caps. -/
def restoreGaugeTuple : (n : ℕ) → (ℝ × G.GaugeTuple g k n) →ₗ[ℝ] G.CoreTuple k n
  | 0 => (matchedGaugeEquiv (fun _ : G.CapCell => k) G.capCells
      (G.capCellAt g.anchor) g.anchor.val).symm.toLinearMap
  | n+1 => {
      toFun := fun q =>
        ((matchedGaugeEquiv (fun _ : G.Cell => k) G.cells
          (g.rootCell g.anchor) g.anchor.val).symm (q.1,q.2.1),
          fun i => restoreGaugeTuple n (G.inheritedChildData g k n i q))
      map_add' := by
        intro p q
        apply Prod.ext
        · exact (matchedGaugeEquiv (fun _ : G.Cell => k) G.cells
            (g.rootCell g.anchor) g.anchor.val).symm.map_add (p.1,p.2.1) (q.1,q.2.1)
        · funext i
          exact ((restoreGaugeTuple n).comp (G.inheritedChildData g k n i)).map_add p q
      map_smul' := by
        intro r p
        apply Prod.ext
        · exact (matchedGaugeEquiv (fun _ : G.Cell => k) G.cells
            (g.rootCell g.anchor) g.anchor.val).symm.map_smul r (p.1,p.2.1)
        · funext i
          exact ((restoreGaugeTuple n).comp (G.inheritedChildData g k n i)).map_smul r p }

theorem restoreGaugeTuple_root (n : ℕ) (c : ℝ) (u : G.GaugeTuple g k n) (x : G.Boundary) :
    G.coreTupleRoot g k n (G.restoreGaugeTuple g k n (c,u)) x =
      G.gaugeTupleRoot g k n u x+c := by
  cases n with
  | zero =>
    rw [G.coreTupleRoot_zero_eq_capRawTrace]
    exact G.capRawTrace_restoreGauge g k u c x
  | succ n => rfl

@[simp] theorem restoreGaugeTuple_anchor (n : ℕ) (c : ℝ) (u : G.GaugeTuple g k n) :
    G.rawTupleAnchor g k n (G.restoreGaugeTuple g k n (c,u)) = c := by
  change G.coreTupleRoot g k n (G.restoreGaugeTuple g k n (c,u)) g.anchor = c
  rw [G.restoreGaugeTuple_root,G.gaugeTupleRoot_anchor,zero_add]

@[simp] theorem normalize_restoreGaugeTuple (n : ℕ) (c : ℝ) (u : G.GaugeTuple g k n) :
    G.normalizeCoreTuple g k n (G.restoreGaugeTuple g k n (c,u)) = u := by
  induction n generalizing c with
  | zero =>
    exact gaugeSplit_restoreGauge (fun _ : G.CapCell => k) G.capCells
      (G.capCellAt g.anchor) g.anchor.val u c
  | succ n ih =>
    apply Prod.ext
    · exact gaugeSplit_restoreGauge (fun _ : G.Cell => k) G.cells
        (g.rootCell g.anchor) g.anchor.val u.1 c
    · funext i
      exact ih (G.inheritedChildConstant g k u.1 c i) (u.2 i)

theorem normalizeCoreTuple_legal (n : ℕ) (p : G.CoreTuple k n)
    (hp : G.CoreTupleLegal g k n p) :
    G.GaugeTupleLegal g k n (G.normalizeCoreTuple g k n p) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (p.2 i) (hp.1 i),?_⟩
    intro i
    funext x
    change G.gaugeTupleRoot g k n (G.normalizeCoreTuple g k n (p.2 i)) x = _
    rw [G.normalizeCoreTuple_root]
    change G.coreTupleRoot g k n (p.2 i) x-G.coreTupleRoot g k n (p.2 i) g.anchor = _
    rw [← congrFun (hp.2 i) x,← congrFun (hp.2 i) g.anchor]
    change (p.1.val (g.childCell i x)).val ((G.child i).apply x.val)-
        (p.1.val (g.childCell i g.anchor)).val ((G.child i).apply g.anchor.val) =
      ((p.1.val (g.childCell i x)).val ((G.child i).apply x.val)-
        (p.1.val (g.rootCell g.anchor)).val g.anchor.val)-
      ((p.1.val (g.childCell i g.anchor)).val ((G.child i).apply g.anchor.val)-
        (p.1.val (g.rootCell g.anchor)).val g.anchor.val)
    ring

theorem restoreGaugeTuple_legal (n : ℕ) (c : ℝ) (u : G.GaugeTuple g k n)
    (hu : G.GaugeTupleLegal g k n u) :
    G.CoreTupleLegal g k n (G.restoreGaugeTuple g k n (c,u)) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (G.inheritedChildConstant g k u.1 c i) (u.2 i) (hu.1 i),?_⟩
    intro i
    funext x
    change G.rawChild g k i u.1 x+c =
      G.coreTupleRoot g k n
        (G.restoreGaugeTuple g k n (G.inheritedChildConstant g k u.1 c i,u.2 i)) x
    rw [G.restoreGaugeTuple_root,hu.2 i]
    change G.rawChild g k i u.1 x+c =
      G.rawChild g k i u.1 x-G.rawChild g k i u.1 g.anchor+
        (G.rawChild g k i u.1 g.anchor+c)
    ring

/-- The inverse uses raw legality. It would be false for independently
chosen unmatching child constants. -/
theorem restore_normalizeCoreTuple (n : ℕ) (p : G.CoreTuple k n)
    (hp : G.CoreTupleLegal g k n p) :
    G.restoreGaugeTuple g k n (G.rawTupleAnchor g k n p,G.normalizeCoreTuple g k n p) = p := by
  induction n with
  | zero =>
    have ha : G.rawTupleAnchor g k 0 p = G.capAnchor g k p :=
      congrFun (G.coreTupleRoot_zero_eq_capRawTrace g k p) g.anchor
    change restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val
      (G.capGaugeProjection g k p) (G.rawTupleAnchor g k 0 p) = p
    rw [ha]
    exact gauge_reconstruct (fun _ : G.CapCell => k) G.capCells
      (G.capCellAt g.anchor) g.anchor.val p
  | succ n ih =>
    apply Prod.ext
    · exact gauge_reconstruct (fun _ : G.Cell => k) G.cells
        (g.rootCell g.anchor) g.anchor.val p.1
    · funext i
      have hc := (G.coreTree_child_constant g k n ⟨p,hp⟩ i).symm
      change G.inheritedChildConstant g k
          (gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val p.1)
          (G.rawTupleAnchor g k (n+1) p) i = G.rawTupleAnchor g k n (p.2 i) at hc
      change G.restoreGaugeTuple g k n
        (G.inheritedChildConstant g k
          (gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val p.1)
          (G.rawTupleAnchor g k (n+1) p) i,G.normalizeCoreTuple g k n (p.2 i)) = p.2 i
      rw [hc]
      exact ih (p.2 i) (hp.1 i)

def normalizeCoreTree (n : ℕ) :
    G.coreTreeFields g k n →ₗ[ℝ] G.gaugedCoreTreeFields g k n where
  toFun p := ⟨G.normalizeCoreTuple g k n p.val,G.normalizeCoreTuple_legal g k n p.val p.property⟩
  map_add' p q := Subtype.ext ((G.normalizeCoreTuple g k n).map_add p.val q.val)
  map_smul' r p := Subtype.ext ((G.normalizeCoreTuple g k n).map_smul r p.val)

def restoreCoreTree (n : ℕ) :
    (ℝ × G.gaugedCoreTreeFields g k n) →ₗ[ℝ] G.coreTreeFields g k n where
  toFun q := ⟨G.restoreGaugeTuple g k n (q.1,q.2.val),
    G.restoreGaugeTuple_legal g k n q.1 q.2.val q.2.property⟩
  map_add' p q := Subtype.ext ((G.restoreGaugeTuple g k n).map_add (p.1,p.2.val) (q.1,q.2.val))
  map_smul' r p := Subtype.ext ((G.restoreGaugeTuple g k n).map_smul r (p.1,p.2.val))

/-- The complete raw tree is precisely one raw root constant plus a
legal full locally gauged cap tree. The maps are explicit linear maps. -/
def coreTreeLocalGaugeEquiv (n : ℕ) :
    G.coreTreeFields g k n ≃ₗ[ℝ] ℝ × G.gaugedCoreTreeFields g k n where
  toFun p := (G.rawTupleAnchor g k n p.val,G.normalizeCoreTree g k n p)
  invFun := G.restoreCoreTree g k n
  left_inv p := Subtype.ext (G.restore_normalizeCoreTuple g k n p.val p.property)
  right_inv q := by
    apply Prod.ext
    · exact G.restoreGaugeTuple_anchor g k n q.1 q.2.val
    · exact Subtype.ext (G.normalize_restoreGaugeTuple g k n q.1 q.2.val)
  map_add' p q := by
    apply Prod.ext
    · exact (G.rawTupleAnchor g k n).map_add p.val q.val
    · exact (G.normalizeCoreTree g k n).map_add p q
  map_smul' r p := by
    apply Prod.ext
    · exact (G.rawTupleAnchor g k n).map_smul r p.val
    · exact (G.normalizeCoreTree g k n).map_smul r p

def finiteCoreLocalGaugeEquiv (n : ℕ) :
    meshMatchedPk (G.finiteCore n).val k ≃ₗ[ℝ] ℝ × G.gaugedCoreTreeFields g k n :=
  (G.recursiveCoreFieldEquiv g k n).symm.trans (G.coreTreeLocalGaugeEquiv g k n)

/-- Only the constructor packaging changes; complete terminal and frame
fields are copied literally. -/
def gaugeTupleToTree : (n : ℕ) → G.GaugeTuple g k n → G.PhysicalCapTree g k n
  | 0, u => .terminal u
  | n+1, u => .frame u.1 (fun i => gaugeTupleToTree n (u.2 i))

def gaugeTupleFromTree : {n : ℕ} → G.PhysicalCapTree g k n → G.GaugeTuple g k n
  | 0, .terminal u => u
  | n+1, .frame u children => (u,fun i => gaugeTupleFromTree (children i))

@[simp] theorem gaugeTupleFromTo (n : ℕ) (u : G.GaugeTuple g k n) :
    G.gaugeTupleFromTree g k (G.gaugeTupleToTree g k n u) = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · rfl
    · funext i
      exact ih (u.2 i)

@[simp] theorem gaugeTupleToFrom {n : ℕ} (u : G.PhysicalCapTree g k n) :
    G.gaugeTupleToTree g k n (G.gaugeTupleFromTree g k u) = u := by
  induction u with
  | terminal u => rfl
  | frame u children ih =>
    change TreeField.frame u (fun i => G.gaugeTupleToTree g k _
      (G.gaugeTupleFromTree g k (children i))) = TreeField.frame u children
    congr 1
    funext i
    exact ih i

def gaugeTupleTreeEquiv (n : ℕ) : G.GaugeTuple g k n ≃ G.PhysicalCapTree g k n where
  toFun := G.gaugeTupleToTree g k n
  invFun := G.gaugeTupleFromTree g k
  left_inv := G.gaugeTupleFromTo g k n
  right_inv := G.gaugeTupleToFrom g k

variable (hk : 0 < k)

theorem gaugeTupleToTree_root (n : ℕ) (u : G.GaugeTuple g k n) :
    ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
      (G.gaugeTupleToTree g k n u)).val = G.gaugeTupleRoot g k n u := by
  cases n <;> rfl

/-- Full quotient-trace legality is exactly the actual local-gauge
matching equation. Its proof uses the produced frame/cap trace ranges. -/
theorem gaugeTupleToTree_legal_iff (n : ℕ) (u : G.GaugeTuple g k n) :
    G.GaugeTupleLegal g k n u ↔
      (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk)
        (G.gaugeTupleToTree g k n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((∀ i, G.GaugeTupleLegal g k n (u.2 i)) ∧
        ∀ i, G.gaugeTupleRoot g k n (u.2 i) = G.quotientChild g k i u.1) ↔
      (∀ i,
        (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk)
          (G.gaugeTupleToTree g k n (u.2 i)) ∧
        (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
          (G.gaugeTupleToTree g k n (u.2 i)) = (G.meshResponseFrame g k hk).child i u.1)
    constructor
    · intro hu i
      refine ⟨(ih (u.2 i)).mp (hu.1 i),?_⟩
      apply Subtype.ext
      change ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
        (G.gaugeTupleToTree g k n (u.2 i))).val = G.quotientChild g k i u.1
      rw [G.gaugeTupleToTree_root]
      exact hu.2 i
    · intro hu
      refine ⟨fun i => (ih (u.2 i)).mpr (hu i).1,?_⟩
      intro i
      have h := congrArg Subtype.val (hu i).2
      change ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
        (G.gaugeTupleToTree g k n (u.2 i))).val = G.quotientChild g k i u.1 at h
      rw [G.gaugeTupleToTree_root] at h
      exact h

def LegalPhysicalCapTree (n : ℕ) :=
  {u : G.PhysicalCapTree g k n //
    (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk) u}

def legalGaugeTupleTreeEquiv (n : ℕ) :
    G.gaugedCoreTreeFields g k n ≃ G.LegalPhysicalCapTree g k hk n where
  toFun u := ⟨G.gaugeTupleToTree g k n u.val,
    (G.gaugeTupleToTree_legal_iff g k hk n u.val).mp u.property⟩
  invFun u := ⟨G.gaugeTupleFromTree g k u.val,by
    apply (G.gaugeTupleToTree_legal_iff g k hk n (G.gaugeTupleFromTree g k u.val)).mpr
    simpa only [G.gaugeTupleToFrom] using u.property⟩
  left_inv u := Subtype.ext (G.gaugeTupleFromTo g k n u.val)
  right_inv u := Subtype.ext (G.gaugeTupleToFrom g k u.val)

/-- The literal inductive full-cap-tree presentation of the proved
linear coordinates. The first factor is the one raw root constant. -/
def finiteCoreFullCapTreeEquiv (n : ℕ) :
    meshMatchedPk (G.finiteCore n).val k ≃ ℝ × G.LegalPhysicalCapTree g k hk n :=
  (G.finiteCoreLocalGaugeEquiv g k n).toEquiv.trans
    (Equiv.prodCongr (Equiv.refl ℝ) (G.legalGaugeTupleTreeEquiv g k hk n))

def assemblePhysicalCapTree (n : ℕ) (c : ℝ) (u : G.LegalPhysicalCapTree g k hk n) :
    meshMatchedPk (G.finiteCore n).val k :=
  G.recursiveCoreFieldEquiv g k n
    (G.restoreCoreTree g k n (c,(G.legalGaugeTupleTreeEquiv g k hk n).symm u))

@[simp] theorem assemblePhysicalCapTree_read (n : ℕ)
    (p : meshMatchedPk (G.finiteCore n).val k) :
    G.assemblePhysicalCapTree g k hk n
      (G.finiteCoreFullCapTreeEquiv g k hk n p).1
      (G.finiteCoreFullCapTreeEquiv g k hk n p).2 = p := by
  change (G.finiteCoreFullCapTreeEquiv g k hk n).symm
    (G.finiteCoreFullCapTreeEquiv g k hk n p) = p
  exact (G.finiteCoreFullCapTreeEquiv g k hk n).symm_apply_apply p

@[simp] theorem read_assemblePhysicalCapTree (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) :
    G.finiteCoreFullCapTreeEquiv g k hk n (G.assemblePhysicalCapTree g k hk n c u) = (c,u) := by
  change (G.finiteCoreFullCapTreeEquiv g k hk n)
    ((G.finiteCoreFullCapTreeEquiv g k hk n).symm (c,u)) = (c,u)
  exact (G.finiteCoreFullCapTreeEquiv g k hk n).apply_symm_apply (c,u)

theorem assemblePhysicalCapTree_root (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) (x : G.Boundary) :
    G.coreRawTrace (G.finiteCore n) k (G.assemblePhysicalCapTree g k hk n c u) x =
      ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk) u.val).val x+c := by
  let v := (G.legalGaugeTupleTreeEquiv g k hk n).symm u
  have hv : G.gaugeTupleToTree g k n v.val = u.val :=
    congrArg Subtype.val ((G.legalGaugeTupleTreeEquiv g k hk n).apply_symm_apply u)
  change G.coreRawTrace (G.finiteCore n) k
    (G.recursiveCoreFieldEquiv g k n (G.restoreCoreTree g k n (c,v))) x = _
  rw [G.recursiveCoreFieldEquiv_root]
  change G.coreTupleRoot g k n (G.restoreGaugeTuple g k n (c,v.val)) x = _
  rw [G.restoreGaugeTuple_root,← G.gaugeTupleToTree_root g k hk n v.val,hv]

/-- Mixed energy of every complete local gauge, including every cap
kernel. It is independent of the constants reconstructed at each node. -/
def gaugeTupleEnergy : (n : ℕ) → G.GaugeTuple g k n → G.GaugeTuple g k n → ℝ
  | 0, u, v => meshFieldEnergy G.capMesh k u.val v.val
  | n+1, u, v => meshFieldEnergy G.frameMesh k u.1.val v.1.val +
      ∑ i, (G.child i).ratio^(d-2) * gaugeTupleEnergy n (u.2 i) (v.2 i)

theorem restoreGaugeTuple_energy (n : ℕ) (c a : ℝ) (u v : G.GaugeTuple g k n) :
    G.coreTupleEnergy k n
      (G.restoreGaugeTuple g k n (c,u)) (G.restoreGaugeTuple g k n (a,v)) =
      G.gaugeTupleEnergy g k n u v := by
  induction n generalizing c a with
  | zero =>
    change matchedEnergy
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val u c)
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val v a) =
      matchedEnergy u.val v.val
    exact restoreGauge_energy (fun _ : G.CapCell => k) G.capCells
      (G.capCellAt g.anchor) g.anchor.val u v c a
  | succ n ih =>
    change matchedEnergy (G.restoreFrame g k u.1 c) (G.restoreFrame g k v.1 a) +
      (∑ i, (G.child i).ratio^(d-2) * G.coreTupleEnergy k n
        (G.restoreGaugeTuple g k n (G.inheritedChildConstant g k u.1 c i,u.2 i))
        (G.restoreGaugeTuple g k n (G.inheritedChildConstant g k v.1 a i,v.2 i))) =
      matchedEnergy u.1.val v.1.val +
        ∑ i, (G.child i).ratio^(d-2) * G.gaugeTupleEnergy g k n (u.2 i) (v.2 i)
    rw [G.restoreFrame_energy]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun t : ℝ => (G.child i).ratio^(d-2)*t)
      (ih (G.inheritedChildConstant g k u.1 c i)
        (G.inheritedChildConstant g k v.1 a i) (u.2 i) (v.2 i))

theorem gaugeTupleEnergy_treePair (n : ℕ) (u v : G.GaugeTuple g k n) :
    (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
      (G.gaugeTupleToTree g k n u) (G.gaugeTupleToTree g k n v) =
      G.gaugeTupleEnergy g k n u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change meshFieldEnergy G.frameMesh k u.1.val v.1.val +
      (∑ i, (G.child i).ratio^(d-2) *
        (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
          (G.gaugeTupleToTree g k n (u.2 i)) (G.gaugeTupleToTree g k n (v.2 i))) =
      meshFieldEnergy G.frameMesh k u.1.val v.1.val +
        ∑ i, (G.child i).ratio^(d-2)*G.gaugeTupleEnergy g k n (u.2 i) (v.2 i)
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun t : ℝ => (G.child i).ratio^(d-2)*t) (ih (u.2 i) (v.2 i))

/-- Exact physical integrated pairing of arbitrary legal full cap
trees. The second tree need not be cap minimizing and may contain every
trace-kernel mode; both root constants are arbitrary. -/
theorem assemblePhysicalCapTree_energy (hd : 2 ≤ d) (n : ℕ) (c a : ℝ)
    (u v : G.LegalPhysicalCapTree g k hk n) :
    meshFieldEnergy (G.finiteCore n).val k
      (G.assemblePhysicalCapTree g k hk n c u) (G.assemblePhysicalCapTree g k hk n a v) =
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) u.val v.val := by
  let U := (G.legalGaugeTupleTreeEquiv g k hk n).symm u
  let V := (G.legalGaugeTupleTreeEquiv g k hk n).symm v
  have hu : G.gaugeTupleToTree g k n U.val = u.val :=
    congrArg Subtype.val ((G.legalGaugeTupleTreeEquiv g k hk n).apply_symm_apply u)
  have hv : G.gaugeTupleToTree g k n V.val = v.val :=
    congrArg Subtype.val ((G.legalGaugeTupleTreeEquiv g k hk n).apply_symm_apply v)
  change meshFieldEnergy (G.finiteCore n).val k
    (G.recursiveCoreFieldEquiv g k n (G.restoreCoreTree g k n (c,U)))
    (G.recursiveCoreFieldEquiv g k n (G.restoreCoreTree g k n (a,V))) = _
  rw [G.recursiveCoreFieldEquiv_energy g hd]
  change G.coreTupleEnergy k n
    (G.restoreGaugeTuple g k n (c,U.val)) (G.restoreGaugeTuple g k n (a,V.val)) = _
  rw [G.restoreGaugeTuple_energy,← G.gaugeTupleEnergy_treePair g k hk n U.val V.val,hu,hv]

variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- The genuine ordinary-cap tree is now a complete actual mesh field,
with the prescribed common raw constant restored. -/
def ordinaryCapCoreField (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    meshMatchedPk (G.finiteCore n).val k :=
  G.assemblePhysicalCapTree g k hk n c
    ⟨G.ordinaryCapTree g k hk hconn n x,G.ordinaryCapTree_legal g k hk hconn n x⟩

theorem ordinaryCapCoreField_root (n : ℕ) (x : G.Trace g k) (c : ℝ) (y : G.Boundary) :
    G.coreRawTrace (G.finiteCore n) k (G.ordinaryCapCoreField g k hk hconn n x c) y =
      x.val y+c := by
  rw [ordinaryCapCoreField,G.assemblePhysicalCapTree_root,G.ordinaryCapTree_root]

theorem ordinaryCapCoreField_energy (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) (c : ℝ) :
    meshFieldEnergy (G.finiteCore n).val k
      (G.ordinaryCapCoreField g k hk hconn n x c) (G.ordinaryCapCoreField g k hk hconn n x c) =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val x x := by
  unfold ordinaryCapCoreField
  rw [G.assemblePhysicalCapTree_energy g k hk hd,G.ordinaryCapTree_energy]

/-- The ordinary-cap response pairs correctly against every actual
matched free field on the whole core, not only a selected trace lift. -/
theorem ordinaryCapCoreField_pairing (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (p : meshMatchedPk (G.finiteCore n).val k) :
    meshFieldEnergy (G.finiteCore n).val k (G.ordinaryCapCoreField g k hk hconn n x c) p =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val
        x ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
          (G.finiteCoreFullCapTreeEquiv g k hk n p).2.val) := by
  have hp := G.assemblePhysicalCapTree_read g k hk n p
  conv_lhs => rw [← hp]
  unfold ordinaryCapCoreField
  rw [G.assemblePhysicalCapTree_energy g k hk hd]
  exact G.ordinaryCapTree_pairing g k hk hconn n x
    (G.finiteCoreFullCapTreeEquiv g k hk n p).2.val
    (G.finiteCoreFullCapTreeEquiv g k hk n p).2.property

end PhysicalFrameGeometry
end RitzPk
