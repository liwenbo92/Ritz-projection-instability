import RitzPk.Geometry.PhysicalCoreFields
import RitzPk.Geometry.PhysicalSimilarity
import RitzPk.Interface.PhysicalCap

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set
open scoped Classical BigOperators

variable {d : ℕ}

local instance (priority := high) : DecidableEq (E d) := fun a b => Classical.propDecidable (a = b)

namespace ChildSimilarity
variable (F : ChildSimilarity d)
variable {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)

/-- Actual top-cell image, with its full-dimensional cardinality. -/
def meshImageTopIndex (s : simplicialTopCells M.complex) :
    simplicialTopCells (F.meshImage M).complex :=
  ⟨s.val.image F.affineMap,
    simplicialComplexAffineImage_image_face M.complex F.affineMap F.injective s.property.1,
    (Finset.card_image_of_injective _ (show Function.Injective F.affineMap from F.injective)).trans s.property.2⟩

theorem meshImageTopIndex_surjective : Function.Surjective (F.meshImageTopIndex M) := by
  intro t
  obtain ⟨s,hs,he⟩ :=
    (simplicialComplexAffineImage_mem_faces M.complex F.affineMap F.injective t.val).mp
      t.property.1
  have hc := t.property.2
  rw [he,Finset.card_image_of_injective _ (show Function.Injective F.affineMap from F.injective)] at hc
  refine ⟨⟨s,hs,hc⟩,?_⟩
  apply Subtype.ext
  exact he.symm

theorem meshImageTopIndex_injective : Function.Injective (F.meshImageTopIndex M) := by
  intro s t h
  have hv : s.val.image F.affineMap = t.val.image F.affineMap := congrArg Subtype.val h
  apply Subtype.ext
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hm : F.affineMap x ∈ s.val.image F.affineMap := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [hv] at hm
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
    exact F.injective he ▸ hy
  · intro hx
    have hm : F.affineMap x ∈ t.val.image F.affineMap := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [← hv] at hm
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
    exact F.injective he ▸ hy

theorem meshImageTopIndex_cell (s : simplicialTopCells M.complex) :
    F.apply '' simplicialTopCellHull M.complex s =
      simplicialTopCellHull (F.meshImage M).complex (F.meshImageTopIndex M s) := by
  change F.apply '' convexHull ℝ (s.val : Set (E d)) =
    convexHull ℝ ((s.val.image F.affineMap) : Set (E d))
  rw [convexHull_finset_affineImage] <;> rfl

/-- Transport on the literal image mesh, with every full polynomial
mode retained.  This includes the reindexing omitted by a transport
which still labels its image cells by the original mesh's indices. -/
def meshFieldsEquiv (k : ℕ) :
    meshMatchedPk M k ≃ₗ[ℝ] meshMatchedPk (F.meshImage M) k :=
  (F.matchedEquiv (fun _ : simplicialTopCells M.complex => k)
    (simplicialTopCellHull M.complex)).trans
      (cellCoverMatchedPkEquiv k
        (fun s => F.apply '' simplicialTopCellHull M.complex s)
        (simplicialTopCellHull (F.meshImage M).complex)
        (F.meshImageTopIndex M) (F.meshImageTopIndex_surjective M)
        (F.meshImageTopIndex_cell M)
        (topCellInterior_nonempty (F.meshImage M).complex)).symm

theorem meshFieldsEquiv_polynomial (k : ℕ) (p : meshMatchedPk M k)
    (s : simplicialTopCells M.complex) :
    (F.meshFieldsEquiv M k p).val (F.meshImageTopIndex M s) =
      (F.matchedEquiv (fun _ : simplicialTopCells M.complex => k)
        (simplicialTopCellHull M.complex) p).val s :=
  coverDescendMatchedPk_at_index k
    (fun s => F.apply '' simplicialTopCellHull M.complex s)
    (simplicialTopCellHull (F.meshImage M).complex)
    (F.meshImageTopIndex M) (F.meshImageTopIndex_surjective M)
    (F.meshImageTopIndex_cell M)
    (topCellInterior_nonempty (F.meshImage M).complex) _ s

@[simp] theorem meshFieldsEquiv_at_map (k : ℕ) (p : meshMatchedPk M k)
    (s : simplicialTopCells M.complex) (x : E d) :
    ((F.meshFieldsEquiv M k p).val (F.meshImageTopIndex M s)).val (F.apply x) =
      (p.val s).val x := by
  rw [F.meshFieldsEquiv_polynomial,ChildSimilarity.matchedEquiv_apply,F.inv_apply]

/-- At a boundary point, any actual incident image cell gives the raw
trace on the original boundary.  No trace degree of freedom is omitted. -/
theorem meshFieldsEquiv_boundaryValue (k : ℕ) (p : meshMatchedPk M k)
    (x : frontier (D : Set (E d)))
    (t : simplicialTopCells (F.meshImage M).complex)
    (ht : F.apply x.val ∈ simplicialTopCellHull (F.meshImage M).complex t) :
    ((F.meshFieldsEquiv M k p).val t).val (F.apply x.val) =
      (p.val (boundaryTopCell M x)).val x.val := by
  have hi : F.apply x.val ∈ simplicialTopCellHull (F.meshImage M).complex
      (F.meshImageTopIndex M (boundaryTopCell M x)) := by
    rw [← F.meshImageTopIndex_cell]
    exact mem_image_of_mem _ (boundaryTopCell_incident M x)
  exact ((F.meshFieldsEquiv M k p).property t
    (F.meshImageTopIndex M (boundaryTopCell M x)) (F.apply x.val) ht hi).trans
      (F.meshFieldsEquiv_at_map M k p (boundaryTopCell M x) x.val)

/-- Exact mixed cell energy on the literal target mesh.  Both the
polynomial similarity law and the no-duplicate cell reindexing are used. -/
theorem meshFieldsEquiv_energy (hd : 2 ≤ d) (k : ℕ) (p q : meshMatchedPk M k) :
    meshFieldEnergy (F.meshImage M) k (F.meshFieldsEquiv M k p) (F.meshFieldsEquiv M k q) =
      F.ratio^(d-2) * meshFieldEnergy M k p q := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  letI : Fintype (simplicialTopCells (F.meshImage M).complex) :=
    (simplicialTopCells_finite _ (F.meshImage M).finite_faces).fintype
  change matchedEnergy (F.meshFieldsEquiv M k p) (F.meshFieldsEquiv M k q) =
    F.ratio^(d-2) * matchedEnergy p q
  calc
    _ = matchedEnergy
      (F.matchedEquiv (fun _ : simplicialTopCells M.complex => k)
        (simplicialTopCellHull M.complex) p)
      (F.matchedEquiv (fun _ : simplicialTopCells M.complex => k)
        (simplicialTopCellHull M.complex) q) :=
      cellCoverMatchedPkEquiv_energy k
        (fun s => F.apply '' simplicialTopCellHull M.complex s)
        (simplicialTopCellHull (F.meshImage M).complex)
        (F.meshImageTopIndex M)
        ⟨F.meshImageTopIndex_injective M,F.meshImageTopIndex_surjective M⟩
        (F.meshImageTopIndex_cell M)
        (topCellInterior_nonempty (F.meshImage M).complex) _ _
    _ = _ := ChildSimilarity.matched_energy hd F _ _
      (fun s => simplicialTopCellHull_isCompact M.complex s) p q

end ChildSimilarity

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry)

def frameRawTrace (k : ℕ) : G.Fields k →ₗ[ℝ] (G.Boundary → ℝ) :=
  fullTrace (fun _ : G.Cell => k) G.cells G.Boundary g.rootCell

def frameRawChild (k : ℕ) (i : Fin G.count) :
    G.Fields k →ₗ[ℝ] (G.Boundary → ℝ) where
  toFun p x := (p.val (g.childCell i x)).val ((G.child i).apply x.val)
  map_add' p q := rfl
  map_smul' r p := rfl

def coreRawTrace (M : G.CoreMesh) (k : ℕ) :
    meshMatchedPk M.val k →ₗ[ℝ] (G.Boundary → ℝ) :=
  fullTrace (fun _ : simplicialTopCells M.val.complex => k)
    (simplicialTopCellHull M.val.complex) G.Boundary (boundaryTopCell M.val)

/-- The exact one-step fiber condition on complete, unanchored fields. -/
def coreStepTraceFields (M : G.CoreMesh) (k : ℕ) :
    Submodule ℝ (G.Fields k × (Fin G.count → meshMatchedPk M.val k)) where
  carrier := {p | ∀ i, G.frameRawChild g k i p.1 = G.coreRawTrace M k (p.2 i)}
  zero_mem' := by intro i; simp
  add_mem' hp hq := by
    intro i
    change G.frameRawChild g k i (_+_) = G.coreRawTrace M k (_+_)
    rw [map_add,map_add,hp i,hq i]
  smul_mem' r p hp := by
    intro i
    change G.frameRawChild g k i (r • _) = G.coreRawTrace M k (r • _)
    rw [map_smul,map_smul,hp i]

/-- Literal raw trace matching proves every frame/child cross match.
The shared point is on the actual child frontier by the already proved
domain geometry, not merely on the closure of a carrier. -/
theorem coreStepTraceFields_cross (M : G.CoreMesh) (k : ℕ)
    (p : G.coreStepTraceFields g M k) (i : Fin G.count)
    (s : G.Cell) (t : simplicialTopCells ((G.child i).meshImage M.val).complex)
    (x : E d) (hs : x ∈ G.cells s)
    (ht : x ∈ simplicialTopCellHull ((G.child i).meshImage M.val).complex t) :
    (p.val.1.val s).val x =
      (((G.child i).meshFieldsEquiv M.val k (p.val.2 i)).val t).val x := by
  have hf : x ∈ closure (G.frame : Set (E d)) := by
    rw [← G.frameMesh.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1 hs
  have hc : x ∈ closure (G.childDomain i : Set (E d)) := by
    unfold childDomain
    rw [← ((G.child i).meshImage M.val).carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space t.property.1 ht
  have hb := G.frame_closure_child_inter i ⟨hf,hc⟩
  rw [G.child_frontier] at hb
  obtain ⟨y,hy,rfl⟩ := hb
  let b : G.Boundary := ⟨y,hy⟩
  calc
    _ = (p.val.1.val (g.childCell i b)).val ((G.child i).apply b.val) :=
      p.val.1.property s (g.childCell i b) _ hs (g.childIncident i b)
    _ = ((p.val.2 i).val (boundaryTopCell M.val b)).val b.val := congrFun (p.property i) b
    _ = _ := ((G.child i).meshFieldsEquiv_boundaryValue M.val k (p.val.2 i) b t ht).symm

/-- Distinct child components do not share even boundary points. -/
theorem different_child_cells_disjoint (M : G.CoreMesh) {i j : Fin G.count} (hij : i ≠ j)
    (s : simplicialTopCells ((G.child i).meshImage M.val).complex)
    (t : simplicialTopCells ((G.child j).meshImage M.val).complex)
    (x : E d)
    (hs : x ∈ simplicialTopCellHull ((G.child i).meshImage M.val).complex s)
    (ht : x ∈ simplicialTopCellHull ((G.child j).meshImage M.val).complex t) : False := by
  have hi := _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1 hs
  have hj := _root_.Geometry.SimplicialComplex.convexHull_subset_space t.property.1 ht
  rw [((G.child i).meshImage M.val).carrier_eq] at hi
  rw [((G.child j).meshImage M.val).carrier_eq] at hj
  change x ∈ closure (G.childDomain i : Set (E d)) at hi
  change x ∈ closure (G.childDomain j : Set (E d)) at hj
  rw [G.child_closure i] at hi
  rw [G.child_closure j] at hj
  exact Set.disjoint_left.mp (G.childDisjoint hij) hi hj

def coreStepTraceToComponents (M : G.CoreMesh) (k : ℕ) :
    G.coreStepTraceFields g M k →ₗ[ℝ] G.coreStepFieldComponents M k where
  toFun p := ⟨(fun a => match a with
    | none => p.val.1
    | some i => (G.child i).meshFieldsEquiv M.val k (p.val.2 i)), by
    intro a b s t x hs ht
    cases a with
    | none =>
      cases b with
      | none => exact p.val.1.property s t x hs ht
      | some j => exact G.coreStepTraceFields_cross g M k p j s t x hs ht
    | some i =>
      cases b with
      | none => exact (G.coreStepTraceFields_cross g M k p i t s x ht hs).symm
      | some j =>
        by_cases hij : i = j
        · subst j
          exact ((G.child i).meshFieldsEquiv M.val k (p.val.2 i)).property s t x hs ht
        · exact (G.different_child_cells_disjoint M hij s t x hs ht).elim⟩
  map_add' p q := by
    apply Subtype.ext
    funext a
    cases a with
    | none => rfl
    | some i => exact ((G.child i).meshFieldsEquiv M.val k).map_add _ _
  map_smul' r p := by
    apply Subtype.ext
    funext a
    cases a with
    | none => rfl
    | some i => exact ((G.child i).meshFieldsEquiv M.val k).map_smul _ _

def coreComponentsToTraceFields (M : G.CoreMesh) (k : ℕ) :
    G.coreStepFieldComponents M k →ₗ[ℝ] G.coreStepTraceFields g M k where
  toFun p := ⟨(p.val none,fun i => ((G.child i).meshFieldsEquiv M.val k).symm (p.val (some i))), by
    intro i
    funext x
    let t := (G.child i).meshImageTopIndex M.val (boundaryTopCell M.val x)
    have ht : (G.child i).apply x.val ∈
        simplicialTopCellHull ((G.child i).meshImage M.val).complex t := by
      rw [← (G.child i).meshImageTopIndex_cell]
      exact mem_image_of_mem _ (boundaryTopCell_incident M.val x)
    have hm := p.property none (some i) (g.childCell i x) t
      ((G.child i).apply x.val) (g.childIncident i x) ht
    have hv := (G.child i).meshFieldsEquiv_boundaryValue M.val k
      (((G.child i).meshFieldsEquiv M.val k).symm (p.val (some i))) x t ht
    rw [LinearEquiv.apply_symm_apply] at hv
    exact hm.trans hv⟩
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact ((G.child i).meshFieldsEquiv M.val k).symm.map_add _ _
  map_smul' r p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact ((G.child i).meshFieldsEquiv M.val k).symm.map_smul _ _

def coreStepTraceComponentsEquiv (M : G.CoreMesh) (k : ℕ) :
    G.coreStepTraceFields g M k ≃ₗ[ℝ] G.coreStepFieldComponents M k where
  toFun := G.coreStepTraceToComponents g M k
  invFun := G.coreComponentsToTraceFields g M k
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact ((G.child i).meshFieldsEquiv M.val k).symm_apply_apply (p.val.2 i)
  right_inv p := by
    apply Subtype.ext
    funext a
    cases a with
    | none => rfl
    | some i => exact ((G.child i).meshFieldsEquiv M.val k).apply_symm_apply (p.val (some i))
  map_add' := (G.coreStepTraceToComponents g M k).map_add
  map_smul' := (G.coreStepTraceToComponents g M k).map_smul

/-- Complete one-step physical restriction/assembly, proved from raw
trace matching, true mesh images, and literal finite joins. -/
def coreStepTraceAssembly (M : G.CoreMesh) (k : ℕ) :
    G.coreStepTraceFields g M k ≃ₗ[ℝ] meshMatchedPk (G.coreStepMesh M) k :=
  (G.coreStepTraceComponentsEquiv g M k).trans (G.coreStepFieldAssembly M k)

def coreStepTopIndex (M : G.CoreMesh) :=
  joinTopIndex (fun i => (G.coreComponentMesh M i).complex) (G.coreComponent_cross M)

theorem coreComponentOpen_disjoint :
    Pairwise (fun i j => Disjoint (G.coreComponentOpen i : Set (E d))
      (G.coreComponentOpen j : Set (E d))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j =>
      have hf : x ∈ (G.parent : Set (E d)) \ ⋃ a,
          (G.child a).apply '' closure (G.parent : Set (E d)) := G.frameEq ▸ hi
      exact hf.2 (mem_iUnion.mpr ⟨j,G.child_closure j ▸ subset_closure hj⟩)
  | some i =>
    cases j with
    | none =>
      have hf : x ∈ (G.parent : Set (E d)) \ ⋃ a,
          (G.child a).apply '' closure (G.parent : Set (E d)) := G.frameEq ▸ hj
      exact hf.2 (mem_iUnion.mpr ⟨i,G.child_closure i ▸ subset_closure hi⟩)
    | some j =>
      exact Set.disjoint_left.mp (G.childDisjoint (fun h => hij (congrArg some h)))
        (G.child_closure i ▸ subset_closure hi) (G.child_closure j ▸ subset_closure hj)

/-- The actual core components cannot repeat a full cell: an interior
point of such a cell would belong to two disjoint component opens. This
extra argument is essential for the following energy sum identity. -/
theorem coreStepTopIndex_injective (M : G.CoreMesh) :
    Function.Injective (G.coreStepTopIndex M) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hv : s.val = t.val := congrArg Subtype.val h
  have hij : i = j := by
    by_contra hn
    obtain ⟨x,hx⟩ := topCellInterior_nonempty (G.coreComponentMesh M i).complex s
    have hy : x ∈ interior (simplicialTopCellHull (G.coreComponentMesh M j).complex t) := by
      change x ∈ interior (convexHull ℝ (t.val : Set (E d)))
      rw [← hv]
      exact hx
    exact Set.disjoint_left.mp (G.coreComponentOpen_disjoint hn)
      ((G.coreComponentMesh M i).interior_fit s hx)
      ((G.coreComponentMesh M j).interior_fit t hy)
  subst j
  have hst : s = t := Subtype.ext hv
  subst t
  rfl

theorem coreStepTopIndex_bijective (M : G.CoreMesh) :
    Function.Bijective (G.coreStepTopIndex M) :=
  ⟨G.coreStepTopIndex_injective M,joinTopIndex_surjective _ _⟩

theorem coreStepTraceAssembly_frame (M : G.CoreMesh) (k : ℕ)
    (p : G.coreStepTraceFields g M k) (s : G.Cell) :
    (G.coreStepTraceAssembly g M k p).val (G.coreStepTopIndex M ⟨none,s⟩) =
      p.val.1.val s :=
  joinMatchedPkEquiv_component _ _ k (G.coreStepTraceToComponents g M k p) none s

theorem coreStepTraceAssembly_child (M : G.CoreMesh) (k : ℕ)
    (p : G.coreStepTraceFields g M k) (i : Fin G.count)
    (s : simplicialTopCells ((G.child i).meshImage M.val).complex) :
    (G.coreStepTraceAssembly g M k p).val (G.coreStepTopIndex M ⟨some i,s⟩) =
      ((G.child i).meshFieldsEquiv M.val k (p.val.2 i)).val s :=
  joinMatchedPkEquiv_component _ _ k (G.coreStepTraceToComponents g M k p) (some i) s

theorem coreStepTraceAssembly_root (M : G.CoreMesh) (k : ℕ)
    (p : G.coreStepTraceFields g M k) :
    G.coreRawTrace (G.coreStep M) k (G.coreStepTraceAssembly g M k p) =
      G.frameRawTrace g k p.val.1 := by
  funext x
  let u := G.coreStepTraceAssembly g M k p
  have hi : x.val ∈ simplicialTopCellHull (G.coreStepMesh M).complex
      (G.coreStepTopIndex M ⟨none,g.rootCell x⟩) := g.rootIncident x
  calc
    _ = (u.val (G.coreStepTopIndex M ⟨none,g.rootCell x⟩)).val x.val :=
      u.property (boundaryTopCell (G.coreStepMesh M) x)
        (G.coreStepTopIndex M ⟨none,g.rootCell x⟩) x.val
        (boundaryTopCell_incident (G.coreStepMesh M) x) hi
    _ = _ := congrArg (fun q : totalDegreeSpace d k => q.val x.val)
      (G.coreStepTraceAssembly_frame g M k p (g.rootCell x))

/-- The physical mixed energy is the full frame energy plus each full
child energy with its actual similarity weight. No cap minimization or
restriction of the second argument is used. -/
theorem coreStepTraceAssembly_energy (hd : 2 ≤ d) (M : G.CoreMesh) (k : ℕ)
    (p q : G.coreStepTraceFields g M k) :
    meshFieldEnergy (G.coreStepMesh M) k
      (G.coreStepTraceAssembly g M k p) (G.coreStepTraceAssembly g M k q) =
      meshFieldEnergy G.frameMesh k p.val.1 q.val.1 +
        ∑ i, (G.child i).ratio^(d-2) * meshFieldEnergy M.val k (p.val.2 i) (q.val.2 i) := by
  letI (i : Option (Fin G.count)) : Fintype (simplicialTopCells (G.coreComponentMesh M i).complex) :=
    (simplicialTopCells_finite _ (G.coreComponentMesh M i).finite_faces).fintype
  letI : Fintype (simplicialTopCells (joinFiniteComplex (fun i => (G.coreComponentMesh M i).complex) (G.coreComponent_cross M))) :=
    (simplicialTopCells_finite _ (G.coreStepMesh M).finite_faces).fintype
  have hsum := joinMatchedPkEquiv_energy
    (fun i => (G.coreComponentMesh M i).complex) (G.coreComponent_cross M)
    (G.coreStepTopIndex_injective M) k
    (G.coreStepTraceToComponents g M k p) (G.coreStepTraceToComponents g M k q)
  change meshFieldEnergy (G.coreStepMesh M) k
      (G.coreStepTraceAssembly g M k p) (G.coreStepTraceAssembly g M k q) =
    ∑ i : Option (Fin G.count),
      meshFieldEnergy (G.coreComponentMesh M i) k
        ((G.coreStepTraceToComponents g M k p).val i)
        ((G.coreStepTraceToComponents g M k q).val i) at hsum
  rw [hsum,Fintype.sum_option]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (G.child i).meshFieldsEquiv_energy M.val hd k (p.val.2 i) (q.val.2 i)

/-- Complete raw frame/cap data.  A terminal is the entire ordinary cap
field, not its trace.  The legality subspace is imposed separately. -/
def CoreTuple (k : ℕ) : ℕ → Type
  | 0 => G.CapFields k
  | n+1 => G.Fields k × (Fin G.count → CoreTuple k n)

instance coreTupleAddCommGroup (k n : ℕ) : AddCommGroup (G.CoreTuple k n) := by
  induction n with
  | zero => exact inferInstanceAs (AddCommGroup (G.CapFields k))
  | succ n ih =>
    letI : AddCommGroup (G.CoreTuple k n) := ih
    exact inferInstanceAs (AddCommGroup (G.Fields k × (Fin G.count → G.CoreTuple k n)))

instance coreTupleModule (k n : ℕ) : Module ℝ (G.CoreTuple k n) := by
  induction n with
  | zero => exact inferInstanceAs (Module ℝ (G.CapFields k))
  | succ n ih =>
    letI : Module ℝ (G.CoreTuple k n) := ih
    exact inferInstanceAs (Module ℝ (G.Fields k × (Fin G.count → G.CoreTuple k n)))

/-- Mixed energy of the complete raw tree, including the actual cap
pairing at every terminal. Its physical interpretation is proved below. -/
def coreTupleEnergy (k : ℕ) : (n : ℕ) → G.CoreTuple k n → G.CoreTuple k n → ℝ
  | 0, p, q => meshFieldEnergy G.capMesh k p q
  | n+1, p, q => meshFieldEnergy G.frameMesh k p.1 q.1 +
      ∑ i, (G.child i).ratio^(d-2) * coreTupleEnergy k n (p.2 i) (q.2 i)

def coreTupleRoot (k : ℕ) : (n : ℕ) → G.CoreTuple k n →ₗ[ℝ] (G.Boundary → ℝ)
  | 0 => G.coreRawTrace (G.finiteCore 0) k
  | _+1 => (G.frameRawTrace g k).comp (LinearMap.fst ℝ _ _)

def CoreTupleLegal (k : ℕ) : (n : ℕ) → G.CoreTuple k n → Prop
  | 0, _ => True
  | n+1, p => (∀ i, CoreTupleLegal k n (p.2 i)) ∧
      ∀ i, G.frameRawChild g k i p.1 = G.coreTupleRoot g k n (p.2 i)

theorem coreTupleLegal_zero (k n : ℕ) : G.CoreTupleLegal g k n 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun _ => ih,?_⟩
    intro i
    change G.frameRawChild g k i 0 = G.coreTupleRoot g k n 0
    rw [map_zero,map_zero]

theorem coreTupleLegal_add (k n : ℕ) {p q : G.CoreTuple k n}
    (hp : G.CoreTupleLegal g k n p) (hq : G.CoreTupleLegal g k n q) :
    G.CoreTupleLegal g k n (p+q) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (hp.1 i) (hq.1 i),?_⟩
    intro i
    change G.frameRawChild g k i (p.1+q.1) = G.coreTupleRoot g k n (p.2 i+q.2 i)
    rw [map_add,map_add,hp.2 i,hq.2 i]

theorem coreTupleLegal_smul (k n : ℕ) (r : ℝ) {p : G.CoreTuple k n}
    (hp : G.CoreTupleLegal g k n p) : G.CoreTupleLegal g k n (r • p) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ih (hp.1 i),?_⟩
    intro i
    change G.frameRawChild g k i (r • p.1) = G.coreTupleRoot g k n (r • p.2 i)
    rw [map_smul,map_smul,hp.2 i]

/-- All full cap-tree fields with the exact raw matching equations. -/
def coreTreeFields (k n : ℕ) : Submodule ℝ (G.CoreTuple k n) where
  carrier := {p | G.CoreTupleLegal g k n p}
  zero_mem' := G.coreTupleLegal_zero g k n
  add_mem' := G.coreTupleLegal_add g k n
  smul_mem' r p hp := G.coreTupleLegal_smul g k n r hp

def coreTreeRoot (k n : ℕ) : G.coreTreeFields g k n →ₗ[ℝ] (G.Boundary → ℝ) :=
  (G.coreTupleRoot g k n).comp (G.coreTreeFields g k n).subtype

/-- One recursive layer using an already constructed child equivalence.
The root identity is an induction invariant proved by the constructor;
it is not a public assumption of physical full-field realization. -/
def coreTreeStepEquiv (k n : ℕ)
    (e : G.coreTreeFields g k n ≃ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k)
    (he : ∀ p, G.coreRawTrace (G.finiteCore n) k (e p) =
      G.coreTupleRoot g k n p.val) :
    G.coreTreeFields g k (n+1) ≃ₗ[ℝ] G.coreStepTraceFields g (G.finiteCore n) k where
  toFun p := ⟨(p.val.1,fun i => e ⟨p.val.2 i,p.property.1 i⟩),by
    intro i
    rw [he]
    exact p.property.2 i⟩
  invFun p := ⟨(p.val.1,fun i => (e.symm (p.val.2 i)).val),by
    refine ⟨fun i => (e.symm (p.val.2 i)).property,?_⟩
    intro i
    have h := he (e.symm (p.val.2 i))
    rw [LinearEquiv.apply_symm_apply] at h
    exact (p.property i).trans h⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg Subtype.val (e.symm_apply_apply ⟨p.val.2 i,p.property.1 i⟩)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact e.apply_symm_apply (p.val.2 i)
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact e.map_add ⟨p.val.2 i,p.property.1 i⟩ ⟨q.val.2 i,q.property.1 i⟩
  map_smul' r p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact e.map_smul r ⟨p.val.2 i,p.property.1 i⟩

/-- The equivalence and its complete raw-root identity are constructed
together by induction.  At zero the cap is unchanged; at successors all
children are physically transported and glued by the proved one-step
assembly. No inverse or boundary matching theorem is postulated. -/
def coreTreeAssemblyData (k : ℕ) : (n : ℕ) →
    {e : G.coreTreeFields g k n ≃ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k //
      ∀ p, G.coreRawTrace (G.finiteCore n) k (e p) = G.coreTupleRoot g k n p.val}
  | 0 => ⟨{
      toFun := fun p => p.val
      invFun := fun p => ⟨p,trivial⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  | n+1 =>
      let prev := coreTreeAssemblyData k n
      let step := G.coreTreeStepEquiv g k n prev.val prev.property
      ⟨step.trans (G.coreStepTraceAssembly g (G.finiteCore n) k),by
        intro p
        exact G.coreStepTraceAssembly_root g (G.finiteCore n) k (step p)⟩

/-- Full raw cap trees and all matched fields on the actual finite core
are linearly equivalent. The inverse reads all frame/cap polynomials. -/
def recursiveCoreFieldEquiv (k n : ℕ) :
    G.coreTreeFields g k n ≃ₗ[ℝ] meshMatchedPk (G.finiteCore n).val k :=
  (G.coreTreeAssemblyData g k n).val

theorem recursiveCoreFieldEquiv_root (k n : ℕ) (p : G.coreTreeFields g k n) :
    G.coreRawTrace (G.finiteCore n) k (G.recursiveCoreFieldEquiv g k n p) =
      G.coreTreeRoot g k n p := (G.coreTreeAssemblyData g k n).property p

/-- The complete recursive pairing is exactly the physical mixed cell
integral on the actual finite mesh. Both arguments range over all legal
full fields, including arbitrary genuine-cap kernels. -/
theorem recursiveCoreFieldEquiv_energy (hd : 2 ≤ d) (k n : ℕ)
    (p q : G.coreTreeFields g k n) :
    meshFieldEnergy (G.finiteCore n).val k
      (G.recursiveCoreFieldEquiv g k n p) (G.recursiveCoreFieldEquiv g k n q) =
      G.coreTupleEnergy k n p.val q.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let prev := G.coreTreeAssemblyData g k n
    let p' := G.coreTreeStepEquiv g k n prev.val prev.property p
    let q' := G.coreTreeStepEquiv g k n prev.val prev.property q
    change meshFieldEnergy (G.coreStepMesh (G.finiteCore n)) k
      (G.coreStepTraceAssembly g (G.finiteCore n) k p')
      (G.coreStepTraceAssembly g (G.finiteCore n) k q') =
      meshFieldEnergy G.frameMesh k p.val.1 q.val.1 +
        ∑ i, (G.child i).ratio^(d-2) * G.coreTupleEnergy k n (p.val.2 i) (q.val.2 i)
    rw [G.coreStepTraceAssembly_energy g hd]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun t : ℝ => (G.child i).ratio^(d-2) * t)
      (ih ⟨p.val.2 i,p.property.1 i⟩ ⟨q.val.2 i,q.property.1 i⟩)

@[simp] theorem recursiveCoreFieldEquiv_zero (k : ℕ) (p : G.coreTreeFields g k 0) :
    G.recursiveCoreFieldEquiv g k 0 p = p.val := rfl

theorem coreTupleRoot_zero_eq_capRawTrace (k : ℕ) (p : G.CapFields k) :
    G.coreTupleRoot g k 0 p = G.capRawTrace k p := by
  funext x
  exact p.property (boundaryTopCell G.capMesh x) (G.capCellAt x) x.val
    (boundaryTopCell_incident G.capMesh x) (G.capCellAt_incident x)

def coreTreeAnchor (k n : ℕ) : G.coreTreeFields g k n →ₗ[ℝ] ℝ where
  toFun p := G.coreTreeRoot g k n p g.anchor
  map_add' p q := by simp only [map_add,Pi.add_apply]
  map_smul' r p := by simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

/-- The exact remaining gauge condition on the complete raw tree.
This kernel has all independent frame and cap modes allowed by matching;
it is not a quotient-trace tree or a space of cap minimizers. -/
def coreTreeGauge (k n : ℕ) : Submodule ℝ (G.coreTreeFields g k n) :=
  LinearMap.ker (G.coreTreeAnchor g k n)

def coreTreeConstant (k n : ℕ) : ℝ →ₗ[ℝ] G.coreTreeFields g k n :=
  (G.recursiveCoreFieldEquiv g k n).symm.toLinearMap.comp
    (constantMatched (fun _ : simplicialTopCells (G.finiteCore n).val.complex => k)
      (simplicialTopCellHull (G.finiteCore n).val.complex))

@[simp] theorem coreTreeRoot_constant (k n : ℕ) (c : ℝ) :
    G.coreTreeRoot g k n (G.coreTreeConstant g k n c) = fun _ => c := by
  rw [← G.recursiveCoreFieldEquiv_root]
  change G.coreRawTrace (G.finiteCore n) k
    (G.recursiveCoreFieldEquiv g k n ((G.recursiveCoreFieldEquiv g k n).symm
      (constantMatched _ _ c))) = _
  rw [LinearEquiv.apply_symm_apply] <;> rfl

@[simp] theorem coreTreeAnchor_constant (k n : ℕ) (c : ℝ) :
    G.coreTreeAnchor g k n (G.coreTreeConstant g k n c) = c :=
  congrFun (G.coreTreeRoot_constant g k n c) g.anchor

def coreTreeGaugeSplit (k n : ℕ) :
    G.coreTreeFields g k n →ₗ[ℝ] G.coreTreeGauge g k n where
  toFun p := ⟨p-G.coreTreeConstant g k n (G.coreTreeAnchor g k n p),by
    change G.coreTreeAnchor g k n (p-G.coreTreeConstant g k n (G.coreTreeAnchor g k n p)) = 0
    rw [map_sub,G.coreTreeAnchor_constant,sub_self]⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Submodule.coe_add,map_add]
    abel
  map_smul' r p := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply,map_smul,smul_sub]

/-- A proved root-constant split of the full physical tree space.
The second factor is its explicit raw-root-anchor kernel. -/
def coreTreeConstantEquiv (k n : ℕ) :
    G.coreTreeFields g k n ≃ₗ[ℝ] ℝ × G.coreTreeGauge g k n where
  toFun p := (G.coreTreeAnchor g k n p,G.coreTreeGaugeSplit g k n p)
  invFun q := q.2.val+G.coreTreeConstant g k n q.1
  left_inv p := by
    change p-G.coreTreeConstant g k n (G.coreTreeAnchor g k n p)+
      G.coreTreeConstant g k n (G.coreTreeAnchor g k n p) = p
    abel
  right_inv q := by
    have h : G.coreTreeAnchor g k n (q.2.val+G.coreTreeConstant g k n q.1) = q.1 := by
      rw [map_add,q.2.property,G.coreTreeAnchor_constant,zero_add]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change q.2.val+G.coreTreeConstant g k n q.1-
        G.coreTreeConstant g k n (G.coreTreeAnchor g k n
          (q.2.val+G.coreTreeConstant g k n q.1)) = q.2.val
      rw [h]
      abel
  map_add' p q := by
    apply Prod.ext
    · exact (G.coreTreeAnchor g k n).map_add _ _
    · exact (G.coreTreeGaugeSplit g k n).map_add _ _
  map_smul' r p := by
    apply Prod.ext
    · exact (G.coreTreeAnchor g k n).map_smul _ _
    · exact (G.coreTreeGaugeSplit g k n).map_smul _ _

/-- Actual finite-core fields are a common root constant and the exact
full raw-tree gauge kernel. All cap modes survive this equivalence. -/
def finiteCoreRootConstantEquiv (k n : ℕ) :
    meshMatchedPk (G.finiteCore n).val k ≃ₗ[ℝ] ℝ × G.coreTreeGauge g k n :=
  (G.recursiveCoreFieldEquiv g k n).symm.trans (G.coreTreeConstantEquiv g k n)

/-- Every child's constant is forced by the parent's raw boundary
value.  In parent gauge coordinates it is the parent root constant plus
the parent's raw child value at the inherited anchor. -/
theorem coreTree_child_constant (k n : ℕ) (p : G.coreTreeFields g k (n+1))
    (i : Fin G.count) :
    G.coreTupleRoot g k n (p.val.2 i) g.anchor =
      G.rawChild g k i
        (gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val p.val.1)
        g.anchor + G.coreTreeAnchor g k (n+1) p := by
  rw [← congrFun (p.property.2 i) g.anchor]
  change (p.val.1.val (g.childCell i g.anchor)).val ((G.child i).apply g.anchor.val) =
    ((p.val.1.val (g.childCell i g.anchor)).val ((G.child i).apply g.anchor.val)-
      (p.val.1.val (g.rootCell g.anchor)).val g.anchor.val)+
      (p.val.1.val (g.rootCell g.anchor)).val g.anchor.val
  ring

end PhysicalFrameGeometry
end RitzPk
