import RitzPk.Geometry.PhysicalCoreFields
import RitzPk.Seeds.PhysicalTraceSection
import RitzPk.Interface.PatchEnergyAction

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical
variable {d : ℕ}

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

/-- The actual fixed collar has finitely many full cells.  Nodal
interpolation below uses this instance before the energy action is built. -/
noncomputable instance collarCellFintype :
    Fintype (simplicialTopCells G.collarMesh.complex) :=
  (simplicialTopCells_finite _ G.collarMesh.finite_faces).fintype

/-- The selected inner collar trace uses exactly the incident cells in
the actual core/collar raw trace fiber. -/
def collarInnerTrace (k : ℕ) :
    meshMatchedPk G.collarMesh k →ₗ[ℝ] (G.Boundary → ℝ) :=
  fullTrace (fun _ : simplicialTopCells G.collarMesh.complex => k)
    (simplicialTopCellHull G.collarMesh.complex) G.Boundary G.innerCollarTopCell

def collarInterpolant (k : ℕ) (f : G.Boundary → ℝ) : meshMatchedPk G.collarMesh k :=
  globalPkInterpolant (k := k) G.collarMesh.complex
    (topVertexFinset G.collarMesh.complex) (G.rootData f)

theorem collarInterpolant_add (k : ℕ) (f h : G.Boundary → ℝ) :
    G.collarInterpolant k (f+h) = G.collarInterpolant k f+G.collarInterpolant k h := by
  ext s x
  change (∑ a, G.rootData (f+h) (globalLatticeNode _ a) * _) = _
  have he (y : E d) : G.rootData (f+h) y = G.rootData f y+G.rootData h y := by
    unfold rootData
    split_ifs <;> simp [Pi.add_apply]
  simp_rw [he,add_mul,Finset.sum_add_distrib] <;> rfl

theorem collarInterpolant_smul (k : ℕ) (r : ℝ) (f : G.Boundary → ℝ) :
    G.collarInterpolant k (r • f) = r • G.collarInterpolant k f := by
  have he (y : E d) : G.rootData (r • f) y = r*G.rootData f y := by
    unfold rootData
    split_ifs <;> simp
  ext s x
  simp [collarInterpolant,globalPkInterpolant,globalCellInterpolant,he,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def collarInterpolation (k : ℕ) :
    (G.Boundary → ℝ) →ₗ[ℝ] meshMatchedPk G.collarMesh k where
  toFun := G.collarInterpolant k
  map_add' := G.collarInterpolant_add k
  map_smul' := G.collarInterpolant_smul k

def CollarFacePolynomial (k : ℕ) (f : G.Boundary → ℝ) : Prop :=
  ∀ s ∈ G.collarMesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ G.Boundary →
    ∃ p : totalDegreeSpace d k,
      EqOn (G.rootData f) p.val (convexHull ℝ (s : Set (E d)))

/-- Entire matching faces, including all high-order face modes, transfer
the polynomial trace property from the frame to the actual collar. -/
theorem rootFacePolynomial_collar (k : ℕ) (f : G.Boundary → ℝ)
    (hf : G.RootFacePolynomial k f) : G.CollarFacePolynomial k f := by
  intro s hs hB
  have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets G.frameMesh G.Boundary := by
    rw [G.rootMatch,← G.collarMatch]
    exact ⟨s,hs,rfl,hB⟩
  obtain ⟨t,ht,he,htB⟩ := hm
  have htB' : convexHull ℝ (t : Set (E d)) ⊆ G.Boundary := by
    simpa only [he] using htB
  obtain ⟨p,hp⟩ := hf t ht htB'
  refine ⟨p,?_⟩
  intro y hy
  exact hp (he ▸ hy)

theorem collarInnerFaceCover (x : G.Boundary) :
    ∃ s ∈ G.collarMesh.complex.faces, x.val ∈ convexHull ℝ (s : Set (E d)) ∧
      convexHull ℝ (s : Set (E d)) ⊆ G.Boundary := by
  obtain ⟨s,hs,hx,hB⟩ := G.capMesh.boundary_fit x.val x.property
  have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets G.collarMesh G.Boundary := by
    rw [G.collarMatch]
    exact ⟨s,hs,rfl,hB⟩
  obtain ⟨t,ht,he,htB⟩ := hm
  exact ⟨t,ht,he ▸ hx,(by simpa only [he] using htB)⟩

theorem collarInterpolant_at_inner (k : ℕ) (hk : 0 < k)
    (f : G.Boundary → ℝ) (hf : G.CollarFacePolynomial k f) (x : G.Boundary) :
    ((G.collarInterpolant k f).val (G.innerCollarTopCell x)).val x.val = f x := by
  obtain ⟨s,hs,hx,hB⟩ := G.collarInnerFaceCover x
  obtain ⟨p,hp⟩ := hf s hs hB
  obtain ⟨t,hst⟩ := face_in_topCell G.collarMesh hs
  have hsub : (s : Set (E d)) ⊆ t.val := by exact_mod_cast hst
  have he := globalCellInterpolant_face (k := k) G.collarMesh.complex
    (topVertexFinset G.collarMesh.complex) (subset_topVertexFinset _) hk t
    (s : Set (E d)) hsub (G.rootData f) p hp hx
  calc
    _ = ((G.collarInterpolant k f).val t).val x.val :=
      (G.collarInterpolant k f).property _ _ _ (G.innerCollarTopCell_incident x)
        (convexHull_mono hsub hx)
    _ = p.val x.val := he
    _ = f x := by rw [← hp hx,rootData,dif_pos x.property]

/-- Parent compact containment separates its full frontier from the
whole outer frontier.  No vertex-only outer condition is used. -/
theorem rootData_zero_outer (f : G.Boundary → ℝ) {y : E d}
    (hy : y ∈ frontier (G.outer : Set (E d))) : G.rootData f y = 0 := by
  have hyB : y ∉ G.Boundary := by
    intro hB
    have hi : y ∈ (G.outer : Set (E d)) :=
      G.parentCompactInOuter (frontier_subset_closure hB)
    change y ∈ closure (G.outer : Set (E d)) \ interior (G.outer : Set (E d)) at hy
    exact hy.2 (by simpa only [G.outer.isOpen.interior_eq] using hi)
  simp [rootData,hyB]

theorem collarInterpolant_at_outer (k : ℕ) (hk : 0 < k)
    (f : G.Boundary → ℝ) (x : frontier (G.outer : Set (E d))) :
    ((G.collarInterpolant k f).val (G.outerCollarTopCell x)).val x.val = 0 := by
  obtain ⟨s,hs,hx,hB⟩ := G.outerBoundaryCover_proved x.val x.property
  have hzero : EqOn (G.rootData f) 0 (convexHull ℝ (s : Set (E d))) := by
    intro y hy
    exact G.rootData_zero_outer f (hB hy)
  obtain ⟨t,hst⟩ := face_in_topCell G.collarMesh hs
  have hsub : (s : Set (E d)) ⊆ t.val := by exact_mod_cast hst
  have he := globalCellInterpolant_face (k := k) G.collarMesh.complex
    (topVertexFinset G.collarMesh.complex) (subset_topVertexFinset _) hk t
    (s : Set (E d)) hsub (G.rootData f) 0 hzero hx
  exact ((G.collarInterpolant k f).property _ _ _ (G.outerCollarTopCell_incident x)
    (convexHull_mono hsub hx)).trans he

theorem collarInterpolant_outerTrace (k : ℕ) (hk : 0 < k) (f : G.Boundary → ℝ) :
    G.collarOuterTrace k (G.collarInterpolant k f) = 0 := by
  funext x
  exact G.collarInterpolant_at_outer k hk f x

variable (g : G.TraceGeometry) (k : ℕ)

/-- Restore the raw common constant before extending through the collar.
This map does not quotient a nonzero constant away. -/
def rootTraceWithConstant : (ℝ × G.Trace g k) →ₗ[ℝ] (G.Boundary → ℝ) where
  toFun z y := z.2.val y+z.1
  map_add' p q := by
    ext y
    change (p.2.val y+q.2.val y)+(p.1+q.1) =
      (p.2.val y+p.1)+(q.2.val y+q.1)
    ring
  map_smul' r p := by
    ext y
    change r*p.2.val y+r*p.1 = r*(p.2.val y+p.1)
    ring

theorem rootTraceWithConstant_facePolynomial (z : ℝ × G.Trace g k) :
    G.RootFacePolynomial k (G.rootTraceWithConstant g k z) := by
  obtain ⟨u,hu⟩ := z.2.property
  have hf : G.RootFacePolynomial k z.2.val := hu ▸ G.rawRoot_facePolynomial g k u
  intro s hs hB
  obtain ⟨p,hp⟩ := hf s hs hB
  refine ⟨p+⟨fun _ => z.1,const_mem d k z.1⟩,?_⟩
  intro y hy
  have hyB := hB hy
  change G.rootData (G.rootTraceWithConstant g k z) y = p.val y+z.1
  rw [rootData,dif_pos hyB]
  change z.2.val ⟨y,hyB⟩+z.1 = p.val y+z.1
  apply congrArg (fun r : ℝ => r+z.1)
  simpa only [rootData,dif_pos hyB] using hp hy

/-- A produced fixed collar extension for the full raw root trace. -/
def collarRawSection : (ℝ × G.Trace g k) →ₗ[ℝ] meshMatchedPk G.collarMesh k :=
  (G.collarInterpolation k).comp (G.rootTraceWithConstant g k)

theorem collarRawSection_innerTrace (hk : 0 < k) (c : ℝ) (x : G.Trace g k) :
    G.collarInnerTrace k (G.collarRawSection g k (c,x)) = fun y => x.val y+c := by
  funext y
  exact G.collarInterpolant_at_inner k hk _
    (G.rootFacePolynomial_collar k _ (G.rootTraceWithConstant_facePolynomial g k (c,x))) y

theorem collarRawSection_outerTrace (hk : 0 < k) (c : ℝ) (x : G.Trace g k) :
    G.collarOuterTrace k (G.collarRawSection g k (c,x)) = 0 :=
  G.collarInterpolant_outerTrace k hk _

/-- The anchored extension is the same actual interpolation with zero
raw common constant.  Its inner trace is literally the supplied x. -/
def collarSection : G.Trace g k →ₗ[ℝ] meshMatchedPk G.collarMesh k :=
  (G.collarInterpolation k).comp (G.Trace g k).subtype

theorem collarSection_innerTrace (hk : 0 < k) (x : G.Trace g k) :
    G.collarInnerTrace k (G.collarSection g k x) = x.val := by
  obtain ⟨u,hu⟩ := x.property
  have hf : G.RootFacePolynomial k x.val := hu ▸ G.rawRoot_facePolynomial g k u
  funext y
  exact G.collarInterpolant_at_inner k hk _ (G.rootFacePolynomial_collar k _ hf) y

theorem collarSection_outerTrace (hk : 0 < k) (x : G.Trace g k) :
    G.collarOuterTrace k (G.collarSection g k x) = 0 :=
  G.collarInterpolant_outerTrace k hk _

/-- The fixed collar action is its actual full cell-integrated energy. -/
def collarEnergyAction : RealAction (meshMatchedPk G.collarMesh k) :=
  letI : Fintype (simplicialTopCells G.collarMesh.complex) :=
    (simplicialTopCells_finite _ G.collarMesh.finite_faces).fintype
  matchedEnergyAction (fun i => simplicialTopCellHull_isCompact G.collarMesh.complex i)

@[simp] theorem collarEnergyAction_apply (p q : meshMatchedPk G.collarMesh k) :
    G.collarEnergyAction k p q = meshFieldEnergy G.collarMesh k p q := rfl

theorem collarEnergyAction_symm : actionSymmetric (G.collarEnergyAction k) := by
  unfold collarEnergyAction
  exact matchedEnergyAction_symm _

theorem collarEnergyAction_psd : actionPSD (G.collarEnergyAction k) := by
  unfold collarEnergyAction
  exact matchedEnergyAction_psd _

def collarRawExtensionAction : RealAction (ℝ × G.Trace g k) :=
  pullAction (G.collarEnergyAction k) (G.collarRawSection g k)

@[simp] theorem collarRawExtensionAction_apply (z w : ℝ × G.Trace g k) :
    G.collarRawExtensionAction g k z w =
      meshFieldEnergy G.collarMesh k (G.collarRawSection g k z) (G.collarRawSection g k w) := rfl

theorem collarRawExtensionAction_symm : actionSymmetric (G.collarRawExtensionAction g k) :=
  pullAction_symm _ (G.collarEnergyAction_symm k) _

theorem collarRawExtensionAction_psd : actionPSD (G.collarRawExtensionAction g k) :=
  pullAction_psd _ (G.collarEnergyAction_psd k) _

def collarExtensionAction : RealAction (G.Trace g k) :=
  pullAction (G.collarEnergyAction k) (G.collarSection g k)

@[simp] theorem collarExtensionAction_apply (x y : G.Trace g k) :
    G.collarExtensionAction g k x y =
      meshFieldEnergy G.collarMesh k (G.collarSection g k x) (G.collarSection g k y) := rfl

theorem collarExtensionAction_symm : actionSymmetric (G.collarExtensionAction g k) :=
  pullAction_symm _ (G.collarEnergyAction_symm k) _

theorem collarExtensionAction_psd : actionPSD (G.collarExtensionAction g k) :=
  pullAction_psd _ (G.collarEnergyAction_psd k) _

end PhysicalFrameGeometry
end RitzPk
