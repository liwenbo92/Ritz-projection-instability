import RitzPk.Interface.PhysicalCapCells
import RitzPk.Response.CapDecomposition
import RitzPk.Interface.GaugeCoordinates
import RitzPk.Seeds.PhysicalTraceSection
import RitzMain.Analysis.BarycentricStiffness

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical
variable {d : ℕ}

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

abbrev CapFields (k : ℕ) := matchedLocalPk (fun _ : G.CapCell => k) G.capCells

instance capFieldsFiniteDimensional (k : ℕ) : FiniteDimensional ℝ (G.CapFields k) :=
  matchedLocalPk_finiteDimensional (fun _ : G.CapCell => k) G.capCells

theorem capCells_compact (i : G.CapCell) : IsCompact (G.capCells i) :=
  simplicialTopCellHull_isCompact G.capMesh.complex i

theorem capCells_interior_nonempty (i : G.CapCell) : (interior (G.capCells i)).Nonempty := by
  change (interior (convexHull ℝ (i.val : Set (E d)))).Nonempty
  rw [← range_physicalTopCellBasis G.capMesh.complex i]
  exact affineBasisHull_interior_nonempty (physicalTopCellBasis G.capMesh.complex i)

/-- Incident cap cells are selected from actual boundary coverage and
full-dimensional purity, not supplied as a new trace-realization oracle. -/
theorem exists_capCellAt (x : G.Boundary) : ∃ t : G.CapCell, x.val ∈ G.capCells t := by
  obtain ⟨s,hs,hx,hB⟩ := G.capMesh.boundary_fit x.val x.property
  obtain ⟨t,hst⟩ := face_in_topCell G.capMesh hs
  exact ⟨t,convexHull_mono (by exact_mod_cast hst) hx⟩

def capCellAt (x : G.Boundary) : G.CapCell := (G.exists_capCellAt x).choose

theorem capCellAt_incident (x : G.Boundary) : x.val ∈ G.capCells (G.capCellAt x) :=
  (G.exists_capCellAt x).choose_spec

def capRawTrace (k : ℕ) : G.CapFields k →ₗ[ℝ] (G.Boundary → ℝ) :=
  fullTrace (fun _ : G.CapCell => k) G.capCells G.Boundary G.capCellAt

variable (g : G.TraceGeometry) (k : ℕ)

abbrev CapGauge := fieldGauge (fun _ : G.CapCell => k) G.capCells
  (G.capCellAt g.anchor) g.anchor.val

private theorem finiteCapSubmodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U : Submodule ℝ V) : FiniteDimensional ℝ U := by infer_instance

instance capGaugeFiniteDimensional : FiniteDimensional ℝ (G.CapGauge g k) := by
  letI : FiniteDimensional ℝ (G.CapFields k) := G.capFieldsFiniteDimensional k
  exact finiteCapSubmodule (V := G.CapFields k) (G.CapGauge g k)

def capRawRoot : G.CapGauge g k →ₗ[ℝ] (G.Boundary → ℝ) :=
  (G.capRawTrace k).comp (G.CapGauge g k).subtype

@[simp] theorem capRawRoot_anchor (u : G.CapGauge g k) :
    G.capRawRoot g k u g.anchor = 0 := u.property

def capGaugeProjection : G.CapFields k →ₗ[ℝ] G.CapGauge g k :=
  gaugeSplit (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val

def capAnchor : G.CapFields k →ₗ[ℝ] ℝ :=
  matchedEvaluation (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val

@[simp] theorem capRawRoot_gaugeProjection (p : G.CapFields k) (x : G.Boundary) :
    G.capRawRoot g k (G.capGaugeProjection g k p) x =
      G.capRawTrace k p x-G.capAnchor g k p := rfl

theorem capRawTrace_restoreGauge (u : G.CapGauge g k) (c : ℝ) (x : G.Boundary) :
    G.capRawTrace k
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val u c) x =
      G.capRawRoot g k u x+c := rfl

def capInterpolant (f : G.Boundary → ℝ) : G.CapFields k :=
  globalPkInterpolant (k := k) G.capMesh.complex (topVertexFinset G.capMesh.complex)
    (G.rootData f)

theorem capInterpolant_add (f h : G.Boundary → ℝ) :
    G.capInterpolant k (f+h) = G.capInterpolant k f+G.capInterpolant k h := by
  classical
  ext s x
  change (∑ a, G.rootData (f+h) (globalLatticeNode _ a) * _) = _
  have he (y : E d) : G.rootData (f+h) y = G.rootData f y+G.rootData h y := by
    unfold rootData
    split_ifs <;> simp [Pi.add_apply]
  simp_rw [he,add_mul,Finset.sum_add_distrib] <;> rfl

theorem capInterpolant_smul (r : ℝ) (f : G.Boundary → ℝ) :
    G.capInterpolant k (r • f) = r • G.capInterpolant k f := by
  classical
  have he (y : E d) : G.rootData (r • f) y = r*G.rootData f y := by
    unfold rootData
    split_ifs <;> simp
  ext s x
  simp [capInterpolant,globalPkInterpolant,globalCellInterpolant,he,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def CapFacePolynomial (f : G.Boundary → ℝ) : Prop :=
  ∀ s ∈ G.capMesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ G.Boundary →
    ∃ p : totalDegreeSpace d k,
      EqOn (G.rootData f) p.val (convexHull ℝ (s : Set (E d)))

/-- Equality of the entire root boundary subcomplex transports all face
polynomial traces.  Vertex-only matching would not justify this step. -/
theorem rootFacePolynomial_cap (f : G.Boundary → ℝ)
    (hf : G.RootFacePolynomial k f) : G.CapFacePolynomial k f := by
  intro s hs hB
  have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets G.frameMesh G.Boundary := by
    rw [G.rootMatch]
    exact ⟨s,hs,rfl,hB⟩
  obtain ⟨t,ht,he,htB⟩ := hm
  have htB' : convexHull ℝ (t : Set (E d)) ⊆ G.Boundary := by
    simpa only [he] using htB
  obtain ⟨p,hp⟩ := hf t ht htB'
  refine ⟨p,?_⟩
  intro y hy
  exact hp (he ▸ hy)

theorem capInterpolant_at_root (hk : 0 < k) (f : G.Boundary → ℝ)
    (hf : G.CapFacePolynomial k f) (x : G.Boundary) :
    ((G.capInterpolant k f).val (G.capCellAt x)).val x.val = f x := by
  obtain ⟨s,hs,hx,hB⟩ := G.capMesh.boundary_fit x.val x.property
  obtain ⟨p,hp⟩ := hf s hs hB
  obtain ⟨t,hst⟩ := face_in_topCell G.capMesh hs
  have hsub : (s : Set (E d)) ⊆ t.val := by exact_mod_cast hst
  have he := globalCellInterpolant_face (k := k) G.capMesh.complex
    (topVertexFinset G.capMesh.complex) (subset_topVertexFinset _) hk t
    (s : Set (E d)) hsub (G.rootData f) p hp hx
  calc
    _ = ((G.capInterpolant k f).val t).val x.val :=
      (G.capInterpolant k f).property _ _ _ (G.capCellAt_incident x)
        (convexHull_mono hsub hx)
    _ = p.val x.val := he
    _ = f x := by rw [← hp hx,rootData,dif_pos x.property]

theorem capRawRoot_frameFacePolynomial (u : G.CapGauge g k) :
    G.RootFacePolynomial k (G.capRawRoot g k u) := by
  intro s hs hB
  have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets G.capMesh G.Boundary := by
    rw [← G.rootMatch]
    exact ⟨s,hs,rfl,hB⟩
  obtain ⟨t,ht,he,htB⟩ := hm
  obtain ⟨T,hT⟩ := face_in_topCell G.capMesh ht
  have hsub : (t : Set (E d)) ⊆ T.val := by exact_mod_cast hT
  refine ⟨u.val.val T,?_⟩
  intro y hy
  rw [rootData,dif_pos (hB hy)]
  exact u.val.property (G.capCellAt ⟨y,hB hy⟩) T y
    (G.capCellAt_incident _) (convexHull_mono hsub (he ▸ hy))

/-- Every complete cap quotient trace belongs to the actual frame range.
The proof constructs its full frame interpolant, including all modes. -/
theorem capRawRoot_mem_trace (hk : 0 < k) (u : G.CapGauge g k) :
    G.capRawRoot g k u ∈ G.Trace g k := by
  let f := G.capRawRoot g k u
  have hf : G.RootFacePolynomial k f := G.capRawRoot_frameFacePolynomial g k u
  have ha : ((G.rootInterpolant k f).val (g.rootCell g.anchor)).val g.anchor.val = 0 :=
    (G.rootInterpolant_at_root g k hk f hf g.anchor).trans u.property
  refine ⟨G.anchoredInterpolant g k f,?_⟩
  funext x
  change ((G.anchoredInterpolant g k f).val.val (g.rootCell x)).val x.val = f x
  rw [G.anchoredInterpolant_eq g k f ha]
  exact G.rootInterpolant_at_root g k hk f hf x

def capRoot (hk : 0 < k) : G.CapGauge g k →ₗ[ℝ] G.Trace g k :=
  (G.capRawRoot g k).codRestrict (G.Trace g k) (G.capRawRoot_mem_trace g k hk)

def capAnchoredInterpolant (f : G.Boundary → ℝ) : G.CapGauge g k :=
  G.capGaugeProjection g k (G.capInterpolant k f)

theorem capAnchoredInterpolant_eq (f : G.Boundary → ℝ)
    (h : ((G.capInterpolant k f).val (G.capCellAt g.anchor)).val g.anchor.val = 0) :
    (G.capAnchoredInterpolant g k f).val = G.capInterpolant k f := by
  change G.capInterpolant k f-constantMatched _ _ _ = _
  rw [show matchedEvaluation _ _ _ _ (G.capInterpolant k f) = 0 from h,map_zero]
  exact sub_zero (G.capInterpolant k f)

/-- A produced complete cap section for the frame's exact root quotient.
It is a global nodal interpolant on the actual cap, not an assumed lift. -/
def capSection : G.Trace g k →ₗ[ℝ] G.CapGauge g k where
  toFun x := G.capAnchoredInterpolant g k x.val
  map_add' x y := by
    unfold capAnchoredInterpolant
    rw [← map_add]
    congr 1
    exact G.capInterpolant_add k _ _
  map_smul' r x := by
    unfold capAnchoredInterpolant
    rw [← map_smul]
    congr 1
    exact G.capInterpolant_smul k r _

theorem capSection_rawTrace (hk : 0 < k) (x : G.Trace g k) :
    G.capRawRoot g k (G.capSection g k x) = x.val := by
  obtain ⟨u,hu⟩ := x.property
  have hf : G.RootFacePolynomial k x.val := hu ▸ G.rawRoot_facePolynomial g k u
  have hfc := G.rootFacePolynomial_cap k x.val hf
  have hx : x.val g.anchor = 0 := by rw [← hu]; exact u.property
  have ha := (G.capInterpolant_at_root k hk x.val hfc g.anchor).trans hx
  funext y
  change ((G.capAnchoredInterpolant g k x.val).val.val (G.capCellAt y)).val y.val = x.val y
  rw [G.capAnchoredInterpolant_eq g k x.val ha]
  exact G.capInterpolant_at_root k hk x.val hfc y

theorem capSection_trace (hk : 0 < k) (x : G.Trace g k) :
    G.capRoot g k hk (G.capSection g k x) = x :=
  Subtype.ext (G.capSection_rawTrace g k hk x)

theorem capRoot_surjective (hk : 0 < k) : Function.Surjective (G.capRoot g k hk) :=
  fun x => ⟨G.capSection g k x,G.capSection_trace g k hk x⟩

abbrev CapKernel (hk : 0 < k) := LinearMap.ker (G.capRoot g k hk)

theorem capKernel_rawTrace_zero (hk : 0 < k) (b : G.CapKernel g k hk) :
    G.capRawTrace k b.val.val = 0 :=
  congrArg Subtype.val b.property

def capEnergy (hc : ∀ i : G.CapCell, IsCompact (G.capCells i)) : RealAction (G.CapGauge g k) :=
  gaugeEnergy (fun _ : G.CapCell => k) G.capCells hc (G.capCellAt g.anchor) g.anchor.val

theorem capEnergy_symm (hc : ∀ i : G.CapCell, IsCompact (G.capCells i)) :
    actionSymmetric (G.capEnergy g k hc) :=
  pullAction_symm _ (matchedEnergyAction_symm hc) _

theorem capEnergy_psd (hc : ∀ i : G.CapCell, IsCompact (G.capCells i)) :
    actionPSD (G.capEnergy g k hc) :=
  pullAction_psd _ (matchedEnergyAction_psd hc) _

theorem capEnergy_positive (hc : ∀ i : G.CapCell, IsCompact (G.capCells i))
    (hne : ∀ i : G.CapCell, (interior (G.capCells i)).Nonempty)
    (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j) :
    actionPositive (G.capEnergy g k hc) := by
  letI : Nonempty G.CapCell := ⟨G.capCellAt g.anchor⟩
  exact gaugeEnergy_positive (fun _ : G.CapCell => k) G.capCells hc hne hconn _ _

variable (hk : 0 < k) (hc : ∀ i : G.CapCell, IsCompact (G.capCells i))
  (hne : ∀ i : G.CapCell, (interior (G.capCells i)).Nonempty)
  (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

include hne hconn in
theorem capKernel_positive : actionPositive (kernelAction (G.capEnergy g k hc) (G.capRoot g k hk)) := by
  intro b hb
  exact G.capEnergy_positive g k hc hne hconn b (fun h => hb (Subtype.ext h))

def capLift : G.Trace g k →ₗ[ℝ] G.CapGauge g k :=
  FibreCap.lift (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k)
    (G.capKernel_positive g k hk hc hne hconn)

def capResponse : RealAction (G.Trace g k) :=
  FibreCap.response (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k)
    (G.capKernel_positive g k hk hc hne hconn)

def capKernelPart : G.CapGauge g k →ₗ[ℝ] G.CapKernel g k hk :=
  FibreCap.kernelPart (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k)
    (G.capSection_trace g k hk) (G.capKernel_positive g k hk hc hne hconn)

def capSplitEquiv : G.CapGauge g k ≃ₗ[ℝ] G.Trace g k × G.CapKernel g k hk :=
  FibreCap.splitEquiv (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k)
    (G.capSection_trace g k hk) (G.capKernel_positive g k hk hc hne hconn)

/-- Full ordinary-cap fields, including one restored raw common constant
and every zero-trace bubble.  This is the physical leaf type needed before
recursive response condensation. -/
def rawCapSplitEquiv : G.CapFields k ≃ₗ[ℝ] ℝ × (G.Trace g k × G.CapKernel g k hk) :=
  (matchedGaugeEquiv (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr (G.capSplitEquiv g k hk hc hne hconn))

theorem cap_reconstruct (v : G.CapGauge g k) :
    G.capLift g k hk hc hne hconn (G.capRoot g k hk v)+
      (G.capKernelPart g k hk hc hne hconn v : G.CapGauge g k) = v :=
  FibreCap.reconstruct _ _ _ (G.capSection_trace g k hk) _ v

theorem rawCap_reconstruct (p : G.CapFields k) :
    (G.capLift g k hk hc hne hconn (G.capRoot g k hk (G.capGaugeProjection g k p))+
      (G.capKernelPart g k hk hc hne hconn (G.capGaugeProjection g k p) : G.CapGauge g k)).val+
      constantMatched (fun _ : G.CapCell => k) G.capCells (G.capAnchor g k p) = p := by
  rw [G.cap_reconstruct g k hk hc hne hconn]
  exact gauge_reconstruct (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val p

theorem capLift_trace (x : G.Trace g k) :
    G.capRoot g k hk (G.capLift g k hk hc hne hconn x) = x :=
  FibreCap.lift_trace _ _ _ (G.capSection_trace g k hk) _ x

theorem capLift_rawTrace (x : G.Trace g k) :
    G.capRawRoot g k (G.capLift g k hk hc hne hconn x) = x.val :=
  congrArg Subtype.val (G.capLift_trace g k hk hc hne hconn x)

theorem capLift_minimizes (x : G.Trace g k) :
    minimizesFibre (G.capEnergy g k hc) (G.capRoot g k hk) x
      (G.capLift g k hk hc hne hconn x) :=
  FibreCap.lift_minimizes _ _ _ (G.capEnergy_symm g k hc) (G.capEnergy_psd g k hc)
    (G.capSection_trace g k hk) _ x

/-- The same produced minimizer, with the actual common constant restored,
minimizes over every full cap field with that complete raw boundary trace. -/
theorem restoredCap_minimizes (x : G.Trace g k) (c : ℝ) :
    minimizesFibre (matchedEnergyAction hc) (G.capRawTrace k) (fun y => x.val y+c)
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val
        (G.capLift g k hk hc hne hconn x) c) := by
  refine ⟨?_,?_⟩
  · funext y
    rw [G.capRawTrace_restoreGauge g k,G.capLift_rawTrace g k hk hc hne hconn]
  · intro v hv
    have hx : x.val g.anchor = 0 := by
      obtain ⟨u,hu⟩ := x.property
      rw [← hu]
      exact u.property
    have ha : G.capAnchor g k v = c := by
      have hh := congrFun hv g.anchor
      change G.capAnchor g k v = x.val g.anchor+c at hh
      simpa only [hx,zero_add] using hh
    have hr : G.capRoot g k hk (G.capGaugeProjection g k v) = x := by
      apply Subtype.ext
      funext y
      change G.capRawRoot g k (G.capGaugeProjection g k v) y = x.val y
      rw [G.capRawRoot_gaugeProjection,congrFun hv y,ha]
      ring
    change matchedEnergy
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val
        (G.capLift g k hk hc hne hconn x) c)
      (restoreGauge (fun _ : G.CapCell => k) G.capCells (G.capCellAt g.anchor) g.anchor.val
        (G.capLift g k hk hc hne hconn x) c) ≤ matchedEnergy v v
    rw [restoreGauge_energy,matchedEnergy_gaugeSplit (fun _ : G.CapCell => k) G.capCells
      (G.capCellAt g.anchor) g.anchor.val v v]
    exact (G.capLift_minimizes g k hk hc hne hconn x).2 (G.capGaugeProjection g k v) hr

theorem capLift_orthogonal (x : G.Trace g k) (b : G.CapKernel g k hk) :
    matchedEnergy (G.capLift g k hk hc hne hconn x).val b.val.val = 0 :=
  FibreCap.lift_orthogonal (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k) (G.capKernel_positive g k hk hc hne hconn) x b

theorem capLift_pairing (x : G.Trace g k) (v : G.CapGauge g k) :
    matchedEnergy (G.capLift g k hk hc hne hconn x).val v.val =
      G.capResponse g k hk hc hne hconn x (G.capRoot g k hk v) :=
  FibreCap.lift_pairing (G.capEnergy g k hc) (G.capRoot g k hk) (G.capSection g k) (G.capSection_trace g k hk) (G.capKernel_positive g k hk hc hne hconn) x v

theorem capLift_pairing_raw (x : G.Trace g k) (v : G.CapFields k) :
    matchedEnergy (G.capLift g k hk hc hne hconn x).val v =
      G.capResponse g k hk hc hne hconn x
        (G.capRoot g k hk (G.capGaugeProjection g k v)) := by
  rw [matchedEnergy_gaugeSplit (fun _ : G.CapCell => k) G.capCells
    (G.capCellAt g.anchor) g.anchor.val
    (G.capLift g k hk hc hne hconn x).val v,gaugeSplit_coe]
  exact G.capLift_pairing g k hk hc hne hconn x (G.capGaugeProjection g k v)

theorem capResponse_symm : actionSymmetric (G.capResponse g k hk hc hne hconn) :=
  FibreCap.response_symm _ _ _ (G.capEnergy_symm g k hc) _

theorem capResponse_psd : actionPSD (G.capResponse g k hk hc hne hconn) :=
  FibreCap.response_psd _ _ _ (G.capEnergy_psd g k hc) _

theorem capResponse_positive : actionPositive (G.capResponse g k hk hc hne hconn) :=
  FibreCap.response_positive _ _ _ (G.capEnergy_positive g k hc hne hconn)
    (G.capSection_trace g k hk) _

theorem cap_mixedEnergy (u v : G.CapGauge g k) :
    matchedEnergy u.val v.val =
      G.capResponse g k hk hc hne hconn (G.capRoot g k hk u) (G.capRoot g k hk v)+
        matchedEnergy (G.capKernelPart g k hk hc hne hconn u).val.val
          (G.capKernelPart g k hk hc hne hconn v).val.val :=
  FibreCap.mixed_energy _ _ _ (G.capEnergy_symm g k hc) (G.capSection_trace g k hk) _ u v

theorem rawCap_mixedEnergy (p q : G.CapFields k) :
    matchedEnergy p q =
      G.capResponse g k hk hc hne hconn
        (G.capRoot g k hk (G.capGaugeProjection g k p))
        (G.capRoot g k hk (G.capGaugeProjection g k q))+
      matchedEnergy
        (G.capKernelPart g k hk hc hne hconn (G.capGaugeProjection g k p)).val.val
        (G.capKernelPart g k hk hc hne hconn (G.capGaugeProjection g k q)).val.val := by
  rw [matchedEnergy_gaugeSplit (fun _ : G.CapCell => k) G.capCells
    (G.capCellAt g.anchor) g.anchor.val p q]
  exact G.cap_mixedEnergy g k hk hc hne hconn (G.capGaugeProjection g k p) (G.capGaugeProjection g k q)

end PhysicalFrameGeometry
end RitzPk
