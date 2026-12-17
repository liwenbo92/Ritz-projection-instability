import RitzPk.Completion.HighDim.PacketNetworkBoundary
import RitzPk.Completion.HighDim.PacketPhysicalTrial
import RitzPk.Completion.HighDim.ConstantNeighborhoodShear

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzPk.AffineExpressions
open RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {n M : ℕ} {hp : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool}

namespace NetworkTrialPatches
variable (P : NetworkTrialPatches hp hlarge σ)

def physicalFull (x : E (n+2)) : ℝ := P.full (splitCoord n x)
def physicalProfile (z : E (n+1)) : ℝ := P.profile (fun j => z j)
def physicalConstantOpen (a : Fin 3) : Set (E (n+2)) :=
  splitCoord n ⁻¹' P.constantOpen a

theorem physicalConstantOpen_open (a : Fin 3) : IsOpen (P.physicalConstantOpen a) :=
  (P.constantOpen_open a).preimage (coordHomeomorph n).continuous

theorem physicalConstantOpen_disjoint : Pairwise (fun a b =>
    Disjoint (P.physicalConstantOpen a) (P.physicalConstantOpen b)) := by
  intro a b hab
  exact Set.disjoint_left.mpr (fun _ ha hb =>
    Set.disjoint_left.mp (P.constantOpen_disjoint hab) ha hb)

theorem physicalFull_constant (a : Fin 3) {x : E (n+2)}
    (hx : x ∈ P.physicalConstantOpen a) : P.physicalFull x=networkOwnerValue a :=
  P.full_constant_on_open a hx

end NetworkTrialPatches

def sourcePhysicalNormal (n : ℕ) : E (n+2) →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ (Z n) ℝ).comp (coordLinearEquiv n).toLinearMap

@[simp] theorem sourcePhysicalNormal_apply (n : ℕ) (x : E (n+2)) :
    sourcePhysicalNormal n x=(splitCoord n x).2 := rfl

namespace ConstantNetworkMesh
variable {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {A : Z n} {a₀ r₀ ε : ℝ} {extra : Finset (Form (Ambient n) × Form (Ambient n))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

def physicalFrame : _root_.Geometry.SimplicialComplex ℝ (E (n+2)) :=
  sourcePhysicalComplex T.frame

def physicalBoundary : _root_.Geometry.SimplicialComplex ℝ (E (n+2)) :=
  sourcePhysicalComplex T.trueBoundary

def physicalCarrier (_T : ConstantNetworkMesh P Q A a₀ r₀ extra ε) (a : Fin 3) : Set (E (n+2)) := splitCoord n ⁻¹' Q.carrier a

def physicalDomain (_T : ConstantNetworkMesh P Q A a₀ r₀ extra ε) : TopologicalSpace.Opens (E (n+2)) :=
  ⟨(coordHomeomorph n).symm '' packetFrameProduct hp hlarge,
    (coordHomeomorph n).symm.isOpenMap _ (packetFrameProduct_isOpen hp hlarge)⟩

theorem physicalFrame_finite : T.physicalFrame.faces.Finite :=
  simplicialComplexAffineImage_finite_faces T.frame (joinCoordinateAffine n)
    (joinCoordinateAffine_injective n) T.frame_finite

theorem physicalFrame_space : T.physicalFrame.space=closure (T.physicalDomain : Set (E (n+2))) := by
  rw [physicalFrame,sourcePhysicalComplex,simplicialComplexAffineImage_space,T.frame_space]
  exact (coordHomeomorph n).symm.image_closure _

theorem physicalBoundary_space : T.physicalBoundary.space=frontier (T.physicalDomain : Set (E (n+2))) := by
  rw [physicalBoundary,sourcePhysicalComplex,simplicialComplexAffineImage_space,T.trueBoundary_space]
  exact (coordHomeomorph n).symm.image_frontier _

theorem physicalBoundary_le : T.physicalBoundary ≤ T.physicalFrame := by
  intro s hs
  obtain ⟨t,ht,he⟩ := hs
  exact ⟨t,T.trueBoundary_le ht,he⟩

theorem physicalCarrier_image (a : Fin 3) :
    T.physicalCarrier a=(coordHomeomorph n).symm '' Q.carrier a := by
  ext x
  constructor
  · intro hx
    exact ⟨splitCoord n x,hx,join_split n x⟩
  · rintro ⟨y,hy,rfl⟩
    change splitCoord n (joinCoord n y) ∈ Q.carrier a
    rwa [split_join]

theorem physical_carrier_stars (a : Fin 3) (s : Finset (E (n+2)))
    (hs : s ∈ T.physicalFrame.faces)
    (hmeet : (convexHull ℝ (s : Set (E (n+2))) ∩ T.physicalCarrier a).Nonempty) :
    convexHull ℝ (s : Set (E (n+2))) ⊆ P.physicalConstantOpen a := by
  obtain ⟨t,ht,he⟩ := (simplicialComplexAffineImage_mem_faces T.frame
    (joinCoordinateAffine n) (joinCoordinateAffine_injective n) s).mp hs
  subst s
  rw [convexHull_finset_affineImage] at hmeet ⊢
  obtain ⟨x,⟨y,hy,rfl⟩,hx⟩ := hmeet
  have hyQ : y ∈ Q.carrier a := by
    change splitCoord n (joinCoord n y) ∈ Q.carrier a at hx
    rwa [split_join] at hx
  rintro x ⟨z,hz,rfl⟩
  have h := (T.carrier_stars a t ht ⟨y,hy,hyQ⟩ hz).2
  change splitCoord n (joinCoord n z) ∈ P.constantOpen a
  rwa [split_join]

theorem physical_boundary_marked_normal_zero {x : E (n+2)}
    (hx : x ∈ frontier (T.physicalDomain : Set (E (n+2))))
    (hm : x ∈ ⋃ a, T.physicalCarrier a) : sourcePhysicalNormal n x=0 := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp hm
  have hfront : splitCoord n x ∈ frontier (packetFrameProduct hp hlarge) := by
    have hi : x ∈ (coordHomeomorph n).symm '' frontier (packetFrameProduct hp hlarge) := by
      rw [(coordHomeomorph n).symm.image_frontier]
      exact hx
    obtain ⟨y,hy,rfl⟩ := hi
    change splitCoord n (joinCoord n y) ∈ frontier (packetFrameProduct hp hlarge)
    rwa [split_join]
  exact Q.carrier_frontier_normal_zero a ha hfront

/-- The coefficient is the actual P1 nodal interpolant on this physical
frame.  Its boundary values vanish because every marked true-boundary
vertex is an original normal-zero port contact. -/
theorem physical_shear_family :
    ∃ L : ℝ≥0,
    ∃ hLip : LipschitzWith L (NodalShear.coefficient T.physicalFrame
      (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a)),
    ∀ v : E (n+2), ∀ hsmall : L*‖v‖₊ < 1,
      let F := LocalizedShear.homeomorph
        (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
          (⋃ a, T.physicalCarrier a)) v hLip hsmall
      IsFaceAffine T.physicalFrame F ∧ EqOn F id T.physicalBoundary.space ∧
      F '' (T.physicalDomain : Set (E (n+2)))=(T.physicalDomain : Set (E (n+2))) ∧
      (sourcePhysicalNormal n v=0 → ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x) ∧
      (∀ s : simplicialTopCells T.physicalFrame,
        (∀ z ∈ s.val, z ∈ ⋃ a, T.physicalCarrier a) →
        ∀ x ∈ simplicialTopCellHull T.physicalFrame s,
          F x=x+sourcePhysicalNormal n x • v) ∧
      (∀ a, F '' P.physicalConstantOpen a=P.physicalConstantOpen a) ∧
      P.physicalFull ∘ F=P.physicalFull ∧ P.physicalFull ∘ F.symm=P.physicalFull := by
  letI : NeZero (n+2) := ⟨by omega⟩
  have hzero : ∀ s ∈ T.physicalBoundary.faces, ∀ z ∈ s,
      NodalShear.nodalValues (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a) z=0 := by
    intro s hs z hz
    by_cases hm : z ∈ ⋃ a, T.physicalCarrier a
    · rw [NodalShear.nodalValues,if_pos hm]
      exact T.physical_boundary_marked_normal_zero (by
        rw [← T.physicalBoundary_space]
        exact T.physicalBoundary.convexHull_subset_space hs (subset_convexHull ℝ _ hz)) hm
    · simp only [NodalShear.nodalValues,if_neg hm]
  obtain ⟨L,hLip,hfamily⟩ := NodalShear.exists_boundary_fixed_nodal_shear_family
    T.physicalFrame T.physicalBoundary T.physicalDomain T.physicalFrame_finite
    T.physicalFrame_space T.physicalBoundary_le
    (by rw [T.physicalBoundary_space]) (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a) hzero
  refine ⟨L,hLip,?_⟩
  intro v hsmall
  obtain ⟨ha,hfix,himage,hnormal,hthin⟩ := hfamily v hsmall
  obtain ⟨hU,hforward,hinverse⟩ := NodalShear.nodal_shear_preserves_constant_trial
    T.physicalFrame (sourcePhysicalNormal n) T.physicalCarrier P.physicalConstantOpen
    P.physicalConstantOpen_open P.physicalConstantOpen_disjoint T.physical_carrier_stars
    P.physicalFull networkOwnerValue (fun a x hx => P.physicalFull_constant a hx)
    hLip v hsmall
  exact ⟨ha,hfix,himage,hnormal,hthin,hU,hforward,hinverse⟩

theorem physical_matched_field {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : matchedLocalPk (fun _ : simplicialTopCells T.physicalFrame => k)
      (simplicialTopCellHull T.physicalFrame),
      ∀ s x, x ∈ simplicialTopCellHull T.physicalFrame s → (u.val s).val x=P.physicalFull x := by
  obtain ⟨v,hv⟩ := exists_exprPhysicalMatchedField hk P.fullExpr
    (fun s : SourceTopFace T.frame => convexHull ℝ (s.val : Set (Ambient n)))
    (fun s => T.trial_piece T.frame (Or.inr (Or.inl rfl)) s.val s.property.1)
  let e := sourceTopFacePhysicalEquiv T.frame
  have hcell (s : simplicialTopCells T.physicalFrame) :
      physicalSourceTopCells T.frame (e.symm s)=simplicialTopCellHull T.physicalFrame s := by
    have h := (sourceTopFacePhysicalEquiv_hull T.frame (e.symm s)).symm
    change physicalSourceTopCells T.frame (e.symm s)=
      simplicialTopCellHull T.physicalFrame (e (e.symm s)) at h
    simpa only [e.apply_symm_apply] using h
  have hvalue (s : simplicialTopCells T.physicalFrame) (x : E (n+2))
      (hx : x ∈ simplicialTopCellHull T.physicalFrame s) :
      (v.val (e.symm s)).val x=P.physicalFull x := hv (e.symm s) x (by
        change x ∈ physicalSourceTopCells T.frame (e.symm s)
        rwa [hcell])
  exact ⟨⟨fun s => v.val (e.symm s),fun i j x hi hj =>
    (hvalue i x hi).trans (hvalue j x hj).symm⟩,hvalue⟩

theorem physical_gauge_field {k : ℕ} (hk : 1 ≤ k)
    [Fintype (simplicialTopCells T.physicalFrame)]
    (s₀ : simplicialTopCells T.physicalFrame) (a : E (n+2))
    (ha : a ∈ simplicialTopCellHull T.physicalFrame s₀) :
    ∃ u : fieldGauge (fun _ : simplicialTopCells T.physicalFrame => k)
      (simplicialTopCellHull T.physicalFrame) s₀ a,
      ∀ s x, x ∈ simplicialTopCellHull T.physicalFrame s →
        (u.val.val s).val x=P.physicalFull x-P.physicalFull a := by
  obtain ⟨v,hv⟩ := T.physical_matched_field hk
  refine ⟨gaugeSplit _ _ s₀ a v,?_⟩
  intro s x hx
  change (v.val s).val x-(v.val s₀).val a=_
  rw [hv s x hx,hv s₀ a ha]

end ConstantNetworkMesh
end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim.PacketGeometry
open Set RitzMain.Analysis.Sobolev RitzPk.PacketPacking
open scoped Classical

variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)
  (P : NetworkTrialPatches p.packing_dimension p.packing_large p.packingStage)

theorem constantNetworkTrial_root {x : E (n+2)}
    (hx : x ∈ frontier (G.parent : Set (E (n+2)))) :
    P.physicalFull x=PacketParameters.ridge (x (0 : Fin (n+2))) := by
  have h := P.full_on_root_frontier (G.frontier_split_mem hx)
  exact h

theorem constantNetworkTrial_child (j : Fin p.childCount) {x : E (n+2)}
    (hx : x ∈ frontier (G.parent : Set (E (n+2)))) :
    P.physicalFull ((G.child j).apply x)=
      (1/2 : ℝ)*PacketParameters.ridge (x (0 : Fin (n+2)))+
        (if p.stage j then 1/2 else 0) := by
  unfold NetworkTrialPatches.physicalFull
  change P.full ((coordHomeomorph n) ((G.child j).apply x))=_
  rw [G.child_split_apply]
  have h := P.full_on_child_frontier (p.packingChildEquiv j) (G.frontier_split_mem hx)
  rw [p.packingStage_eq] at h
  exact h

theorem constantNetworkTrial_moving_slab {a₀ : ℝ} (ha : a₀ ≤ p.ratio)
    {x : E (n+2)} (hx : |p.normalCoordinate x| ≤ 2*a₀) :
    P.physicalFull x=P.physicalProfile (p.tangentialProjection x) := by
  have hs : |((coordHomeomorph n) x).2| ≤ 2*a₀ := by
    simpa [PacketParameters.normalCoordinate,p.packing_normalIndex,coordHomeomorph,splitCoord] using hx
  have h := P.full_on_moving_slab (show a₀ ≤ scale p.M from ha) hs
  simpa [NetworkTrialPatches.physicalFull,NetworkTrialPatches.physicalProfile,
    PacketParameters.tangentialProjection,PacketParameters.packing_tangentialIndex,coordHomeomorph,splitCoord] using h

end RitzPk.Completion.HighDim.PacketGeometry
