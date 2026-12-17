import RitzPk.Completion.Public.RegularChange
import RitzPk.Completion.Public.RegularInitialEstimates
import RitzPk.Completion.Public.IntrinsicApproximation
import RitzPk.Completion.Geometry.FaithfulLiftH01
import RitzMain.Realization.HostPerturbationGeometry

/-!
# Regular reconstruction from an initial displacement and adjacent refinements

The data contain the meshes after insertion, the small ambient residuals
and the geometric subdivisions. The constructors below derive global
invertibility, ambient H01 transport, full-space inclusion, coherence,
all-later approximation and convergence on the actual computed meshes.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}
  {A : ℝ}

namespace RegularTransfer
open Geometry.FaithfulLift
variable {M N : MappedMesh Ω} {L : ℝ≥0}

/-- A geometric subdivision implies transported membership of every
mode of every fixed degree. Exceptional sets move by the forward map. -/
def ofSubdivision (e : E d ≃ₜ E d)
    (he : e '' (Ω : Set (E d)) = (Ω : Set (E d)))
    (hf : LipschitzWith L e) (hg : LipschitzWith L e.symm)
    (S : TransportedMeshRefinement M N e) (k : ℕ) : FullSpaceTransport M N k where
  map := pushCLM e he hf hg
  forward := e
  inverse := e.symm
  forward_inverse := e.apply_symm_apply
  inverse_forward := e.symm_apply_apply
  representation := push_ae e he hf hg
  full_inclusion := by
    intro u
    apply (mem_fullMappedP_iff Ω (fun _ => k) N.T _).mpr
    intro j
    obtain ⟨a,ha⟩ := (mem_fullMappedP_iff Ω (fun _ => k) M.T u.val).mp u.property (S.parent j)
    have hp : (fun y => evalPolynomial a (S.reference j y)) ∈ totalDegreeSpace d k :=
      totalDegree_comp_affine ⟨a,rfl⟩ (S.reference j)
    obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
    refine ⟨b,(ae_restrict_iff' (N.T j).compactCell.measurableSet).mpr ?_⟩
    have hc := (ae_restrict_iff' (M.T (S.parent j)).compactCell.measurableSet).mp ha
    filter_upwards [push_ae e he hf hg u.val,ae_symm e hf hc] with x hx hxc
    intro hxj
    obtain ⟨hi,heq⟩ := S.inverse_coordinates e.symm_apply_apply j hxj
    refine (hx.trans (hxc hi)).trans ?_
    change evalPolynomial a ((M.T (S.parent j)).inverse (e.symm x)) =
      evalPolynomial b ((N.T j).inverse x)
    rw [heq]
    exact (congrFun hb ((N.T j).inverse x)).symm

theorem map_ext (S T : FullSpaceTransport M N k)
    (h : ∀ x, S.forward x = T.forward x) : S.map = T.map := by
  have he : S.inverse = T.inverse := by
    funext x
    calc
      S.inverse x = S.inverse (T.forward (T.inverse x)) := by rw [T.forward_inverse]
      _ = T.inverse x := by rw [← h,S.inverse_forward]
  apply ContinuousLinearMap.ext
  intro u
  apply H01_value_injective Ω
  apply Lp.ext
  have hs := S.representation u
  rw [he] at hs
  exact hs.trans (T.representation u).symm

theorem map_id (T : FullSpaceTransport M M k)
    (h : ∀ x, T.forward x = x) : T.map = ContinuousLinearMap.id ℝ (H01 Ω) := by
  have he : T.inverse = id := by
    funext x
    exact (h (T.inverse x)).symm.trans (T.forward_inverse x)
  apply ContinuousLinearMap.ext
  intro u
  apply H01_value_injective Ω
  apply Lp.ext
  have ht := T.representation u
  rw [he] at ht
  exact ht

end RegularTransfer

/-- Forward geometric work left to a construction after the physical
insertion. Only the first subdivision and successive ones are requested.
No comparison of old and new maxima, approximation theorem or transport
of Sobolev functions is an input. -/
structure ReconstructedStages (R : FixedRealization Ω) (m : ℕ)
    {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (G : RegularGeometryConstants) (A : ℝ) where
  mesh : ℕ → MappedMesh Ω
  stage : ∀ J, F.stage J = .mapped Ω (mesh J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  normalized : NormalizedRegularMaps mesh m G
  layer : BoundaryLayerGeometry mesh
  layerBound : layer.constant ≤ G.layer
  changeMap : ℕ → RegularChange Ω
  start : TransportedMeshRefinement R.mesh (mesh 0) ((changeMap 0).home hd)
  step : ∀ J, TransportedMeshRefinement (mesh J) (mesh (J+1))
    ((changeMap J).between (changeMap (J+1)) hd)
  positive : 0 < A
  transportBound : 12*A ≤ G.transport
  value : ∀ J x, ‖(changeMap J).displacement x‖ ≤
    A*(mesh J).maxDiameter*oldDerivativeModulus R (A*(mesh J).maxDiameter)
  lip : ∀ J x y, dist ((changeMap J).displacement x) ((changeMap J).displacement y) ≤
    A*oldDerivativeModulus R (A*(mesh J).maxDiameter)*dist x y

namespace ReconstructedStages
variable (Q : ReconstructedStages R m F G A)

abbrev home (i : ℕ) := (Q.changeMap i).home hd
abbrev between (i j : ℕ) := (Q.changeMap i).between (Q.changeMap j) hd

theorem between_refl (i : ℕ) (x : E d) : Q.between i i x = x :=
  (Q.home i).apply_symm_apply x

theorem between_trans (i j l : ℕ) (x : E d) :
    Q.between i l x = Q.between j l (Q.between i j x) := by
  change Q.home l ((Q.home i).symm x) =
    Q.home l ((Q.home j).symm (Q.home j ((Q.home i).symm x)))
  rw [Homeomorph.symm_apply_apply]

theorem from_start (i j : ℕ) (x : E d) :
    Q.home j x = Q.between i j (Q.home i x) := by
  change Q.home j x = Q.home j ((Q.home i).symm (Q.home i x))
  rw [Homeomorph.symm_apply_apply]

theorem subdivision (i j : ℕ) (hij : i ≤ j) :
    Nonempty (TransportedMeshRefinement (Q.mesh i) (Q.mesh j) (Q.between i j)) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have he : (Q.between i i : E d → E d) = id := funext (Q.between_refl i)
    rw [he]
    exact ⟨TransportedMeshRefinement.refl _⟩
  | succ j h ih =>
    obtain ⟨T⟩ := ih
    have he : (Q.between i (j+1) : E d → E d) = (Q.between j (j+1)) ∘ Q.between i j :=
      funext (Q.between_trans i j (j+1))
    rw [he]
    exact ⟨T.trans (Q.step j)⟩

theorem initialSubdivision (j : ℕ) :
    Nonempty (TransportedMeshRefinement R.mesh (Q.mesh j) (Q.home j)) := by
  obtain ⟨T⟩ := Q.subdivision 0 j (Nat.zero_le _)
  have he : (Q.home j : E d → E d) = (Q.between 0 j) ∘ Q.home 0 := funext (Q.from_start 0 j)
  rw [he]
  exact ⟨Q.start.trans T⟩

def initial (j : ℕ) : FullSpaceTransport R.mesh (Q.mesh j) k :=
  RegularTransfer.ofSubdivision (Q.home j) ((Q.changeMap j).image hd)
    ((Q.changeMap j).lipschitz hd) ((Q.changeMap j).inverse_lipschitz hd)
    (Classical.choice (Q.initialSubdivision j)) k

def interstage (i j : ℕ) (hij : i ≤ j) : FullSpaceTransport (Q.mesh i) (Q.mesh j) k :=
  RegularTransfer.ofSubdivision (Q.between i j)
    ((Q.changeMap i).between_image (Q.changeMap j) hd)
    ((Q.changeMap i).between_lip (Q.changeMap j) hd)
    ((Q.changeMap i).between_inv (Q.changeMap j) hd)
    (Classical.choice (Q.subdivision i j hij)) k

theorem cocycle : ExactTransportCocycle Q.mesh k Q.interstage := by
  refine ⟨fun i => RegularTransfer.map_id (Q.interstage i i le_rfl) (Q.between_refl i),?_⟩
  intro i j l hij hjl
  exact RegularTransfer.map_ext (Q.interstage i l (hij.trans hjl))
    (RegularTransfer.comp (Q.interstage j l hjl) (Q.interstage i j hij)
      ((Q.changeMap j).between_lip (Q.changeMap l) hd)) (Q.between_trans i j l)

theorem initialCocycle (i j : ℕ) (hij : i ≤ j) :
    (Q.initial j).map = (Q.interstage i j hij).map.comp (Q.initial i).map :=
  RegularTransfer.map_ext (Q.initial j)
    (RegularTransfer.comp (Q.interstage i j hij) (Q.initial i)
      ((Q.changeMap i).between_lip (Q.changeMap j) hd)) (Q.from_start i j)

def interiorFamily : AffineInteriorFamily Ω C.shape where
  mesh := Q.mesh
  faceToFace J := (Q.compatible J).1
  chartBiLipschitz J i := ⟨_,Geometry.SuppliedFamily.closedCell_of_normalized
    (by omega : 0 < d) _ (Q.normalized.metric J) i⟩
  shape J := by
    have h := F.shape J
    rw [Q.stage J] at h
    exact h
  fine := by
    apply F.maximumTendsToZero.congr'
    filter_upwards [] with J
    change (F.stage J).maximum = _
    rw [Q.stage J]
    rfl
  eventuallyAffine := Q.layer.eventuallyAffine

include Q in
theorem approximation (hk : 1 ≤ k) : F.H01Approximation := by
  have h₁ := affineInterior_P1_approximation_from_nodal hd C.shape C.shape_pos Q.interiorFamily
  have h := meshApproximation_degree_mono Q.mesh (fun _ _ => 1) (fun _ _ => k)
    (fun _ _ => hk) h₁
  intro u ε hε
  filter_upwards [h u ε hε] with J hJ
  obtain ⟨v,hv⟩ := hJ
  refine ⟨⟨v.val,?_⟩,hv⟩
  rw [PersistentFixed.ambientSpace_eq_of_mapped (F.inner J) (Q.mesh J) (Q.stage J)]
  exact v.property

def transport (hk : 1 ≤ k) : RegularTransportExtras R m k hd C ell Λ ν F where
  mesh := Q.mesh
  stage := Q.stage
  compatible := Q.compatible
  regular := Q.normalized.forwardRegular
  layer := Q.layer
  initial := Q.initial
  interstage := Q.interstage
  cocycle := Q.cocycle
  initialCocycle := Q.initialCocycle
  interstageForwardId := Q.between_refl
  interstageForwardCocycle := fun i j l _ _ => Q.between_trans i j l
  initialForwardCocycle := fun i j _ => Q.from_start i j
  approximation := Q.approximation hk
  gradientConvergence := Geometry.gradientConverges_of_H01Approximation F (Q.approximation hk)
  H01Convergence := Geometry.H01Converges_of_H01Approximation F R.mesh.bounded (Q.approximation hk)

theorem geometry (hk : 1 ≤ k) : RegularTransportGeometry (Q.transport hk) := {
  initialSubdivision := Q.initialSubdivision
  interstageSubdivision := Q.subdivision
  initialBiLipschitz J := ⟨2,(Q.changeMap J).lipschitz hd,(Q.changeMap J).inverse_lipschitz hd⟩
  interstageBiLipschitz i j _ := ⟨2*2,(Q.changeMap i).between_lip (Q.changeMap j) hd,
    (Q.changeMap i).between_inv (Q.changeMap j) hd⟩
  initialOutside J _ hx := (Q.changeMap J).fixed hd hx
  interstageOutside i j _ _ hx := (Q.changeMap i).between_fixed (Q.changeMap j) hd hx
  initialDomain J := (Q.changeMap J).image hd
  interstageDomain i j _ := (Q.changeMap i).between_image (Q.changeMap j) hd
  initialBoundary J x hx := (Q.changeMap J).fixed hd (by
    rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2)
  interstageBoundary i j _ x hx := (Q.changeMap i).between_fixed (Q.changeMap j) hd (by
    rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2)

}

theorem residual (J : ℕ) (x : E d) : Q.home J x - x = (Q.changeMap J).displacement x := by
  rw [home,RegularChange.home_apply,add_sub_cancel_left]

theorem bounds (hk : 1 ≤ k) : InitialReconstructionBounds (Q.transport hk) A := {
  positive := Q.positive
  small := by
    intro J x y
    change dist (Q.home J x-x) (Q.home J y-y) ≤ _
    rw [Q.residual,Q.residual]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      (Q.changeMap J).small.dist_le_mul x y
  value := by
    intro J x
    change dist (Q.home J x) x ≤ _
    rw [dist_eq_norm,Q.residual]
    exact Q.value J x
  lip := by
    intro J x y
    change dist (Q.home J x-x) (Q.home J y-y) ≤ _
    rw [Q.residual,Q.residual]
    exact Q.lip J x y

}

def direct (hm : 1 ≤ m) (hk : 1 ≤ k) (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1) :
    DirectRegularFullExtras R m k hd C ell Λ ν F G :=
  InitialReconstructionBounds.direct (Q.transport hk) hm reg Q.normalized
    (Q.geometry hk) (Q.bounds hk) Q.transportBound Q.layerBound

/-- Only initial displacements on the reservoir need to be checked. -/
structure Preserves (K : AffineRealizationReservoir R) : Prop where
  support : C.support ⊆ K.reservoir
  fixed : ∀ J x, x ∈ K.reservoir → (Q.changeMap J).displacement x = 0

theorem core (hk : 1 ≤ k) {K : AffineRealizationReservoir R} (h : Q.Preserves K) :
    CoreTransportFixes (Q.transport hk) K := by
  have hf (J : ℕ) (x : E d) (hx : x ∈ K.reservoir) : Q.home J x = x := by
    rw [home,RegularChange.home_apply,h.fixed J x hx,add_zero]
  refine ⟨h.support,hf,?_⟩
  intro i j hij x hx
  change Q.between i j x = x
  calc
    _ = Q.between i j (Q.home i x) := by rw [hf i x hx]
    _ = Q.home j x := (Q.from_start i j x).symm
    _ = x := hf j x hx

theorem relative {S : RegularRealization Ω m}
    (Y : ReconstructedStages S.toFixedRealization m F G A)
    (hm : 1 ≤ m) (hk : 1 ≤ k) {K : AffineRealizationReservoir S.toFixedRealization}
    (h : Y.Preserves K) :
    RelativeEstimates (S := S) K A
      (Y.direct hm hk (fun i => first_extension (S.regularCell i) hm)) :=
  ⟨Y.core hk h,fun J x _ => (Y.bounds hk).value J x,
    fun J x _ y _ => (Y.bounds hk).lip J x y⟩

end ReconstructedStages
end RitzPk.Completion.Public
