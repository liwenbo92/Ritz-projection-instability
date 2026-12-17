import RitzPk.Completion.Public.RegularProjectedStage

/-!
# Full-space transport before normalized derivative estimates

These statements concern the original direct and prepared signatures.
They separate the cellwise C^m extensions from uniform derivative bounds
after reparametrization. The image of every closed cell, its chart,
and its physical trial space are retained throughout.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology NNReal ENNReal Classical

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {A b : ℝ}

structure Stages (R : FixedRealization Ω) (m : ℕ)
    {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (A b : ℝ) where
  mesh : ℕ → MappedMesh Ω
  stage : ∀ J, F.stage J = .mapped Ω (mesh J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  regular : ∀ J i, RegularCellExtension ((mesh J).T i) m
  inverse : ∀ J i, InverseRegularCellExtension ((mesh J).T i) m
  small : ∀ J, (mesh J).maxDiameter ≤ 1
  chartBound : ∀ J, Fin (mesh J).n → ℝ
  chartBiLipschitz : ∀ J i, ClosedCellBiLipschitz ((mesh J).T i) (chartBound J i)
  vertex : ∀ J i, ¬ (mesh J).WholeMapAffine i →
    ∃ a : Fin (d+1), ((mesh J).T i).forward ((mesh J).vertices i a) ∈ frontier (Ω : Set (E d))
  size : ∀ J, 1 ≤ J → ∀ i, ¬ (mesh J).WholeMapAffine i →
    b*(mesh J).maxDiameter ≤ diam ((mesh J).T i).cell
  changeMap : ℕ → RegularChange Ω
  start : ChartRestrictions R.mesh (mesh 0) ((changeMap 0).home hd)
  step : ∀ J, ChartRestrictions (mesh J) (mesh (J+1))
    ((changeMap J).between (changeMap (J+1)) hd)
  positive : 0 < A
  value : ∀ J x, ‖(changeMap J).displacement x‖ ≤
    A*(mesh J).maxDiameter*oldDerivativeModulus R (A*(mesh J).maxDiameter)
  lip : ∀ J x y, dist ((changeMap J).displacement x) ((changeMap J).displacement y) ≤
    A*oldDerivativeModulus R (A*(mesh J).maxDiameter)*dist x y

namespace Stages
variable (X : Stages R m F A b)

structure Preserves (K : AffineRealizationReservoir R) : Prop where
  support : C.support ⊆ K.reservoir
  fixed : ∀ J x, x ∈ K.reservoir → (X.changeMap J).displacement x = 0

theorem near (J : ℕ) (i : Fin (X.mesh J).n) (hi : ¬ (X.mesh J).WholeMapAffine i)
    {x : E d} (hx : x ∈ ((X.mesh J).T i).cell) :
    ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ diam ((X.mesh J).T i).cell := by
  obtain ⟨a,ha⟩ := X.vertex J i hi
  exact ⟨_,ha,dist_le_diam_of_mem ((X.mesh J).T i).compactCell.isBounded hx
    (FixedChart.physicalVertex_mem (X.mesh J) i a)⟩

theorem interior_affine : EventuallyAffineInterior X.mesh := by
  intro K hK hKΩ
  obtain ⟨r,hr,hball⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  have hlim : Tendsto (fun J => (X.mesh J).maxDiameter) atTop (𝓝 0) := by
    apply F.maximumTendsToZero.congr'
    filter_upwards [] with J
    change (F.stage J).maximum = _
    rw [X.stage]
    rfl
  filter_upwards [hlim.eventually (Iio_mem_nhds hr)] with J hJ i hi
  obtain ⟨x,hx,hKx⟩ := Set.nonempty_iff_ne_empty.mpr hi
  by_contra hn
  obtain ⟨z,hz,hdist⟩ := X.near J i hn hx
  have h : dist z x ≤ r := by
    rw [dist_comm]
    exact hdist.trans ((FixedChart.cell_diameter_bounds (X.mesh J) i).2.trans
      (show (X.mesh J).maxDiameter < r from hJ).le)
  rw [Ω.isOpen.frontier_eq] at hz
  exact hz.2 (hball (mem_cthickening_of_dist_le z x r K hKx h))

/-- All constants used for the layer are fixed before choosing a
grading pair or even a normalized geometry constant. -/
theorem layers (hd : 2 ≤ d) (R : FixedRealization Ω)
    (C : StructuralConstants d Ω) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ ∀ {m k : ℕ} {ell Λ ν A : ℝ}
      {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : Stages R m F A b),
      ∃ V : BoundaryLayerGeometry Y.mesh, V.constant ≤ L := by
  obtain ⟨B,hB,hvol⟩ := RegularBoundaryVolume.linear R
  obtain ⟨D,hD,hcount⟩ := layer_count hd hb C.shape_pos
  let L := max (D*B) B
  have hL : 0 < L := hB.trans_le (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro m k ell Λ ν A F Y
  have hpos (J : ℕ) := (FixedChart.diameters_pos (by omega : 0 < d) (Y.mesh J)).2
  have hv (J : ℕ) : (volume (⋃ i ∈ nonaffineCells (Y.mesh J), ((Y.mesh J).T i).cell)).toReal ≤
      B * (Y.mesh J).maxDiameter := by
    apply hvol _ (hpos J)
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
      rw [(Y.mesh J).cover]
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      obtain ⟨z,hz,hxz⟩ := Y.near J i (Finset.mem_filter.mp hi).2 hxi
      exact ⟨z,hz,hxz.trans (FixedChart.cell_diameter_bounds (Y.mesh J) i).2⟩
  refine ⟨⟨L,hL,Y.vertex,?_,?_,?_,Y.interior_affine⟩,le_rfl⟩
  · intro J i hi x hx
    obtain ⟨z,hz,hxz⟩ := Y.near J i hi hx
    exact (infDist_le_dist_of_mem hz).trans hxz
  · intro J hJ
    have hs := F.shape J
    rw [Y.stage J] at hs
    have h := hcount (Y.mesh J) (nonaffineCells (Y.mesh J)) (hpos J)
      (fun i hi => Y.size J hJ i (Finset.mem_filter.mp hi).2) hs B (hv J)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hpos J).le _))
  · intro J _
    exact (hv J).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos J).le)

variable (Q : Stages R m F A b)

def realization (J : ℕ) : FixedRealization Ω where
  mesh := Q.mesh J
  faceToFace := (Q.compatible J).1
  compatible := (Q.compatible J).2.1
  boundaryFitted := (Q.compatible J).2.2
  chartBound := Q.chartBound J
  chartBiLipschitz := Q.chartBiLipschitz J

def initialCover : TransportedMeshRefinement R.mesh (Q.mesh 0) ((Q.changeMap 0).home hd) :=
  ChartRestrictions.complete ((Q.changeMap 0).home hd) ((Q.changeMap 0).image hd) R.faceToFace Q.start

def adjacentCover (j : ℕ) : TransportedMeshRefinement (Q.mesh j) (Q.mesh (j+1))
    ((Q.changeMap j).between (Q.changeMap (j+1)) hd) :=
  ChartRestrictions.complete ((Q.changeMap j).between (Q.changeMap (j+1)) hd)
    ((Q.changeMap j).between_image (Q.changeMap (j+1)) hd) (Q.compatible j).1 (Q.step j)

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
    exact ⟨T.trans (Q.adjacentCover j)⟩

theorem initialSubdivision (j : ℕ) :
    Nonempty (TransportedMeshRefinement R.mesh (Q.mesh j) (Q.home j)) := by
  obtain ⟨T⟩ := Q.subdivision 0 j (Nat.zero_le _)
  have he : (Q.home j : E d → E d) = (Q.between 0 j) ∘ Q.home 0 := funext (Q.from_start 0 j)
  rw [he]
  exact ⟨Q.initialCover.trans T⟩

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
  chartBiLipschitz J i := ⟨_,Q.chartBiLipschitz J i⟩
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
  eventuallyAffine := Q.interior_affine

set_option maxHeartbeats 900000 in
include Q in
theorem approximation (hk : 1 ≤ k) : F.H01Approximation := by
  have h₁ := affineInterior_P1_approximation_from_nodal hd C.shape C.shape_pos Q.interiorFamily
  have h := meshApproximation_degree_mono Q.mesh (fun _ _ => 1) (fun _ _ => k)
    (fun _ _ => hk) h₁
  intro u ε hε
  filter_upwards [h u ε hε] with J hJ
  obtain ⟨v,hv⟩ := hJ
  refine ⟨⟨(show H01 Ω from v.val),?_⟩,hv⟩
  rw [RitzPk.Completion.PersistentFixed.ambientSpace_eq_of_mapped (F.inner J) (Q.mesh J) (Q.stage J)]
  exact v.property

variable (V : BoundaryLayerGeometry Q.mesh)

def transport (hk : 1 ≤ k) : RegularTransportExtras R m k hd C ell Λ ν F where
  mesh := Q.mesh
  stage := Q.stage
  compatible := Q.compatible
  regular := Q.regular
  layer := V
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

theorem geometry (hk : 1 ≤ k) : RegularTransportGeometry (Q.transport V hk) := {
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

theorem bounds (hk : 1 ≤ k) : InitialReconstructionBounds (Q.transport V hk) A := {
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

theorem core (hk : 1 ≤ k) {K : AffineRealizationReservoir R} (h : Q.Preserves K) :
    CoreTransportFixes (Q.transport V hk) K := by
  have hf (J : ℕ) (x : E d) (hx : x ∈ K.reservoir) : Q.home J x = x := by
    rw [home,RegularChange.home_apply,h.fixed J x hx,add_zero]
  refine ⟨h.support,hf,?_⟩
  intro i j hij x hx
  change Q.between i j x = x
  calc
    _ = Q.between i j (Q.home i x) := by rw [hf i x hx]
    _ = Q.home j x := (Q.from_start i j x).symm
    _ = x := hf j x hx

def direct (hm : 1 ≤ m) (hk : 1 ≤ k) (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1) :
    DirectRegularExtras R m k hd C ell Λ ν F where
  toRegularTransportExtras := Q.transport V hk
  initialPiecewiseC1 := by
    intro j i
    obtain ⟨T⟩ := Q.initialSubdivision j
    exact T.pieces (R := R) (Q.home j).symm_apply_apply
      ((Q.changeMap j).inverse_lipschitz hd) (Q.regular j) hm i
  interstagePiecewiseCm := by
    intro i j hij a
    obtain ⟨T⟩ := Q.subdivision i j hij
    exact T.pieces (R := Q.realization i) (Q.between i j).symm_apply_apply
      ((Q.changeMap i).between_inv (Q.changeMap j) hd) (Q.regular j) le_rfl a
  modulus := oldDerivativeModulus R
  modulus_eq_original := rfl
  modulus_nonneg := volumeVariation_nonnegative R
  modulus_tends_zero := (volumeVariation_tends_zero R le_rfl reg).mono_left nhdsWithin_le_nhds
  rateConstant := A
  rateConstant_pos := Q.positive
  valueRate := fun j _ x _ => (Q.bounds V hk).value j x
  lipschitzRate := fun j _ x _ y _ => (Q.bounds V hk).lip j x y

end Stages

structure Continuation (S : RegularRealization Ω m)
    (K : AffineRealizationReservoir S.toFixedRealization) (a : ℝ)
    (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends DirectRegularExtras S.toFixedRealization m k hd C ell Λ ν F where
  fixedCore : CoreTransportFixes toRegularTransportExtras K
  geometry : RegularTransportGeometry toRegularTransportExtras
  valueAll : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((initial J).forward x) x ≤
      a*(mesh J).maxDiameter*oldDerivativeModulus S.toFixedRealization (a*(mesh J).maxDiameter)
  lipAll : ∀ J x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((initial J).forward x-x) ((initial J).forward y-y) ≤
      a*oldDerivativeModulus S.toFixedRealization (a*(mesh J).maxDiameter)*dist x y

def Stages.continueOn {S : RegularRealization Ω m} (Y : Stages S.toFixedRealization m F A b)
    (V : BoundaryLayerGeometry Y.mesh) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {K : AffineRealizationReservoir S.toFixedRealization} (h : Y.Preserves K) :
    Continuation S K A k hd C ell Λ ν F where
  toDirectRegularExtras := Y.direct V hm hk (fun i => first_extension (S.regularCell i) hm)
  fixedCore := Y.core V hk h
  geometry := Y.geometry V hk
  valueAll := fun j x _ => (Y.bounds V hk).value j x
  lipAll := fun j x _ y _ => (Y.bounds V hk).lip j x y

namespace Continuation
variable {S : RegularRealization Ω m} {K : AffineRealizationReservoir S.toFixedRealization}
  {a : ℝ} (D : Continuation S K a k hd C ell Λ ν F)

theorem uniform_limit (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ x ∈ (Ω : Set (E d)), dist ((D.initial J).forward x) x < ε := by
  have hs : Tendsto (fun J => a*(D.mesh J).maxDiameter) atTop (𝓝 0) := by
    simpa only [mul_zero] using D.toRegularTransportExtras.mesh_tends_zero.const_mul a
  have hw := (volumeVariation_tends_zero _ hm S.regularCell).comp hs
  filter_upwards [(hs.mul hw).eventually (gt_mem_nhds
    (show (0:ℝ)*0 < ε by simpa using hε))] with J hJ
  exact fun x hx => (D.valueAll J x hx).trans_lt hJ

end Continuation

namespace Rebase
variable (B : FrozenStage R m) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ r, 0 < a r)
    (D : Continuation B.base B.core (a k) k hd C ell Λ ν F)

def composite (J : ℕ) : FullSpaceTransport R.mesh (D.mesh J) k :=
  RegularTransfer.comp (D.initial J) ((B.preparation hm a ha).transport k)
    (Classical.choose_spec (D.geometry.initialBiLipschitz J)).1

def rebase : RegularTransportExtras R m k hd C ell Λ ν F where
  mesh := D.mesh
  stage := D.stage
  compatible := D.compatible
  regular := D.regular
  layer := D.layer
  initial := composite B hm a ha D
  interstage := D.interstage
  cocycle := D.cocycle
  initialCocycle i j hij := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun (D.initialCocycle i j hij)
      (((B.preparation hm a ha).transport k).map u)
  interstageForwardId := D.interstageForwardId
  interstageForwardCocycle := D.interstageForwardCocycle
  initialForwardCocycle i j hij x := D.initialForwardCocycle i j hij (B.step.forward x)
  approximation := D.approximation
  gradientConvergence := D.gradientConvergence
  H01Convergence := D.H01Convergence

theorem rebase_geometry : RegularTransportGeometry (rebase B hm a ha D) := {
  initialSubdivision J := by
    obtain ⟨T⟩ := D.geometry.initialSubdivision J
    exact ⟨B.subdivision.trans T⟩
  interstageSubdivision := D.geometry.interstageSubdivision
  initialBiLipschitz J := by
    obtain ⟨L,hL,hi⟩ := D.geometry.initialBiLipschitz J
    refine ⟨L*B.L,hL.comp B.lip,?_⟩
    change LipschitzWith (L * B.L) (B.step.inverse ∘ (D.initial J).inverse)
    rw [mul_comm L B.L]
    exact B.invLip.comp hi
  interstageBiLipschitz := D.geometry.interstageBiLipschitz
  initialOutside J x hx := by
    change (D.initial J).forward (B.step.forward x) = x
    rw [B.outside x hx,D.geometry.initialOutside J x hx]
  interstageOutside := D.geometry.interstageOutside
  initialDomain J := by
    change ((D.initial J).forward ∘ B.step.forward) '' (Ω : Set (E d)) = _
    rw [Set.image_comp,B.image,D.geometry.initialDomain]
  interstageDomain := D.geometry.interstageDomain
  initialBoundary J x hx := by
    change (D.initial J).forward (B.step.forward x) = x
    rw [B.boundary x hx,D.geometry.initialBoundary J x hx]
  interstageBoundary := D.geometry.interstageBoundary
}

def preparedExtras : PreparedRegularExtras R m (B.preparation hm a ha) k hd C ell Λ ν F where
  toRegularTransportExtras := rebase B hm a ha D
  laterFromPrepared := D.initial
  factorization _ := rfl
  factorizationForward _ _ := rfl
  limitPreparation ε hε := by
    filter_upwards [D.uniform_limit hm hε] with J hJ
    intro x hx
    apply hJ (B.step.forward x)
    have hi := mem_image_of_mem B.step.forward hx
    rw [B.image] at hi
    exact hi
  supportInReservoir := D.fixedCore.support
  laterReservoirFixed := D.fixedCore.initial
  interstageReservoirFixed := D.fixedCore.interstage
  initialPiecewiseC1 J := by
    let H := rebase_geometry B hm a ha D
    obtain ⟨T⟩ := H.initialSubdivision J
    obtain ⟨_,_,hi⟩ := H.initialBiLipschitz J
    exact T.pieces (R := R) ((rebase B hm a ha D).initial J).inverse_forward hi (D.regular J) hm
  interstagePiecewiseCm := D.interstagePiecewiseCm
  preparedValueRate := D.valueAll
  preparedLipschitzRate := D.lipAll

end Rebase
end RitzPk.Completion.Public.RegularPhysical
