import RitzPk.Completion.Geometry.PersistentFrozenBank
import RitzPk.Completion.Geometry.SuppliedSimilarityCertificate

/-!
# Frozen packet placement directly on the final moving cells

A local affine change of reference coordinates is allowed separately on
each copied cell. Neither a selected ambient function nor an estimate on
the Ritz map is a premise. Cover and regularity eliminate all unlisted
exterior cells, including cells meeting several boundary faces. The local
free-probe argument then runs on the actual final trial space.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory
open Geometry.PersistentReference Geometry.PersistentFrozen Geometry.PersistentCommonInput
open Geometry.SuppliedFamily
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {U D Ω B : TopologicalSpace.Opens (E d)}

/-- Only the copies of the local top cells are specified. The remaining
cells of the final mesh need not agree with the exact row background. -/
structure PacketCopies (M : MappedMesh U) (N : MappedMesh D) (r : ℝ) where
  index : Fin M.n → Fin N.n
  chart : Fin M.n → E d ≃ᵃ[ℝ] E d
  onto : ∀ j, BijOn (chart j) (M.T j).refCell (N.T (index j)).refCell
  agrees : ∀ j x, x ∈ (M.T j).refCell →
    (N.T (index j)).forward (chart j x) = SuppliedSimilarity.map 0 r ((M.T j).forward x)

namespace PacketCopies
variable {M : MappedMesh U} {N : MappedMesh D} {r : ℝ} (L : PacketCopies M N r)

/-- A single physical cell cannot represent two distinct normalized
top cells. No injectivity requirement is imposed on an input index. -/
theorem index_injective (hr : 0 < r) : Function.Injective L.index := by
  intro i j hij
  by_contra hne
  have hp := isOpen_interior.measure_pos volume (M.interiorsNonempty i)
  apply hp.ne'
  apply measure_mono_null _ (M.aeDisjoint hne)
  intro x hx
  refine ⟨interior_subset hx,?_⟩
  have hy : SuppliedSimilarity.map 0 r x ∈ (N.T (L.index i)).cell := by
    rw [← SuppliedSimilarity.cell_image_eq 0 hr (M.T i) (N.T (L.index i))
      (L.chart i) (L.onto i) (L.agrees i)]
    exact mem_image_of_mem _ (interior_subset hx)
  rw [hij] at hy
  have hz := SuppliedSimilarity.inverse_maps_cell 0 hr (M.T j) (N.T (L.index j))
    (L.chart j) (L.onto j) (L.agrees j) hy
  rwa [SuppliedSimilarity.inv_map 0 hr] at hz

theorem covers (hr : 0 < r) :
    (SuppliedSimilarity.imageOpen 0 hr U : Set (E d)) ⊆ ⋃ j, (N.T (L.index j)).cell := by
  rintro _ ⟨x,hx,rfl⟩
  have h : x ∈ closure (U : Set (E d)) := subset_closure hx
  rw [M.cover] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [← SuppliedSimilarity.cell_image_eq 0 hr (M.T j) (N.T (L.index j)) (L.chart j)
    (L.onto j) (L.agrees j)]
  exact mem_image_of_mem _ hj

/-- AE disjointness on the final mesh suffices. A point of an unlisted
closed cell in the open host would give an open intersection of positive
measure with a finite union of null intersections. -/
theorem exterior (hr : 0 < r) (hface : N.FaceToFace) (hboundary : N.BoundaryFitted)
    (i : Fin N.n) :
    (∃ j, L.index j = i) ∨
      Disjoint (N.T i).cell (SuppliedSimilarity.imageOpen 0 hr U : Set (E d)) := by
  by_cases hi : ∃ j, L.index j = i
  · exact Or.inl hi
  right
  let V := SuppliedSimilarity.imageOpen 0 hr U
  have hz : volume (⋃ j, (N.T i).cell ∩ (N.T (L.index j)).cell) = 0 := by
    apply measure_iUnion_null
    intro j
    exact N.aeDisjoint (show i ≠ L.index j from fun h => hi ⟨j,h.symm⟩)
  apply disjoint_left.mpr
  intro x hx hV
  have hx' : x ∈ closure (interior (N.T i).cell) := by
    apply closure_mono (show (N.T i).forward '' interior (N.T i).refCell ⊆
        interior (N.T i).cell from by
      rintro _ ⟨y,hy,rfl⟩
      exact Geometry.FixedChart.maps_referenceInterior N hface hboundary i hy)
    rw [original_cell_closure_interior_image N i]
    exact hx
  have hm : ((V : Set (E d)) ∩ interior (N.T i).cell).Nonempty :=
    mem_closure_iff.mp hx' _ V.isOpen hV
  have hp := (V.isOpen.inter isOpen_interior).measure_pos volume hm
  apply hp.ne'
  apply measure_mono_null _ hz
  rintro y ⟨hy,hyi⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (L.covers hr hy)
  exact mem_iUnion.mpr ⟨j,interior_subset hyi,hj⟩

/-- It is enough to copy the selected raw cells by affine reference
bijections. In particular this handles a final unit-simplex normalization.
The physical maps need agree only on the closed subcells. -/
def rechart {D' : TopologicalSpace.Opens (E d)} (N' : MappedMesh D')
    (f : Fin M.n → Fin N'.n) (A : Fin M.n → E d ≃ᵃ[ℝ] E d)
    (hA : ∀ j, BijOn (A j) (N.T (L.index j)).refCell (N'.T (f j)).refCell)
    (hF : ∀ j x, x ∈ (N.T (L.index j)).refCell →
      (N'.T (f j)).forward (A j x) = (N.T (L.index j)).forward x) :
    PacketCopies M N' r where
  index := f
  chart j := (L.chart j).trans (A j)
  onto j := (hA j).comp (L.onto j)
  agrees j x hx := (hF j _ ((L.onto j).1 hx)).trans (L.agrees j x hx)

end PacketCopies

variable {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed d k} (G : PacketBank I S) (m : ℕ) (hm : 0 < m) (n : ℕ)

/-- The full normalized filling frozen before the grading request. -/
abbrev packetMesh : MappedMesh (G.normalizedHost m hm).host.U :=
  Geometry.Host.subdivisionMesh (G.normalizedHost m hm).host
    (G.packet m hm n).filling (G.normalizedHost m hm).reference_interior
    (G.normalizedHost m hm).physicalInterior (G.normalizedHost m hm).mapsInterior

/-- Any actual pre-insertion host admitting this embedding gives the
copies. The pre-insertion domain may differ from the catalogue domain. -/
def returnCopies {T : FixedRealization D} {i : Fin T.mesh.n}
    (A : HostEmbedding T i (G.normalizedHost m hm) (dyadic m)) :
    PacketCopies (packetMesh G m hm n)
      (placedMesh T i (G.normalizedHost m hm).host
        (G.normalizedHost m hm).reference_interior (G.packet m hm n).filling
        A.reference A.reference_image) (dyadic m) where
  index := placedCoreIndex T i (G.normalizedHost m hm).host
    (G.normalizedHost m hm).reference_interior (G.normalizedHost m hm).physicalInterior
    (G.normalizedHost m hm).mapsInterior (G.packet m hm n).filling A.reference A.reference_image
  chart _ := A.reference
  onto := placedCore_reference T i (G.normalizedHost m hm).host
    (G.normalizedHost m hm).reference_interior (G.normalizedHost m hm).physicalInterior
    (G.normalizedHost m hm).mapsInterior (G.packet m hm n).filling A.reference A.reference_image
  agrees := placedCore_forward T i (G.normalizedHost m hm).host
    (G.normalizedHost m hm).reference_interior (G.normalizedHost m hm).physicalInterior
    (G.normalizedHost m hm).mapsInterior (G.packet m hm n).filling A.reference A.reference_image
    0 (r := dyadic m) (fun x _ => A.forward x)

/-- The original open host is fixed by the placement, even for other
ambient domains. I.support includes every anchor, including its boundary. -/
theorem packetInside (hI : I.support ⊆ (D : Set (E d))) : G.localHost m hm ≤ D := by
  rw [G.localHost_eq_anchor]
  exact (anchorOpen_subset_support (I := I) m hm).trans hI

variable (hd : 2 ≤ d) {N : MappedMesh D}
  (hI : I.support ⊆ (D : Set (E d))) (hface : N.FaceToFace) (hboundary : N.BoundaryFitted)
  (L : PacketCopies (packetMesh G m hm n) N (dyadic m))

/-- A physical certificate with the actual catalogue source and dual
in the final mesh. It works with arbitrary exterior cells. -/
def movingCertificate : SignedStageCertificate (N.pkStage k) I.support
    (G.frozen.signal * G.frozen.gamma ^ n) G.frozen.reaction := by
  let P := G.packet m hm n
  let Z := SuppliedSimilarity.placedCertificate hd 0 (dyadic_pos m)
    (packetInside G m hm hI) (packetMesh G m hm n) N L.index L.chart L.onto L.agrees
    (L.exterior (dyadic_pos m) hface hboundary) k G.frozen.reaction_pos.le
    (SignedStageCertificate.ofPositive P.certificate) P.freeReaction
  exact { input := Z.input, support := G.input_support m hm n, unit := Z.unit
          dual := Z.dual, signal_bound := Z.signal_bound, allProbe := Z.allProbe }

theorem moving_input (x : E d) :
    (movingCertificate G m hm n hd hI hface hboundary L).input x =
      G.input m hm n x := rfl

theorem moving_test_eq (hΩ : Ω ≤ B) (hD : D ≤ B) :
    H01_inclusion hD (H01_test D (movingCertificate G m hm n hd hI hface hboundary L).input) =
      H01_inclusion hΩ (H01_test Ω (G.input m hm n)) := by
  change H01_inclusion hD (H01_test D
    (affineExtendTest (packetInside G m hm hI) (G.localInput m hm n))) =
      H01_inclusion hΩ (H01_test Ω (affineExtendTest (G.inside m hm) (G.localInput m hm n)))
  rw [affineExtendTest_H01,affineExtendTest_H01] <;> rfl

theorem moving_dual_eq (hΩ : Ω ≤ B) (hD : D ≤ B) :
    H01_inclusion hD ((movingCertificate G m hm n hd hI hface hboundary L).dual.val : H01 D) =
      H01_inclusion hΩ (G.dual m hm n) := rfl

theorem moving_energy_eq :
    ‖H01_gradient D (H01_test D (movingCertificate G m hm n hd hI hface hboundary L).input)‖ =
      ‖H01_gradient Ω (H01_test Ω (G.input m hm n))‖ := by
  change ‖H01_gradient D (H01_test D
    (affineExtendTest (packetInside G m hm hI) (G.localInput m hm n)))‖ =
      ‖H01_gradient Ω (H01_test Ω (affineExtendTest (G.inside m hm) (G.localInput m hm n)))‖
  rw [affineExtendTest_gradient,affineExtendTest_gradient]

include hd hI hface hboundary L in
/-- Reaction for every zero-extended probe. The original local
free-probe estimate sees the full Dirichlet space after assembly. -/
theorem moving_member_reaction (hΩ : Ω ≤ B) (hD : D ≤ B) :
    H01_inclusion hΩ (G.dual m hm n) ∈ extendedTrial D B hD (N.pkStage k).V ∧
    ∀ v : extendedTrial D B hD (N.pkStage k).V,
      |H01_dirichlet B v (H01_inclusion hΩ (G.dual m hm n))| ≤
        G.frozen.reaction * (physicalEssentialSup B v).toReal := by
  let Z := movingCertificate G m hm n hd hI hface hboundary L
  have he : H01_inclusion hD (Z.dual.val : H01 D) = H01_inclusion hΩ (G.dual m hm n) := rfl
  refine ⟨⟨_,Z.dual.property,he⟩,?_⟩
  intro v
  obtain ⟨u,hu,heu⟩ := (mem_extendedTrial_iff D B hD _ _).mp v.property
  rw [← heu,← he]
  have hp := Z.allProbe ⟨u,hu⟩
  simpa only [H01_dirichlet,H01_inclusion_gradient,physicalEssentialSup,inclusion_eLpNorm] using! hp

end RitzPk.Completion.Inputs
