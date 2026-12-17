import RitzPk.Completion.Public.TwinRows
import RitzPk.Completion.Public.IntrinsicCatalogue
import RitzPk.Completion.Geometry.HigherHolder
import RitzPk.Completion.Core.UniversalReferenceClock

/-!
# One smooth realization for all geometry degrees

The closed support is selected once by a preliminary refinement of an
actual affine parent. The original volume maps remain fixed. Each trace
refinement consists of one identity copy of every original facet.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentReference Set
open scoped Classical Topology

variable {d n : ℕ}

/-- The order-q extension gives continuity of the actual iterated
derivative on the closed cell. One additional order supplies pairwise
local estimates. Their neighborhoods can be chosen independently. -/
theorem smooth_cell_holder {q : ℕ} {T : MappedCell d}
    (G : RegularCellExtension T q) (L : RegularCellExtension T (q+1))
    {α : ℝ} (ha : 0 < α) (hb : α ≤ 1) :
    TopDerivativeHolder q α T.forward T.refCell := by
  have hw : ContinuousOn (iteratedFDerivWithin ℝ q T.forward G.neighborhood)
      G.neighborhood :=
    G.regular.continuousOn_iteratedFDerivWithin le_rfl G.neighborhood_open.uniqueDiffOn
  have hc : ContinuousOn (iteratedFDeriv ℝ q T.forward) G.neighborhood :=
    hw.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
      (f := T.forward) q G.neighborhood_open).symm
  apply HolderGerm.on_compact ha (Host.chart_ref_compact T) (hc.mono G.contains)
  intro x hx
  have h := L.regular.contDiffAt (L.neighborhood_open.mem_nhds (L.contains hx))
  exact (HigherHolder.extra (n := q) ha hb h).2

theorem smooth_subpower {Ω : TopologicalSpace.Opens (E d)}
    (R : SmoothAffineCoreRealization Ω) (q : ℕ) :
    SubpowerModulus (dilated R.toAffineCoreRealization.toFixedRealization q 1) := by
  have he : dilated R.toAffineCoreRealization.toFixedRealization q 1 =
      fullVolumeModulus R.toAffineCoreRealization.toFixedRealization q := by
    funext t
    simp only [dilated,one_mul]
  rw [he]
  apply fullVolumeModulus_subpower (q := q) R.toAffineCoreRealization.toFixedRealization
    (R.regular q)
  intro α ha hb i
  exact smooth_cell_holder (R.regular q i) (R.regular (q+1) i) ha hb.le

variable {Ω : TopologicalSpace.Opens (E (n+1))}

/-- The reservoir, affine realization and core precede q. The selected
join set can be empty at every order. Both the volume modulus and the
boundary presentation refer to this very realization. -/
theorem smooth_geometry_exact (hd : 2 ≤ n+1)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hreg : OneSidedSmoothBoundary Ω) :
    ∃ R : SmoothAffineCoreRealization Ω,
    ∃ I : Grid.InitialReservoir R.toAffineCoreRealization.toFixedRealization,
      I.support = R.core ∧ R.mesh.WholeMapAffine (I.subdivision.parent I.cell) ∧
      ∀ q : ℕ, ∃ P : BoundaryPresentation Ω q, ∃ J : P.MixedJoins q,
        P.realization.toRegularRealization.toFixedRealization =
          R.toAffineCoreRealization.toFixedRealization ∧
        J.selected = ∅ ∧ P.HolderBelowOne ∧ P.Holder 1 ∧
        Nonempty (BoundaryTraceRefinement P R.toAffineCoreRealization.toFixedRealization) ∧
        SubpowerModulus (dilated R.toAffineCoreRealization.toFixedRealization q 1) := by
  obtain ⟨A,hA⟩ := intrinsic_smooth_initialization hd hΩ hne hreg
  let F := A.realization.toRegularRealization.toFixedRealization
  obtain ⟨I,hI⟩ := Grid.initialReservoir_at (by omega : 0 < n+1) F A.core.host
  have ha : F.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
    rw [hI]
    exact A.core.affine
  let R : SmoothAffineCoreRealization Ω :=
    ⟨realizationWithCore F I ha,fun m i => (A.smooth i).forwardAtOrder m⟩
  refine ⟨R,I,rfl,ha,?_⟩
  intro q
  obtain ⟨P,hP,hR,hH⟩ := hA q
  obtain ⟨J,hJ⟩ := hR.2
  have he : P.realization.toRegularRealization.toFixedRealization =
      R.toAffineCoreRealization.toFixedRealization := by
    rw [hP] <;> rfl
  refine ⟨P,J,he,hJ,hR.1,hH,?_,smooth_subpower R q⟩
  rw [← he]
  exact ⟨traceIdentity P⟩

theorem smooth_geometry (hd : 2 ≤ n+1)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hreg : OneSidedSmoothBoundary Ω) :
    ∃ R : SmoothAffineCoreRealization Ω,
    ∃ I : Grid.InitialReservoir R.toAffineCoreRealization.toFixedRealization,
      I.support ⊆ R.core ∧ R.mesh.WholeMapAffine (I.subdivision.parent I.cell) ∧
      ∀ q : ℕ, 1 ≤ q → ∃ P : BoundaryPresentation Ω q, ∃ J : P.MixedJoins q,
        Nonempty (BoundaryTraceRefinement P R.toAffineCoreRealization.toFixedRealization) ∧
        SubpowerModulus (dilated R.toAffineCoreRealization.toFixedRealization q 1) := by
  obtain ⟨R,I,hI,ha,hq⟩ := smooth_geometry_exact hd hΩ hne hreg
  refine ⟨R,I,hI.subset,ha,?_⟩
  intro q _
  obtain ⟨P,J,_,_,_,_,ht,hw⟩ := hq q
  exact ⟨P,J,ht,hw⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
