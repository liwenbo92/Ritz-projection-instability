import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.HostOpenGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The actual connected open core of an original cell. We only need
its explicit chart parametrization, not an identification of arbitrary
physical interiors with reference interiors. -/
def referenceCore (R : FixedRealization Ω) (i : Fin R.mesh.n) : Set (E d) :=
  (R.mesh.T i).forward '' interior (R.mesh.T i).refCell

theorem referenceCore_nonempty (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    (referenceCore R i).Nonempty := by
  have href : (interior (R.mesh.T i).refCell).Nonempty := by
    rw [← FixedChart.referenceBasis_hull]
    exact affineBasisHull_interior_nonempty (FixedChart.referenceBasis R.mesh i)
  exact href.image _

theorem referenceCore_subset (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    referenceCore R i ⊆ (Ω : Set (E d)) := by
  rintro y ⟨x,hx,rfl⟩
  exact R.mesh.interiorsFit i
    (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted i hx)

theorem referenceCore_preconnected (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    IsPreconnected (referenceCore R i) := by
  have hconvex : Convex ℝ (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  exact hconvex.interior.isPreconnected.image _
    ((R.mesh.T i).forwardCont.mono interior_subset)

theorem referenceCore_closure (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    closure (referenceCore R i) = (R.mesh.T i).cell := by
  have href : closure (interior (R.mesh.T i).refCell) = (R.mesh.T i).refCell := by
    apply Subset.antisymm
    · exact (closure_mono interior_subset).trans_eq
        (Host.chart_ref_compact (R.mesh.T i)).isClosed.closure_eq
    · rw [← FixedChart.referenceBasis_hull]
      exact affineBasisHull_subset_closure_interior (FixedChart.referenceBasis R.mesh i)
  rw [referenceCore,← Host.image_closure (R.mesh.T i) href.le,href,
    FixedChart.forward_image]

/-- Exact preservation of the frontier forbids an interior point from
being sent to that frontier, independently of displacement estimates. -/
theorem image_interior_avoids_frontier (F : E d ≃ₜ E d)
    (hfront : F '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)))
    {x : E d} (hx : x ∈ (Ω : Set (E d))) :
    F x ∉ frontier (Ω : Set (E d)) := by
  intro hFx
  have hmem : F x ∈ F '' frontier (Ω : Set (E d)) := by
    rw [hfront]
    exact hFx
  obtain ⟨y,hy,he⟩ := hmem
  have hyx : y=x := F.injective he
  subst y
  rw [Ω.isOpen.frontier_eq] at hy
  exact hy.2 hx

/-- One point on the correct side fixes the side for the complete
connected reference core. This does not count path/face crossings. -/
theorem image_referenceCore_subset (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (F : E d ≃ₜ E d)
    (hfront : F '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)))
    (anchor : E d) (ha : anchor ∈ referenceCore R i)
    (hFa : F anchor ∈ (Ω : Set (E d))) :
    F '' referenceCore R i ⊆ (Ω : Set (E d)) := by
  have hconnected : IsPreconnected (F '' referenceCore R i) :=
    (referenceCore_preconnected R i).image F F.continuous.continuousOn
  have havoid : ∀ z ∈ F '' referenceCore R i,
      z ∉ frontier (Ω : Set (E d)) := by
    rintro z ⟨x,hx,rfl⟩
    exact image_interior_avoids_frontier F hfront (referenceCore_subset R i hx)
  have hcover : F '' referenceCore R i ⊆
      (Ω : Set (E d)) ∪ (closure (Ω : Set (E d)))ᶜ := by
    intro z hz
    by_cases hzΩ : z ∈ (Ω : Set (E d))
    · exact Or.inl hzΩ
    · right
      intro hzcl
      apply havoid z hz
      rw [Ω.isOpen.frontier_eq]
      exact ⟨hzcl,hzΩ⟩
  have hdisjoint : Disjoint (Ω : Set (E d)) (closure (Ω : Set (E d)))ᶜ :=
    disjoint_left.mpr (fun z hz hzc => hzc (subset_closure hz))
  rcases hconnected.subset_or_subset Ω.isOpen isClosed_closure.isOpen_compl
      hdisjoint hcover with h | h
  · exact h
  · exact False.elim ((h (mem_image_of_mem F ha)) (subset_closure hFa))

/-- Correct side labels for the finitely many actual cores imply the
correct image for every point of the original open set, including its
internal mesh skeleton. -/
theorem image_domain_subset_of_core_anchors (R : FixedRealization Ω)
    (F : E d ≃ₜ E d)
    (hfront : F '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)))
    (anchor : Fin R.mesh.n → E d)
    (ha : ∀ i, anchor i ∈ referenceCore R i)
    (hFa : ∀ i, F (anchor i) ∈ (Ω : Set (E d))) :
    F '' (Ω : Set (E d)) ⊆ (Ω : Set (E d)) := by
  rintro y ⟨x,hx,rfl⟩
  have hxcl : x ∈ closure (Ω : Set (E d)) := subset_closure hx
  rw [R.mesh.cover] at hxcl
  obtain ⟨i,hxi⟩ := mem_iUnion.mp hxcl
  have himage : F '' (R.mesh.T i).cell ⊆ closure (Ω : Set (E d)) := by
    rw [← referenceCore_closure R i,F.image_closure]
    exact closure_mono (image_referenceCore_subset R i F hfront
      (anchor i) (ha i) (hFa i))
  have hFxcl := himage (mem_image_of_mem F hxi)
  by_contra hFxΩ
  apply image_interior_avoids_frontier F hfront hx
  rw [Ω.isOpen.frontier_eq]
  exact ⟨hFxcl,hFxΩ⟩

/-- A single radius for the original finite realization precedes the
ambient map. Both inclusions are proved; boundary-set equality by itself
is not used as a substitute for the domain identity. -/
theorem exists_boundary_side_radius (R : FixedRealization Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : E d ≃ₜ E d,
      (∀ x, dist (F x) x < r) →
      F '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) →
      F '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
  classical
  choose anchor ha using fun i : Fin R.mesh.n => referenceCore_nonempty R i
  have hanchor : ∀ i, anchor i ∈ (Ω : Set (E d)) :=
    fun i => referenceCore_subset R i (ha i)
  have hballs : ∀ i : Fin R.mesh.n,
      ∃ r : ℝ, 0 < r ∧ ball (anchor i) r ⊆ (Ω : Set (E d)) :=
    fun i => Metric.isOpen_iff.mp Ω.isOpen (anchor i) (hanchor i)
  choose radius hr hball using hballs
  have hfin : (Finset.univ : Finset (Fin R.mesh.n)).Nonempty :=
    ⟨⟨0,R.mesh.nPos⟩,Finset.mem_univ _⟩
  let r := Finset.univ.inf' hfin radius
  have hrpos : 0 < r :=
    (Finset.lt_inf'_iff hfin (f := radius)).mpr (fun i _ => hr i)
  have hrle (i : Fin R.mesh.n) : r ≤ radius i :=
    Finset.inf'_le radius (Finset.mem_univ i)
  refine ⟨r,hrpos,?_⟩
  intro F hclose hfront
  have hforward : F '' (Ω : Set (E d)) ⊆ (Ω : Set (E d)) := by
    apply image_domain_subset_of_core_anchors R F hfront anchor ha
    intro i
    exact hball i ((hclose (anchor i)).trans_le (hrle i))
  have hfrontInv : F.symm '' frontier (Ω : Set (E d)) =
      frontier (Ω : Set (E d)) := by
    calc
      F.symm '' frontier (Ω : Set (E d)) =
          F.symm '' (F '' frontier (Ω : Set (E d))) :=
        congrArg (fun S => F.symm '' S) hfront.symm
      _ = frontier (Ω : Set (E d)) := by
        rw [Set.image_image]
        simp only [Homeomorph.symm_apply_apply,Set.image_id']
  have hbackward : F.symm '' (Ω : Set (E d)) ⊆ (Ω : Set (E d)) := by
    apply image_domain_subset_of_core_anchors R F.symm hfrontInv anchor ha
    intro i
    have h := hclose (F.symm (anchor i))
    rw [F.apply_symm_apply,dist_comm] at h
    exact hball i (h.trans_le (hrle i))
  apply Subset.antisymm hforward
  intro y hy
  exact ⟨F.symm y,hbackward (mem_image_of_mem F.symm hy),F.apply_symm_apply y⟩

end RitzPk.Completion.Geometry.PieceNormal
