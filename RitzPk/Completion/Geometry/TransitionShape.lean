import RitzPk.Completion.Geometry.TransitionCenters
import RitzMain.Geometry.PhysicalSimilarityInradius
import RitzMain.Geometry.FiniteComplexPhysicalShape

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement Set Metric
open RitzMain.Analysis.ScaleSelection
open scoped Classical

variable {d a b k : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The norm change is made once. The physical norm may in particular
be Euclidean while the reference cube is modeled by a Pi space. -/
def carrier (e : Point d ≃L[ℝ] F) (s : Finset (Point d)) : Set F :=
  e '' convexHull ℝ (s : Cell d)

theorem carrier_bounded (e : Point d ≃L[ℝ] F) (s : Finset (Point d)) :
    Bornology.IsBounded (carrier e s) :=
  ((s.finite_toSet.isCompact_convexHull ℝ).image e.continuous).isBounded

theorem carrier_nonempty (e : Point d ≃L[ℝ] F) {s : Finset (Point d)} (hs : s.Nonempty) :
    (carrier e s).Nonempty :=
  (show (convexHull ℝ (s : Cell d)).Nonempty from convexHull_nonempty_iff.mpr hs).image e

/-- Inverse normalization on the actual finite vertex image. -/
theorem reconstruct (v : Addr d k) (s : Finset (Point d)) :
    chart v '' convexHull ℝ ((s.image (localGridCoordinates v)) : Cell d) =
      convexHull ℝ (s : Cell d) := by
  rw [(chart v).image_convexHull,Finset.coe_image,Set.image_image]
  have he : (fun x => chart v (localGridCoordinates v x)) = id :=
    funext (fun x => grid_reconstruction_at_base _ (count_pos k) v x)
  rw [he,Set.image_id]

theorem carrier_chart (e : Point d ≃L[ℝ] F) (v : Addr d k) (s : Finset (Point d)) :
    carrier e s =
      (fun y => e (gridOrigin v) + dyadic k • y) ''
        carrier e (s.image (localGridCoordinates v)) := by
  unfold carrier
  rw [← reconstruct v s,Set.image_image,Set.image_image]
  have he (x : Point d) : e (chart v x) = e (gridOrigin v) + dyadic k • e x := by
    change e (gridOrigin v + (scale k)⁻¹ • x) = _
    rw [inv_scale,map_add,map_smul]
  simp only [he]

theorem carrier_interior (e : Point d ≃L[ℝ] F) {K : Mesh d}
    {s : Finset (Point d)} (hs : s ∈ K.faces) (hc : s.card = d+1) :
    (interior (carrier e s)).Nonempty := by
  have hr : d+1 = Module.finrank ℝ (Point d) + 1 := by
    simpa only [Fintype.card_fin] using (chainBasis (Equiv.refl (Fin d))).card_eq_finrank_add_one
  have hc' : Fintype.card s = Module.finrank ℝ (Point d) + 1 := by
    simpa only [Fintype.card_coe] using hc.trans hr
  have htop := (K.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hc'
  have he : range ((↑) : s → Point d) = (s : Cell d) := by ext x; simp
  rw [he] at htop
  obtain ⟨x,hx⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
  have hopen : IsOpen (e '' interior (convexHull ℝ (s : Cell d))) :=
    e.toHomeomorph.isOpenMap _ isOpen_interior
  exact ⟨e x,interior_maximal (image_mono interior_subset) hopen (mem_image_of_mem e hx)⟩

variable [Nontrivial F]

/-- A finite catalogue bounds the positive inradii from below without
computing which subsets of its vertices are full or independent.
Singular candidate sets have no effect on the cancellation step. -/
theorem template_bound (e : Point d ≃L[ℝ] F) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : Finset (Point d), t ⊆ centerGrid d →
      0 < physicalInradius (carrier e t) →
      M⁻¹ ≤ physicalInradius (carrier e t) ∧ diam (carrier e t) ≤ M := by
  let f := fun t : Finset (Point d) =>
    max (physicalInradius (carrier e t))⁻¹ (diam (carrier e t))
  obtain ⟨B,hB⟩ := ((centerGrid d).powerset.finite_toSet.image f).bddAbove
  refine ⟨|B|+1,by positivity,?_⟩
  intro t ht hp
  have h : f t ≤ B := hB ⟨t,Finset.mem_powerset.mpr ht,rfl⟩
  have hr : f t ≤ |B|+1 := h.trans (by linarith [le_abs_self B])
  have hu : (physicalInradius (carrier e t))⁻¹ ≤ |B|+1 := (le_max_left _ _).trans hr
  have hl := one_div_le_one_div_of_le (inv_pos.mpr hp) hu
  refine ⟨?_,(le_max_right _ _).trans hr⟩
  simpa only [one_div,inv_inv] using hl

/-- Bounds for an arbitrary actual full face with these local vertices.
The constants depend only on dimension and the fixed linear frame. -/
theorem full_face_estimates (e : Point d ≃L[ℝ] F) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K : Mesh d) (s : Finset (Point d)),
      s ∈ K.faces → s.card = d+1 → ∀ k (v : Addr d k),
      s.image (localGridCoordinates v) ⊆ centerGrid d →
      dyadic k * M⁻¹ ≤ physicalInradius (carrier e s) ∧
      dyadic k * M⁻¹ ≤ diam (carrier e s) ∧
      diam (carrier e s) ≤ dyadic k * M ∧
      diam (carrier e s) / physicalInradius (carrier e s) ≤ M^2 := by
  obtain ⟨M,hM,hbound⟩ := template_bound e
  refine ⟨M,hM,?_⟩
  intro K s hs hc k v hsub
  let t := s.image (localGridCoordinates v)
  have hn := carrier_nonempty e (K.nonempty_of_mem_faces hs)
  have hb := carrier_bounded e s
  have hp := physicalInradius_pos_of_nonempty_interior hb (carrier_interior e hs hc)
  have ht : (carrier e t).Nonempty :=
    carrier_nonempty e ((K.nonempty_of_mem_faces hs).image _)
  have hscale : physicalInradius (carrier e s) = dyadic k * physicalInradius (carrier e t) := by
    rw [carrier_chart e v s]
    exact physicalInradius_similarity ht (carrier_bounded e t) _ _ (dyadic_pos k)
  have hd : diam (carrier e s) = dyadic k * diam (carrier e t) := by
    rw [carrier_chart e v s]
    exact diam_similarity _ _ _ (dyadic_pos k)
  have hpos : 0 < physicalInradius (carrier e t) := by
    apply (mul_lt_mul_iff_right₀ (dyadic_pos k)).mp
    rw [mul_zero,← hscale]
    exact hp
  obtain ⟨hr,hu⟩ := hbound t hsub hpos
  have hrl : dyadic k * M⁻¹ ≤ physicalInradius (carrier e s) :=
    (mul_le_mul_of_nonneg_left hr (dyadic_pos k).le).trans hscale.symm.le
  have hdu : diam (carrier e s) ≤ dyadic k * M :=
    hd.le.trans (mul_le_mul_of_nonneg_left hu (dyadic_pos k).le)
  refine ⟨hrl,?_,hdu,?_⟩
  · linarith only [physicalInradius_le_half_diam hn hb,hp,hrl]
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ dyadic k * M := hdu
      _ = M^2 * (dyadic k * M⁻¹) := by field_simp [hM.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrl (sq_nonneg M)

def UsesCenters (a b : ℕ) (K : Mesh d) : Prop :=
  ∀ s ∈ K.faces, s.card = d+1 → ∃ k, a ≤ k ∧ k ≤ b ∧
    ∃ v : Addr d k, s.image (localGridCoordinates v) ⊆ centerGrid d

theorem uniform_transition_bounds (e : Point d ≃L[ℝ] F) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b (K : Mesh d), UsesCenters a b K →
      ∀ s ∈ K.faces, s.card = d+1 →
        dyadic b * M⁻¹ ≤ physicalInradius (carrier e s) ∧
        dyadic b * M⁻¹ ≤ diam (carrier e s) ∧
        diam (carrier e s) ≤ dyadic a * M ∧
        diam (carrier e s) / physicalInradius (carrier e s) ≤ M^2 := by
  obtain ⟨M,hM,hh⟩ := full_face_estimates e
  refine ⟨M,hM,?_⟩
  intro a b K hK s hs hc
  obtain ⟨k,ha,hb,v,hv⟩ := hK s hs hc
  obtain ⟨hr,hl,hu,hq⟩ := hh K s hs hc k v hv
  have h := mul_le_mul_of_nonneg_right (dyadic_le_of_le hb) (inv_pos.mpr hM).le
  exact ⟨h.trans hr,h.trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (dyadic_le_of_le ha) hM.le),hq⟩

/-- This local invariant is independent of the parent selected for
a mesh simplex. Integer grid vertices, half-step vertices and ordinary
centroids are the only allowed sources. -/
def Generated (k : ℕ) (x : Point d) : Prop :=
  (∃ s ∈ (standard d k).faces, x ∈ s) ∨
  (∃ s ∈ (standard d (k+1)).faces, x ∈ s) ∨
  (∃ s ∈ (standard d k).faces, x = s.centroid ℝ id)

theorem prescribed_generated {s : Finset (Point d)}
    (hs : s ∈ (insideGrid d a b k).faces ∨ s ∈ (outsideGrid d a b k).faces)
    {x : Point d} (hx : x ∈ s) : Generated k x := by
  rcases hs with h | h
  · exact Or.inl ⟨s,h.1,hx⟩
  · exact Or.inr (Or.inl ⟨s,h.1,hx⟩)

theorem generated_center (P : Cell d) (hp : P ∈ layer d a b k) :
    ∃ x ∈ intrinsicInterior ℝ P, Generated k x := by
  obtain ⟨s,hs,rfl⟩ := layer_vertices P hp
  exact ⟨s.centroid ℝ id,center_interior _ _ hs,Or.inr (Or.inr ⟨s,hs,rfl⟩)⟩

theorem generated_local {x : Point d} (hg : Generated k x) (v : Addr d k)
    (hx : x ∈ box v) : localGridCoordinates v x ∈ centerGrid d := by
  rcases hg with ⟨s,hs,h⟩ | ⟨s,hs,h⟩ | ⟨s,hs,rfl⟩
  · exact Finset.mem_union.mpr (Or.inl (normalized_vertex v (Or.inl rfl) hs h hx))
  · exact Finset.mem_union.mpr (Or.inl (normalized_vertex v (Or.inr rfl) hs h hx))
  · obtain ⟨σ,hσ⟩ := cell_cover hx
    let t := basisCellVertices (basis v σ)
    have ht : (t : Cell d) = range (basis v σ) := coe_basisCellVertices _
    have ht' : t ∈ (standard d k).faces :=
      (standard_mem _).mpr ⟨basisCellVertices_nonempty _,v,σ,ht.subset⟩
    have hst : s ⊆ t := Collar.face_centroid_mem_other_face_implies_subset (standard d k)
      hs ht' (by rw [ht];exact hσ)
    have hn := (standard d k).nonempty_of_mem_faces hs
    rw [local_center v hn]
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨s.image (localGridCoordinates v),Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ?_,hn.image _⟩,rfl⟩))
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    have hut : u ∈ range (basis v σ) := ht.subset (hst hu)
    exact normalized_vertex v (Or.inl rfl) hs hu (cell_subset v σ (subset_convexHull ℝ _ hut))

theorem assembled_usesCenters {A : ℕ → Mesh d} (hA : ∀ n, Fills a b n (A n))
    (hgen : ∀ k ∈ Icc a b, ∀ s ∈ (A k).faces, ∀ x ∈ s, Generated k x) :
    UsesCenters a b (assembled hA) := by
  rintro s ⟨k,hk,hs⟩ _
  obtain ⟨P,hP,hsp⟩ := (hA k).sub s hs
  obtain ⟨_,⟨v,hv,σ,rfl⟩,hp⟩ := Collar.polytopalFaceClosure_subset_original hP
  refine ⟨k,hv.lo,hv.hi,v,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact generated_local (hgen k hk s hs x hx) v (cell_subset v σ (hp (hsp hx)))

end RitzPk.Completion.Geometry.Transition
