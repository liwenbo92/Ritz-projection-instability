import RitzPk.Completion.Geometry.TransitionAddress
import RitzPk.Completion.Geometry.TransitionPatterns
import RitzPk.Completion.Core.PolynomialLevels

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open scoped Classical BigOperators

variable {d a b k : ℕ}

/-- A simplex centroid cannot lie on any proper relative supporting
face. The carrier may have arbitrary codimension. -/
theorem center_interior (K : Mesh d) (s : Finset (Point d)) (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Cell d)) := by
  let x := s.centroid ℝ id
  let P := convexHull ℝ (s : Cell d)
  have hx : x ∈ P := s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs)
  by_contra hn
  have hf : x ∈ intrinsicFrontier ℝ P := by
    refine ⟨⟨x,mem_affineSpan ℝ hx⟩,⟨subset_closure hx,?_⟩,rfl⟩
    intro hi
    exact hn ⟨⟨x,mem_affineSpan ℝ hx⟩,hi,rfl⟩
  obtain ⟨G,⟨_,hne,he⟩,hxG⟩ := exists_proper_supporting_face_of_mem_intrinsicFrontier
    (convex_convexHull ℝ (s : Cell d)) (s.finite_toSet.isCompact_convexHull ℝ).isClosed hf
  let t := s.filter (fun y => y ∈ G)
  have ht : (t : Cell d) = (s : Cell d) ∩ G := by ext y; simp [t]
  have hG : G = convexHull ℝ (t : Cell d) := by
    rw [ht]
    exact exposed_face_eq_convexHull_vertices s he
  have hxt : x ∈ convexHull ℝ (t : Cell d) := by rw [← hG]; exact hxG
  have htne : t.Nonempty := convexHull_nonempty_iff.mp ⟨x,hxt⟩
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hst := face_centroid_mem_other_face_implies_subset K hs (K.down_closed hs hts htne) hxt
  exact hne (hG.trans (congrArg (fun u : Finset (Point d) => convexHull ℝ (u : Cell d))
    (Finset.Subset.antisymm hts hst)))

/-- Even the lower-rank polytopes that enter the layer induction are
simplex faces of that layer's uniform grid. -/
theorem layer_vertices (P : Cell d) (hp : P ∈ layer d a b k) :
    ∃ s ∈ (standard d k).faces, convexHull ℝ (s : Cell d) = P := by
  obtain ⟨hne,_,⟨v,_,σ,rfl⟩,he⟩ := hp
  let V := basisCellVertices (basis v σ)
  let s := V.filter (fun x => x ∈ P)
  have hs : (s : Cell d) = (V : Cell d) ∩ P := by ext x; simp [s]
  have hV : (V : Cell d) = range (basis v σ) := coe_basisCellVertices _
  have hP : convexHull ℝ (s : Cell d) = P := by
    rw [hs]
    exact (exposed_face_eq_convexHull_vertices V (by rw [hV]; exact he)).symm
  have hsne : s.Nonempty := convexHull_nonempty_iff.mp (by rw [hP]; exact hne)
  exact ⟨s,(standard_mem _).mpr ⟨hsne,v,σ,by rw [hs,hV]; exact inter_subset_left⟩,hP⟩

def centerGrid (d : ℕ) : Finset (Point d) :=
  halfGrid d ∪ ((halfGrid d).powerset.filter Finset.Nonempty).image (fun s => s.centroid ℝ id)

theorem local_injective (v : Addr d k) : Function.Injective (localGridCoordinates v) := by
  intro x y h
  have ht := congrArg (fun t => chart v t) h
  change homothetyAffine (gridOrigin v) ((2^k : ℕ) : ℝ)⁻¹ (localGridCoordinates v x) =
    homothetyAffine (gridOrigin v) ((2^k : ℕ) : ℝ)⁻¹ (localGridCoordinates v y) at ht
  rwa [grid_reconstruction_at_base _ (count_pos k),grid_reconstruction_at_base _ (count_pos k)] at ht

theorem center_average {s : Finset (Point d)} (hs : s.Nonempty) :
    s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ x ∈ s, x := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [Finset.centroidWeights_apply,id_eq,Finset.smul_sum]

theorem local_center (v : Addr d k) {s : Finset (Point d)} (hs : s.Nonempty) :
    localGridCoordinates v (s.centroid ℝ id) =
      (s.image (localGridCoordinates v)).centroid ℝ id := by
  have hi := local_injective v
  rw [center_average hs,center_average (hs.image (localGridCoordinates v)),Finset.card_image_of_injective _ hi,
    Finset.sum_image (show Set.InjOn (localGridCoordinates v) (s : Cell d) from hi.injOn)]
  funext i
  simp only [localGridCoordinates,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  field_simp [hn] <;> ring

/-- One and the same center works simultaneously in every incident
leaf chart at the layer level. -/
theorem center_for_cell (P : Cell d) (hp : P ∈ layer d a b k) :
    ∃ z ∈ intrinsicInterior ℝ P, ∀ v : Addr d k, P ⊆ box v →
      localGridCoordinates v z ∈ centerGrid d := by
  obtain ⟨s,hs,rfl⟩ := layer_vertices _ hp
  have hn := (standard d k).nonempty_of_mem_faces hs
  refine ⟨_,center_interior _ _ hs,?_⟩
  intro v hv
  rw [local_center v hn]
  apply Finset.mem_union.mpr
  right
  refine Finset.mem_image.mpr ⟨s.image (localGridCoordinates v),Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hn.image _⟩,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact normalized_vertex v (Or.inl rfl) hs hx (hv (subset_convexHull ℝ _ hx))

/-- Every allowed vertex has rational coordinates. -/
theorem half_rational {x : Point d} (hx : x ∈ halfGrid d) (i : Fin d) :
    ∃ q : ℚ, x i = (q : ℝ) := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(u i : ℚ)/2,by simp [halfPoint]⟩

theorem rational_vertex {x : Point d} (hx : x ∈ centerGrid d) (i : Fin d) :
    ∃ q : ℚ, x i = (q : ℝ) := by
  rcases Finset.mem_union.mp hx with h | h
  · exact half_rational h i
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hpow,he⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hpow
  have hm : ∀ y : Point d, ∃ q : ℚ, y ∈ s → y i = (q : ℝ) := by
    intro y
    by_cases hy : y ∈ s
    · obtain ⟨q,hq⟩ := half_rational (hsub hy) i
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun h => (hy h).elim⟩
  choose f hf using hm
  refine ⟨(s.card : ℚ)⁻¹ * ∑ y ∈ s, f y,?_⟩
  rw [center_average he,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  push_cast
  exact congrArg (fun z : ℝ => (s.card : ℝ)⁻¹*z)
    (Finset.sum_congr rfl (fun y hy => hf y hy))

end RitzPk.Completion.Geometry.Transition
