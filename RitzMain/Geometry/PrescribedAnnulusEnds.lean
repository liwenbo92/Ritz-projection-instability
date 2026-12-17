import RitzMain.Geometry.ExposedComplexGluing
import RitzMain.Geometry.AnnulusFaceComplex

/-!
Actual merging of two prescribed end complexes on distinct radial frontiers.

The geometric complex is built directly from the union of its two face sets.
Disjointness of the underlying spaces proves the cross-simplex condition.
For radial ends, disjointness follows from the ordinary Minkowski gauge and
the proved uniqueness of positive radial frontier representations.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Direct binary union of the actual face sets. The disjoint-space
hypothesis derives geometric compatibility; it is not a merge oracle. -/
def disjointUnionComplex (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) : _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := K.faces ∪ L.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · intro s hs
    rcases hs with hs | hs
    · exact ⟨K.nonempty_of_mem_faces hs,
        fun _ hts htne => Or.inl (K.down_closed hs hts htne)⟩
    · exact ⟨L.nonempty_of_mem_faces hs,
        fun _ hts htne => Or.inr (L.down_closed hs hts htne)⟩
  · intro s hs
    rcases hs with hs | hs
    · exact K.indep hs
    · exact L.indep hs
  · intro s t hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact K.inter_subset_convexHull hs ht
    · rintro x ⟨hxs, hxt⟩
      exact False.elim (Set.disjoint_left.mp hdisjoint
        (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs hxs)
        (_root_.Geometry.SimplicialComplex.convexHull_subset_space ht hxt))
    · rintro x ⟨hxs, hxt⟩
      exact False.elim (Set.disjoint_left.mp hdisjoint
        (_root_.Geometry.SimplicialComplex.convexHull_subset_space ht hxt)
        (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs hxs))
    · exact L.inter_subset_convexHull hs ht

theorem disjointUnionComplex_mem_faces (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) (s : Finset E) :
    s ∈ (disjointUnionComplex K L hdisjoint).faces ↔ s ∈ K.faces ∨ s ∈ L.faces := Iff.rfl

theorem disjointUnionComplex_space (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) :
    (disjointUnionComplex K L hdisjoint).space = K.space ∪ L.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases hs with hs | hs
    · exact Or.inl (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩)
    · exact Or.inr (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩)
  · intro hx
    rcases hx with hx | hx
    · obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, Or.inl hs, hxs⟩
    · obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, Or.inr hs, hxs⟩

theorem disjointUnionComplex_finite_faces (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (disjointUnionComplex K L hdisjoint).faces.Finite := hK.union hL

theorem le_disjointUnionComplex_left (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) : K ≤ disjointUnionComplex K L hdisjoint :=
  fun _ hs => Or.inl hs

theorem le_disjointUnionComplex_right (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) : L ≤ disjointUnionComplex K L hdisjoint :=
  fun _ hs => Or.inr hs

theorem disjointUnionComplex_restrict_left (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) :
    restrictComplex (disjointUnionComplex K L hdisjoint) K.space = K := by
  ext s
  constructor
  · rintro ⟨hsK | hsL, hsSpace⟩
    · exact hsK
    · obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces hsL
      exact False.elim (Set.disjoint_left.mp hdisjoint (hsSpace hx) (L.subset_space hsL hx))
  · intro hs
    exact ⟨Or.inl hs, K.subset_space hs⟩

theorem disjointUnionComplex_restrict_right (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hdisjoint : Disjoint K.space L.space) :
    restrictComplex (disjointUnionComplex K L hdisjoint) L.space = L := by
  ext s
  constructor
  · rintro ⟨hsK | hsL, hsSpace⟩
    · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hsK
      exact False.elim (Set.disjoint_left.mp hdisjoint (K.subset_space hsK hx) (hsSpace hx))
    · exact hsL
  · intro hs
    exact ⟨Or.inr hs, L.subset_space hs⟩

theorem disjoint_scaled_frontiers {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Disjoint (a • frontier P) (b • frontier P) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, hax⟩ ⟨y, hy, hby⟩
  have heq := frontier_radial_unique hP h0 hx hy ha (ha.trans hab) (hax.trans hby.symm)
  exact hab.ne heq.1

theorem disjoint_scaled_convexHull_frontiers (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Disjoint (a • frontier (convexHull ℝ (V : Set E)))
      (b • frontier (convexHull ℝ (V : Set E))) :=
  disjoint_scaled_frontiers (convex_convexHull ℝ _) h0 ha hab

section AnnulusEnds

variable (V : Finset E) (a b : ℝ)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (ha : 0 < a) (hab : a < b)
    (Ka Kb : _root_.Geometry.SimplicialComplex ℝ E)
    (hspacea : Ka.space = a • frontier (convexHull ℝ (V : Set E)))
    (hspaceb : Kb.space = b • frontier (convexHull ℝ (V : Set E)))

include h0 ha hab hspacea hspaceb in
theorem prescribedAnnulusEnds_disjoint : Disjoint Ka.space Kb.space := by
  rw [hspacea, hspaceb]
  exact disjoint_scaled_convexHull_frontiers V h0 ha hab

def prescribedAnnulusEndComplex : _root_.Geometry.SimplicialComplex ℝ E :=
  disjointUnionComplex Ka Kb
    (prescribedAnnulusEnds_disjoint V a b h0 ha hab Ka Kb hspacea hspaceb)

theorem prescribedAnnulusEndComplex_mem_faces (s : Finset E) :
    s ∈ (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb).faces ↔
      s ∈ Ka.faces ∨ s ∈ Kb.faces := Iff.rfl

theorem prescribedAnnulusEndComplex_finite_faces (hKa : Ka.faces.Finite) (hKb : Kb.faces.Finite) :
    (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb).faces.Finite :=
  disjointUnionComplex_finite_faces _ _ _ hKa hKb

theorem prescribedAnnulusEndComplex_restrict_inner :
    restrictComplex (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb)
      (a • frontier (convexHull ℝ (V : Set E))) = Ka := by
  calc
    _ = restrictComplex
        (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb) Ka.space :=
      congrArg (restrictComplex _) hspacea.symm
    _ = Ka := disjointUnionComplex_restrict_left Ka Kb _

theorem prescribedAnnulusEndComplex_restrict_outer :
    restrictComplex (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb)
      (b • frontier (convexHull ℝ (V : Set E))) = Kb := by
  calc
    _ = restrictComplex
        (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb) Kb.space :=
      congrArg (restrictComplex _) hspaceb.symm
    _ = Kb := disjointUnionComplex_restrict_right Ka Kb _

theorem prescribedAnnulusEndComplex_space :
    (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb).space =
      annulusEndRegion V a b := by
  change (disjointUnionComplex Ka Kb _).space = annulusEndRegion V a b
  rw [disjointUnionComplex_space, hspacea, hspaceb]
  rfl

/-- Original end-simplex subordination is carried into the actual annulus
end-cell family. No compatible merger or per-cell subdivision is assumed. -/
theorem prescribedAnnulusEndComplex_faces_subordinate
    (hsuba : ∀ s ∈ Ka.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ a • G)
    (hsubb : ∀ s ∈ Kb.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ b • G) :
    ∀ s ∈ (prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb).faces,
      ∃ Q ∈ annulusEndCells V a b, (s : Set E) ⊆ Q := by
  intro s hs
  rcases hs with hs | hs
  · obtain ⟨G, hG, hsG⟩ := hsuba s hs
    exact ⟨a • G, annulusEndCells_inner_end_mem V h0 hab.le hG, hsG⟩
  · obtain ⟨G, hG, hsG⟩ := hsubb s hs
    exact ⟨b • G, annulusEndCells_outer_end_mem V h0 hab.le hG, hsG⟩

end AnnulusEnds

end RitzMain.Geometry.Collar
