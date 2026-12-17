import RitzPk.Completion.Public.StaircaseLabels
import RitzPk.Completion.Public.StaircaseProjection
import RitzPk.Completion.Public.StaircaseBottom

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement Set
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ}
  {u : E d → ℝ} {L : ℝ≥0}
  {F G : SurfaceFacet (P := P) Q m} {p : F.Idx} {q : G.Idx} {j l : Fin (2^m)}
  {b c : AffineBasis (Fin (d+1)) ℝ (E d)} {X Y : Tile d}

private theorem test_sign (X : Tile d) (A : E d →ᵃ[ℝ] ℝ) (S : Set ℝ)
    (hs : Convex ℝ S) (h : ∀ i, A (X.basis i) ∈ S) : MapsTo A X.T.refCell S := by
  have he : A '' X.T.refCell ⊆ S := by
    rw [← X.hull,A.image_convexHull]
    apply convexHull_min _ hs
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact h i
  exact fun _ hx => he (mem_image_of_mem _ hx)

/-- The minimum face of a compatible test misses each strictly
separated source vertex. This avoids any generic-position assumption. -/
theorem Models.missing (h : F.Models u j p b X) (g : G.Models u l q c Y)
    (H : P.ShortHeight u L) {x y : E d} (hx : x ∈ X.T.refCell) (hy : y ∈ Y.T.refCell)
    (he : X.T.forward x = Y.T.forward y) (i : Fin (d+1))
    (hi : ¬ ∃ k, F.rankLabel p i = G.rankLabel q k ∧ F.levelLabel p j i = G.levelLabel q l k) :
    X.basis.coord i x = 0 := by
  obtain ⟨f,a,hf,hi',hg⟩ := Staircase.separator (F.labels_ordered p j) (G.labels_ordered q l) i hi
  let A := F.test p b j f a
  let B := G.test q c l f a
  have hA : MapsTo A X.T.refCell (Ici 0) := by
    apply test_sign X A _ (convex_Ici _)
    intro k
    change 0 ≤ F.test p b j f a (X.basis k)
    rw [h.basis,test_vertex]
    exact hf k
  have hB : MapsTo B Y.T.refCell (Iic 0) := by
    apply test_sign Y B _ (convex_Iic _)
    intro k
    change G.test q c l f a (Y.basis k) ≤ 0
    rw [g.basis,test_vertex]
    exact hg k
  have hv : A x = 0 := le_antisymm ((h.test_agree g H hx hy he f a).le.trans (hB hy)) (hA hx)
  obtain ⟨s,hs⟩ := X.face_of_min A 0 (fun _ hz => hA hz)
  have htx : X.T.forward x ∈ X.face s := by
    rw [hs]
    exact ⟨x,⟨hx,hv⟩,rfl⟩
  obtain ⟨w,hw,hwx⟩ := htx
  have hew := X.inj (X.ref_sub s hw) hx hwx
  subst w
  apply coord_eq_zero_on_vertex_face X.basis (s : Set (Fin (d+1))) hw
  intro his
  have hi₀ : X.basis i ∈ X.ref s := subset_convexHull ℝ _ (mem_image_of_mem _ his)
  have hm : X.T.forward (X.basis i) ∈ X.face s := mem_image_of_mem _ hi₀
  rw [hs] at hm
  obtain ⟨v,⟨hv₁,hv₂⟩,hev⟩ := hm
  have he' := X.inj hv₁ (X.ref_sub s hi₀) hev
  rw [he'] at hv₂
  change F.test p b j f a (X.basis i) = 0 at hv₂
  rw [h.basis,test_vertex] at hv₂
  exact hi'.ne' hv₂

theorem Models.meets (h : F.Models u j p b X) (g : G.Models u l q c Y)
    (H : P.ShortHeight u L) : X.Meets Y := by
  let S := Finset.univ.filter (fun i => ∃ k, F.rankLabel p i = G.rankLabel q k ∧
      F.levelLabel p j i = G.levelLabel q l k)
  have sub : X.T.cell ∩ Y.T.cell ⊆ X.face S := by
    rintro w ⟨hw,hv⟩
    have hx := X.T.mapsInverse hw
    have hy := Y.T.mapsInverse hv
    refine ⟨X.T.inverse w,?_,X.T.rightInverse hw⟩
    apply (mem_vertex_face_iff X.basis (S : Set (Fin (d+1))) _).mpr
    refine ⟨by rw [X.hull]; exact hx,?_⟩
    intro i hi
    exact h.missing g H hx hy ((X.T.rightInverse hw).trans (Y.T.rightInverse hv).symm)
      i (fun hk => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  have hv (i : Fin (d+1)) (hi : i ∈ S) :
      ∃ k, X.T.forward (X.basis i) = Y.T.forward (Y.basis k) := by
    obtain ⟨k,hr,ht⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨k,h.same_vertex g hr ht⟩
  let r : Fin (d+1) → Fin (d+1) := fun i => if hi : i ∈ S then (hv i hi).choose else 0
  let A := nodal X.basis (fun i => Y.basis (r i))
  have hA (i : Fin (d+1)) (hi : i ∈ S) :
      ∃ k, A (X.basis i) = Y.basis k ∧ X.T.forward (X.basis i) = Y.T.forward (Y.basis k) := by
    refine ⟨r i,nodal_vertex _ _ _,?_⟩
    unfold r
    rw [dif_pos hi]
    exact (hv i hi).choose_spec
  obtain ⟨t,ht⟩ := Tile.link_of_projection X Y S A
    (fun i hi => (hA i hi).imp (fun _ h' => h'.1)) (h.match_forward g H S A hA)
  refine ⟨S,t,Subset.antisymm sub (subset_inter (X.face_sub S) ?_),ht⟩
  rw [ht.1.eq]
  exact Y.face_sub t

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
