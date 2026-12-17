import RitzPk.Completion.HighDim.PacketCanonicalRouting

/-!
# Actual network top cells, complete carriers and contacts

Every selected index is an actual full cell of the one ambient complex.
Finite open-closure purity proves that these selected full cells cover
the whole closed network carrier.  Connected interiors, nonemptiness,
thinness, disjointness and complete port contacts follow on those same
cells.  A positive-centroid face test transfers the constructed full
facet projections to the exact intersection predicate in MaterialGeometry.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open scoped Classical

namespace RoutedNetworkMesh
variable {d k : ℕ} {p : PacketParameters d k} {G : PacketGeometry p}
  {R : RoutedNetworks p G} (N : RoutedNetworkMesh p G R)

/-- Select whole ambient top cells that are actual faces of this network. -/
def selectedCells (a : Fin 3) : Finset (simplicialTopCells N.ambientComplex) := by
  letI : Fintype (simplicialTopCells N.ambientComplex) :=
    (simplicialTopCells_finite _ N.ambientFinite).fintype
  exact Finset.univ.filter (fun s => s.val ∈ (N.networkComplex a).faces)

@[simp] theorem mem_selectedCells (a : Fin 3) (i : simplicialTopCells N.ambientComplex) :
    i ∈ N.selectedCells a ↔ i.val ∈ (N.networkComplex a).faces := by
  simp only [selectedCells,Finset.mem_filter,Finset.mem_univ,true_and]

theorem selectedCell_subset_closure (a : Fin 3)
    {i : simplicialTopCells N.ambientComplex} (hi : i ∈ N.selectedCells a) :
    simplicialTopCellHull N.ambientComplex i ⊆ closure (R.region a : Set (E d)) := by
  rw [← N.network_space a]
  exact (N.networkComplex a).convexHull_subset_space ((N.mem_selectedCells a i).mp hi)

/-- Exact equality of the union of the selected closed top-cell hulls
with the original routed closure; no extra boundary pieces are lost. -/
theorem selectedCells_union (a : Fin 3) :
    (⋃ i ∈ N.selectedCells a, simplicialTopCellHull N.ambientComplex i)=
      closure (R.region a : Set (E d)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact N.selectedCell_subset_closure a hi hxi
  · intro x hx
    rw [← N.network_space a] at hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t,ht,hst,hcard⟩ := N.face_contained_full_cell a hs
    let i : simplicialTopCells N.ambientComplex := ⟨t,N.network_le a ht,hcard⟩
    exact mem_iUnion₂.mpr ⟨i,(N.mem_selectedCells a i).mpr ht,
      convexHull_mono (by exact_mod_cast hst) hxs⟩

theorem selectedCells_interior (a : Fin 3) :
    interior (⋃ i ∈ N.selectedCells a, simplicialTopCellHull N.ambientComplex i)=
      (R.region a : Set (E d)) := by
  rw [N.selectedCells_union a,N.region_regularOpen]

theorem selectedCells_nonempty (a : Fin 3) : (N.selectedCells a).Nonempty := by
  obtain ⟨x,hx⟩ := (R.connected a).1
  have hx' : x ∈ ⋃ i ∈ N.selectedCells a, simplicialTopCellHull N.ambientComplex i := by
    rw [N.selectedCells_union a]
    exact subset_closure hx
  obtain ⟨i,hi,_hxi⟩ := mem_iUnion₂.mp hx'
  exact ⟨i,hi⟩

theorem selectedCells_connected (a : Fin 3) :
    IsConnected (interior (⋃ i ∈ N.selectedCells a,
      simplicialTopCellHull N.ambientComplex i)) := by
  rw [N.selectedCells_interior a]
  exact R.connected a

theorem selectedCells_disjoint : Pairwise (fun a b =>
    Disjoint (N.selectedCells a) (N.selectedCells b)) := by
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro i hia hib
  have hne := N.ambientComplex.nonempty_of_mem_faces i.property.1
  obtain ⟨x,hx⟩ := hne
  have hxi : x ∈ simplicialTopCellHull N.ambientComplex i := subset_convexHull ℝ _ hx
  exact Set.disjoint_left.mp (R.projectedDisjoint hab)
    ⟨x,N.selectedCell_subset_closure a hia hxi,rfl⟩
    ⟨x,N.selectedCell_subset_closure b hib hxi,rfl⟩

theorem selectedCells_slab (a : Fin 3)
    {i : simplicialTopCells N.ambientComplex} (hi : i ∈ N.selectedCells a)
    {x : E d} (hx : x ∈ simplicialTopCellHull N.ambientComplex i) :
    |p.normalCoordinate x| < p.ratio*R.slabWidth/2 := by
  have h := R.slab a x (N.selectedCell_subset_closure a hi hx)
  have hpos : 0 < p.ratio*R.slabWidth := mul_pos p.ratio_pos R.slabWidth_pos
  linarith

theorem selectedCells_rootContacts (a : Fin 3) :
    (⋃ i ∈ N.selectedCells a, simplicialTopCellHull N.ambientComplex i) ∩
      frontier (G.parent : Set (E d))=
      ⋃ j : Fin 2, if rootNetwork j=a then p.port j else ∅ := by
  rw [N.selectedCells_union a]
  exact R.rootContacts a

theorem selectedCells_childContacts (a : Fin 3) (j : Fin p.childCount) :
    (⋃ i ∈ N.selectedCells a, simplicialTopCellHull N.ambientComplex i) ∩
      ((G.child j).apply '' frontier (G.parent : Set (E d)))=
      ⋃ b : Fin 2, if childNetwork (p.stage j) b=a then (G.child j).apply '' p.port b else ∅ := by
  rw [N.selectedCells_union a]
  exact R.childContacts a j

/-- An ambient face whose whole hull lies in a selected cell is itself
a face of that network.  The proof uses the actual common-face law. -/
theorem face_of_hull_subset_selected (a : Fin 3)
    {i : simplicialTopCells N.ambientComplex} (hi : i ∈ N.selectedCells a)
    {s : Finset (E d)} (hs : s ∈ N.ambientComplex.faces)
    (hsub : convexHull ℝ (s : Set (E d)) ⊆ simplicialTopCellHull N.ambientComplex i) :
    s ∈ (N.networkComplex a).faces := by
  have hsne := N.ambientComplex.nonempty_of_mem_faces hs
  have hsi : s ⊆ i.val := face_centroid_mem_other_face_implies_subset
    N.ambientComplex hs i.property.1 (hsub (s.centroid_mem_convexHull hsne))
  exact (N.networkComplex a).down_closed ((N.mem_selectedCells a i).mp hi) hsi hsne

/-- Constructed full projections of actual network facets imply the
precise full-intersection projection demanded by MaterialGeometry. -/
theorem selectedCells_fullProjection
    (hfacets : ∀ a s, s ∈ (N.networkComplex a).faces → s.card=d →
      (interior (p.tangentialProjection '' convexHull ℝ (s : Set (E d)))).Nonempty) :
    ∀ a, ∀ i ∈ N.selectedCells a, ∀ j ∈ N.selectedCells a,
      (∃ s ∈ N.ambientComplex.faces, s.card=d ∧
        convexHull ℝ (s : Set (E d)) ⊆
          simplicialTopCellHull N.ambientComplex i ∩ simplicialTopCellHull N.ambientComplex j) →
      (interior (p.tangentialProjection ''
        (simplicialTopCellHull N.ambientComplex i ∩
          simplicialTopCellHull N.ambientComplex j))).Nonempty := by
  intro a i hi j _hj hface
  obtain ⟨s,hs,hcard,hsub⟩ := hface
  have hsN := N.face_of_hull_subset_selected a hi hs (fun _ hx => (hsub hx).1)
  exact (hfacets a s hsN hcard).mono (interior_mono (Set.image_mono hsub))

end RoutedNetworkMesh
end RitzPk.Completion.HighDim
