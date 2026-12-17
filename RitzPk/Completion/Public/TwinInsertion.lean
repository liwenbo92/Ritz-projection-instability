import RitzPk.Completion.Public.TwinTransfer

/-! Exact closed-cell identity for the selected physical packet on
a translated active simplex. Its wrapper is certified simultaneously. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

variable {m a b : ℕ} {lo up κ : ℝ} {X : Active I m}
/-- The position is chosen before the schedule. The placed outer body
at that center lies in the corresponding closed host. -/
def centerAt (D : Bank I K) (m : ℕ) : E (n+1) :=
  centerShift D.chart m + dyadic m • D.center

def packetAt (D : Bank I K) (m : ℕ) : Set (E (n+1)) :=
  physicalSectionScale (centerAt D m) (dyadic m * D.η) ''
    closure (S.geometry.outer : Set (E (n+1)))

theorem centerAt_image (D : Bank I K) (m : ℕ) (U : Set (E (n+1))) :
    physicalSectionScale (centerAt D m) (dyadic m * D.η) '' U =
      physicalSectionScale (centerShift D.chart m) (dyadic m) ''
        (physicalSectionScale D.center D.η '' U) := by
  rw [← Set.image_comp]
  apply congrArg (fun f : E (n+1) → E (n+1) => f '' U)
  funext x
  simp only [Function.comp_apply,physicalSectionScale,centerAt,smul_add,smul_smul,add_assoc]

theorem packetAt_interior (D : Bank I K) (m : ℕ) :
    packetAt D m ⊆ interior (hostAt D.chart m) := by
  rw [packetAt,centerAt_image,← hostAt_interior]
  exact Set.image_mono D.body

theorem packetAt_inside (D : Bank I K) (m : ℕ) : packetAt D m ⊆ hostAt D.chart m :=
  (packetAt_interior D m).trans interior_subset

namespace Jump
variable (J : Jump X a b lo up κ)
variable (D : Bank I K) (j : ℕ)

def output := FixedHost.mesh J.grid.realization J.host (J.filling D j)

def born := range (FixedHost.insertedIndex J.grid.realization
  J.host (J.filling D j))

/-- All top cells of the original physical filling, including its wrapper. -/
def place : simplicialTopCells (D.mesh (j+1)).complex ↪ Fin (J.output D j).n where
  toFun s := FixedHost.insertedIndex J.grid.realization J.host (J.filling D j)
    (Host.referenceAffineTopCell (J.back D.chart) (D.mesh (j+1)) s)
  inj' := by
    intro s t h
    apply (Host.referenceAffineTopCell_bijective (J.back D.chart) (D.mesh (j+1))).1
    exact Sum.inr.inj ((FixedHost.enumeration J.grid.realization J.host
      (J.filling D j)).injective h)

theorem place_range : range (J.place D j) = J.born D j := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨Host.referenceAffineTopCell (J.back D.chart) (D.mesh (j+1)) s,rfl⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨s,hs⟩ :=
      (Host.referenceAffineTopCell_bijective (J.back D.chart) (D.mesh (j+1))).2 u
    exact ⟨s,congrArg (FixedHost.insertedIndex J.grid.realization J.host
      (J.filling D j)) hs⟩

theorem born_inside {t : Fin (J.output D j).n} (ht : t ∈ J.born D j) :
    ((J.output D j).T t).cell ⊆ (J.grid.mesh.T J.host).cell := by
  obtain ⟨s,rfl⟩ := ht
  erw [FixedHost.inserted_cell]
  exact FixedHost.insertedCell_subset _ _ _ _

theorem place_affine (s : simplicialTopCells (D.mesh (j+1)).complex) :
    (J.output D j).WholeMapAffine (J.place D j s) := by
  let t := Host.referenceAffineTopCell (J.back D.chart) (D.mesh (j+1)) s
  let N := J.filling D j
  refine ⟨D.chart.f.toAffineMap,?_⟩
  have h : (J.output D j).T (J.place D j s) =
      FixedHost.insertedCell J.grid.realization J.host N t :=
    FixedHost.inserted_cell _ _ _ _
  rw [h]
  exact (J.host_chart D.chart).mono
    (FixedHost.referenceCarrier_subset J.grid.realization J.host N t)

theorem place_cell (s : simplicialTopCells (D.mesh (j+1)).complex) :
    ((J.output D j).T (J.place D j s)).cell =
      physicalSectionScale (J.physicalShift D.chart) (dyadic (m+a)) ''
        simplicialTopCellHull (D.mesh (j+1)).complex s := by
  let t := Host.referenceAffineTopCell (J.back D.chart) (D.mesh (j+1)) s
  let N := J.filling D j
  change ((FixedHost.mesh J.grid.realization J.host N).T
    (FixedHost.insertedIndex J.grid.realization J.host N t)).cell = _
  rw [FixedHost.inserted_cell]
  change (J.grid.mesh.T J.host).forward ''
    simplicialTopCellHull (Host.referenceAffineMesh (J.back D.chart) (D.mesh (j+1))).complex
      (Host.referenceAffineTopCell (J.back D.chart) (D.mesh (j+1)) s) = _
  rw [Host.referenceAffineTopCell_hull]
  apply J.physical D.chart
  have h := ((D.mesh (j+1)).complex.convexHull_subset_space s.property.1).trans_eq
    (D.mesh (j+1)).carrier_eq
  exact h.trans (closure_minimal interior_subset I.support_compact.isClosed)

def location := J.physicalShift D.chart + dyadic (m+a) • D.center

theorem location_eq : J.location D = centerAt D (m+a) := by
  rw [location,J.shift_eq D.chart,centerAt]

theorem composite (U : Set (E (n+1))) :
    physicalSectionScale (J.location D) (dyadic (m+a) * D.η) '' U =
      physicalSectionScale (J.physicalShift D.chart) (dyadic (m+a)) ''
        (physicalSectionScale D.center D.η '' U) := by
  rw [J.location_eq D,centerAt_image,J.shift_eq D.chart]

def embedded :
    simplicialTopCells (affinePlacedMesh (K.input (j+1)).mesh (J.location D)
      (mul_pos (dyadic_pos (m+a)) D.η_pos)).complex ↪ Fin (J.output D j).n :=
  let V := (K.input (j+1)).mesh
  let fromPlaced := (affinePlacedTopCellEquiv V (J.location D)
    (mul_pos (dyadic_pos (m+a)) D.η_pos)).symm
  let toCore := affinePlacedTopCellEquiv V D.center D.η_pos
  ((fromPlaced.trans toCore).toEmbedding.trans (D.includeCore (j+1))).trans (J.place D j)

theorem embedded_cell (t : simplicialTopCells (affinePlacedMesh (K.input (j+1)).mesh
    (J.location D) (mul_pos (dyadic_pos (m+a)) D.η_pos)).complex) :
    ((J.output D j).T (J.embedded D j t)).cell =
      simplicialTopCellHull (affinePlacedMesh (K.input (j+1)).mesh (J.location D)
        (mul_pos (dyadic_pos (m+a)) D.η_pos)).complex t := by
  let V := (K.input (j+1)).mesh
  let e := affinePlacedTopCellEquiv V (J.location D) (mul_pos (dyadic_pos (m+a)) D.η_pos)
  obtain ⟨s,rfl⟩ := e.surjective t
  let u := affinePlacedTopCell V D.center D.η_pos s
  let v : simplicialTopCells (D.mesh (j+1)).complex :=
    ⟨u.val,D.retained (j+1) u.property.1,u.property.2⟩
  have hp : J.embedded D j (e s) = J.place D j v := by
    change J.place D j (D.includeCore (j+1)
      (affinePlacedTopCell V D.center D.η_pos (e.symm (e s)))) = _
    rw [e.symm_apply_apply] <;> rfl
  rw [hp,J.place_cell D j]
  change physicalSectionScale (J.physicalShift D.chart) (dyadic (m+a)) ''
    simplicialTopCellHull (affinePlacedMesh V D.center D.η_pos).complex
      (affinePlacedTopCell V D.center D.η_pos s) =
    simplicialTopCellHull (affinePlacedMesh V (J.location D)
      (mul_pos (dyadic_pos (m+a)) D.η_pos)).complex
      (affinePlacedTopCell V (J.location D) (mul_pos (dyadic_pos (m+a)) D.η_pos) s)
  rw [affinePlacedTopCell_hull,affinePlacedTopCell_hull,J.composite]

theorem embedded_born : range (J.embedded D j) ⊆ J.born D j := by
  rw [← J.place_range D j]
  rintro _ ⟨t,rfl⟩
  exact ⟨D.includeCore (j+1) ((affinePlacedTopCellEquiv (K.input (j+1)).mesh D.center
    D.η_pos) ((affinePlacedTopCellEquiv (K.input (j+1)).mesh (J.location D)
      (mul_pos (dyadic_pos (m+a)) D.η_pos)).symm t)),rfl⟩

theorem remaining {t : Fin (J.output D j).n}
    (ht : t ∈ J.born D j) (he : t ∉ range (J.embedded D j)) :
    D.w * dyadic (m+a) ≤ diam ((J.output D j).T t).cell := by
  rw [← J.place_range D j] at ht
  obtain ⟨s,rfl⟩ := ht
  have hs : s.val ∉ (affinePlacedMesh (K.input (j+1)).mesh D.center D.η_pos).complex.faces := by
    intro h
    let V := (K.input (j+1)).mesh
    let e := (affinePlacedTopCellEquiv V (J.location D)
      (mul_pos (dyadic_pos (m+a)) D.η_pos)).symm.trans
      (affinePlacedTopCellEquiv V D.center D.η_pos)
    let u : simplicialTopCells (affinePlacedMesh V D.center D.η_pos).complex :=
      ⟨s.val,h,s.property.2⟩
    obtain ⟨t,ht⟩ := e.surjective u
    apply he
    refine ⟨t,?_⟩
    change J.place D j (D.includeCore (j+1) (e t)) = _
    rw [ht] <;> rfl
  rw [J.place_cell D j,mul_comm D.w]
  have hd : diam (physicalSectionScale (J.physicalShift D.chart) (dyadic (m+a)) ''
      simplicialTopCellHull (D.mesh (j+1)).complex s) =
      dyadic (m+a) * diam (simplicialTopCellHull (D.mesh (j+1)).complex s) :=
    diam_similarity _ _ _ (dyadic_pos _)
  rw [hd]
  exact mul_le_mul_of_nonneg_left (D.remainder _ s hs) (dyadic_pos _).le

theorem embedded_inside {t : Fin (J.output D j).n}
    (ht : t ∈ range (J.embedded D j)) :
    ((J.output D j).T t).cell ⊆ interior (J.grid.mesh.T J.host).cell := by
  obtain ⟨s,rfl⟩ := ht
  rw [J.embedded_cell D j]
  let V := (K.input (j+1)).mesh
  obtain ⟨u,rfl⟩ := (affinePlacedTopCell_bijective V (J.location D)
    (mul_pos (dyadic_pos (m+a)) D.η_pos)).2 s
  rw [affinePlacedTopCell_hull,J.composite,← J.physical_open D.chart]
  exact Set.image_mono ((Set.image_mono
    ((V.complex.convexHull_subset_space u.property.1).trans_eq V.carrier_eq)).trans D.body)

def patch (L : Rates D) (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters) :
    RetainedPatch (L.bounds.calibration I hi P) j (m+a)
      (J.output D j) (J.output D j) (Equiv.refl _) where
  center := J.location D
  body := by
    change physicalSectionScale (J.location D) (dyadic (m+a) * D.η) '' _ ⊆ I.support
    rw [J.composite]
    exact (Set.image_mono D.body).trans
      ((J.physical_open D.chart).subset.trans (interior_subset.trans ((J.sub J.host_parent).trans X.inside)))
  embed := J.embedded D j
  sourceCell := J.embedded_cell D j
  targetCell := J.embedded_cell D j
  affine := by
    intro t
    change (J.output D j).WholeMapAffine (J.embedded D j t)
    obtain ⟨s,hs⟩ := (J.place_range D j).symm.subset (J.embedded_born D j ⟨t,rfl⟩)
    rw [← hs]
    exact J.place_affine D j s

end Jump

end RitzPk.Completion.Public.PolynomialHistory.Twin
