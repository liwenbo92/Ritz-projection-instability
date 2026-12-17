import RitzPk.Completion.Public.PersistentSeedBank

/-! The inclusion and the complement estimate refer to the actual
indices of the fixed-host replacement. No existence choice is made
between calculating the grid and identifying the inserted patch. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open PersistentFrozen

structure Rates (D : Bank I K) where
  (creation descendant : ℝ)
  creation_pos : 0 < creation
  descendant_pos : 0 < descendant
  seed : creation ≤ AffineInsertionScale.minConstant (D.η*K.minimum) K.ratio K.intercept
  collar : creation ≤ D.w

def Rates.bounds {D : Bank I K} (L : Rates D) : Bounds K :=
  ⟨D.η,L.creation,L.descendant,D.η_pos,L.creation_pos,L.descendant_pos,L.seed⟩

namespace Bank
variable (D : Bank I K) {q : ℕ} (X : ReservoirState I q) (g : ℕ) (hg : 0 < g) (j : ℕ)

def output := FixedHost.mesh (X.fine g).realization (X.host g hg) (D.filling X g hg j)

def born := range (FixedHost.insertedIndex (X.fine g).realization
  (X.host g hg) (D.filling X g hg j))

/-- All top cells of the original physical filling, including its wrapper. -/
def place : simplicialTopCells (D.mesh (j+1)).complex ↪ Fin (D.output X g hg j).n where
  toFun s := FixedHost.insertedIndex (X.fine g).realization (X.host g hg) (D.filling X g hg j)
    (Host.referenceAffineTopCell (D.chart.back (q+g)) (D.mesh (j+1)) s)
  inj' := by
    intro s t h
    apply (Host.referenceAffineTopCell_bijective (D.chart.back (q+g)) (D.mesh (j+1))).1
    exact Sum.inr.inj ((FixedHost.enumeration (X.fine g).realization (X.host g hg)
      (D.filling X g hg j)).injective h)

theorem place_range : range (D.place X g hg j) = D.born X g hg j := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨Host.referenceAffineTopCell (D.chart.back (q+g)) (D.mesh (j+1)) s,rfl⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨s,hs⟩ :=
      (Host.referenceAffineTopCell_bijective (D.chart.back (q+g)) (D.mesh (j+1))).2 u
    exact ⟨s,congrArg (FixedHost.insertedIndex (X.fine g).realization (X.host g hg)
      (D.filling X g hg j)) hs⟩

theorem born_inside {t : Fin (D.output X g hg j).n} (ht : t ∈ D.born X g hg j) :
    ((D.output X g hg j).T t).cell ⊆ (anchorCell I (q+g) (by omega)).cell := by
  obtain ⟨s,rfl⟩ := ht
  change ((FixedHost.mesh (X.fine g).realization (X.host g hg) (D.filling X g hg j)).T
    (FixedHost.insertedIndex (X.fine g).realization (X.host g hg) (D.filling X g hg j) s)).cell ⊆ _
  rw [FixedHost.inserted_cell,← host_cell_eq_anchor X g hg]
  exact FixedHost.insertedCell_subset (X.fine g).realization (X.host g hg) (D.filling X g hg j) s

theorem place_affine (s : simplicialTopCells (D.mesh (j+1)).complex) :
    (D.output X g hg j).WholeMapAffine (D.place X g hg j s) := by
  let t := Host.referenceAffineTopCell (D.chart.back (q+g)) (D.mesh (j+1)) s
  let N := D.filling X g hg j
  refine ⟨D.chart.f.toAffineMap,?_⟩
  have h : (D.output X g hg j).T (D.place X g hg j s) =
      FixedHost.insertedCell (X.fine g).realization (X.host g hg) N t :=
    FixedHost.inserted_cell _ _ _ _
  rw [h]
  exact (D.chart.sibling_chart X g hg).mono
    (FixedHost.referenceCarrier_subset (X.fine g).realization (X.host g hg) N t)

theorem place_cell (s : simplicialTopCells (D.mesh (j+1)).complex) :
    ((D.output X g hg j).T (D.place X g hg j s)).cell =
      physicalSectionScale (D.chart.shift (q+g)) (dyadic (q+g)) ''
        simplicialTopCellHull (D.mesh (j+1)).complex s := by
  let t := Host.referenceAffineTopCell (D.chart.back (q+g)) (D.mesh (j+1)) s
  let N := D.filling X g hg j
  change ((FixedHost.mesh (X.fine g).realization (X.host g hg) N).T
    (FixedHost.insertedIndex (X.fine g).realization (X.host g hg) N t)).cell = _
  rw [FixedHost.inserted_cell]
  change ((X.fine g).mesh.T (X.host g hg)).forward ''
    simplicialTopCellHull (Host.referenceAffineMesh (D.chart.back (q+g)) (D.mesh (j+1))).complex
      (Host.referenceAffineTopCell (D.chart.back (q+g)) (D.mesh (j+1)) s) = _
  rw [Host.referenceAffineTopCell_hull]
  apply D.chart.physical X g hg
  have h := ((D.mesh (j+1)).complex.convexHull_subset_space s.property.1).trans_eq
    (D.mesh (j+1)).carrier_eq
  exact h.trans (closure_minimal interior_subset I.support_compact.isClosed)

def location (m : ℕ) := D.chart.shift m + dyadic m • D.center

theorem composite (m : ℕ) (U : Set (E (n+1))) :
    physicalSectionScale (D.location m) (dyadic m * D.η) '' U =
      physicalSectionScale (D.chart.shift m) (dyadic m) ''
        (physicalSectionScale D.center D.η '' U) := by
  rw [← Set.image_comp]
  apply congrArg (fun f : E (n+1) → E (n+1) => f '' U)
  funext x
  simp only [Function.comp_apply,physicalSectionScale,location,smul_add,smul_smul,add_assoc]

def includeCore (J : ℕ) :
    simplicialTopCells (affinePlacedMesh (K.input J).mesh D.center D.η_pos).complex ↪
      simplicialTopCells (D.mesh J).complex :=
  ⟨fun s => ⟨s.val,D.retained J s.property.1,s.property.2⟩,
   fun _ _ he => Subtype.ext (congrArg (fun u : simplicialTopCells (D.mesh J).complex => u.val) he)⟩

def embedded :
    simplicialTopCells (affinePlacedMesh (K.input (j+1)).mesh (D.location (q+g))
      (mul_pos (dyadic_pos (q+g)) D.η_pos)).complex ↪ Fin (D.output X g hg j).n :=
  let V := (K.input (j+1)).mesh
  let fromPlaced := (affinePlacedTopCellEquiv V (D.location (q+g))
    (mul_pos (dyadic_pos (q+g)) D.η_pos)).symm
  let toCore := affinePlacedTopCellEquiv V D.center D.η_pos
  ((fromPlaced.trans toCore).toEmbedding.trans (D.includeCore (j+1))).trans (D.place X g hg j)

theorem embedded_cell (t : simplicialTopCells (affinePlacedMesh (K.input (j+1)).mesh
    (D.location (q+g)) (mul_pos (dyadic_pos (q+g)) D.η_pos)).complex) :
    ((D.output X g hg j).T (D.embedded X g hg j t)).cell =
      simplicialTopCellHull (affinePlacedMesh (K.input (j+1)).mesh (D.location (q+g))
        (mul_pos (dyadic_pos (q+g)) D.η_pos)).complex t := by
  let V := (K.input (j+1)).mesh
  let e := affinePlacedTopCellEquiv V (D.location (q+g)) (mul_pos (dyadic_pos (q+g)) D.η_pos)
  obtain ⟨s,rfl⟩ := e.surjective t
  let u := affinePlacedTopCell V D.center D.η_pos s
  let v : simplicialTopCells (D.mesh (j+1)).complex :=
    ⟨u.val,D.retained (j+1) u.property.1,u.property.2⟩
  have hp : D.embedded X g hg j (e s) = D.place X g hg j v := by
    change D.place X g hg j (D.includeCore (j+1)
      (affinePlacedTopCell V D.center D.η_pos (e.symm (e s)))) = _
    rw [e.symm_apply_apply] <;> rfl
  rw [hp,D.place_cell]
  change physicalSectionScale (D.chart.shift (q+g)) (dyadic (q+g)) ''
    simplicialTopCellHull (affinePlacedMesh V D.center D.η_pos).complex
      (affinePlacedTopCell V D.center D.η_pos s) =
    simplicialTopCellHull (affinePlacedMesh V (D.location (q+g))
      (mul_pos (dyadic_pos (q+g)) D.η_pos)).complex
      (affinePlacedTopCell V (D.location (q+g)) (mul_pos (dyadic_pos (q+g)) D.η_pos) s)
  rw [affinePlacedTopCell_hull,affinePlacedTopCell_hull,D.composite]

theorem embedded_born : range (D.embedded X g hg j) ⊆ D.born X g hg j := by
  rw [← D.place_range]
  rintro _ ⟨t,rfl⟩
  exact ⟨D.includeCore (j+1) ((affinePlacedTopCellEquiv (K.input (j+1)).mesh D.center
    D.η_pos) ((affinePlacedTopCellEquiv (K.input (j+1)).mesh (D.location (q+g))
      (mul_pos (dyadic_pos (q+g)) D.η_pos)).symm t)),rfl⟩

theorem remaining {t : Fin (D.output X g hg j).n}
    (ht : t ∈ D.born X g hg j) (he : t ∉ range (D.embedded X g hg j)) :
    D.w * dyadic (q+g) ≤ diam ((D.output X g hg j).T t).cell := by
  rw [← D.place_range] at ht
  obtain ⟨s,rfl⟩ := ht
  have hs : s.val ∉ (affinePlacedMesh (K.input (j+1)).mesh D.center D.η_pos).complex.faces := by
    intro h
    let V := (K.input (j+1)).mesh
    let e := (affinePlacedTopCellEquiv V (D.location (q+g))
      (mul_pos (dyadic_pos (q+g)) D.η_pos)).symm.trans
      (affinePlacedTopCellEquiv V D.center D.η_pos)
    let u : simplicialTopCells (affinePlacedMesh V D.center D.η_pos).complex :=
      ⟨s.val,h,s.property.2⟩
    obtain ⟨t,ht⟩ := e.surjective u
    apply he
    refine ⟨t,?_⟩
    change D.place X g hg j (D.includeCore (j+1) (e t)) = _
    rw [ht] <;> rfl
  rw [D.place_cell,mul_comm D.w]
  have hd : diam (physicalSectionScale (D.chart.shift (q+g)) (dyadic (q+g)) ''
      simplicialTopCellHull (D.mesh (j+1)).complex s) =
      dyadic (q+g) * diam (simplicialTopCellHull (D.mesh (j+1)).complex s) :=
    diam_similarity _ _ _ (dyadic_pos _)
  rw [hd]
  exact mul_le_mul_of_nonneg_left (D.remainder _ s hs) (dyadic_pos _).le

theorem embedded_inside {t : Fin (D.output X g hg j).n}
    (ht : t ∈ range (D.embedded X g hg j)) :
    ((D.output X g hg j).T t).cell ⊆ (anchorOpen I (q+g) (by omega) : Set (E (n+1))) := by
  obtain ⟨s,rfl⟩ := ht
  rw [D.embedded_cell]
  let V := (K.input (j+1)).mesh
  obtain ⟨u,rfl⟩ := (affinePlacedTopCell_bijective V (D.location (q+g))
    (mul_pos (dyadic_pos (q+g)) D.η_pos)).2 s
  have he := D.chart.physical_open (k:=k) X g hg
  rw [affinePlacedTopCell_hull V (D.location (q+g)) (mul_pos (dyadic_pos (q+g)) D.η_pos) u, D.composite (q+g),← he]
  refine Set.image_mono ?_
  apply Set.Subset.trans _ D.body
  exact Set.image_mono ((V.complex.convexHull_subset_space u.property.1).trans_eq V.carrier_eq)

def patch (L : Rates D) (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters) :
    RetainedPatch (L.bounds.calibration I hi P) j (q+g)
      (D.output X g hg j) (D.output X g hg j) (Equiv.refl _) where
  center := D.location (q+g)
  body := by
    change physicalSectionScale (D.location (q+g)) (dyadic (q+g) * D.η) '' _ ⊆ I.support
    rw [D.composite (q+g)]
    apply Set.Subset.trans _ (anchorOpen_subset_support (I := I) (q+g) (by omega))
    have he := D.chart.physical_open (k:=k) X g hg
    rw [← he]
    exact Set.image_mono D.body
  embed := D.embedded X g hg j
  sourceCell := D.embedded_cell X g hg j
  targetCell := D.embedded_cell X g hg j
  affine := by
    intro t
    change (D.output X g hg j).WholeMapAffine (D.embedded X g hg j t)
    obtain ⟨s,hs⟩ := (D.place_range X g hg j).symm.subset (D.embedded_born X g hg j ⟨t,rfl⟩)
    rw [← hs]
    exact D.place_affine X g hg j s

end Bank
end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
