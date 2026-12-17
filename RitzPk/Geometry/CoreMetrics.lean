import RitzPk.Geometry.FinitePhysicalCore
import RitzMain.Geometry.PhysicalSimilarityInradius
import RitzMain.Geometry.FiniteComplexPhysicalShape

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set
open scoped Classical BigOperators
variable {d : ℕ}

namespace ChildSimilarity

theorem image_eq_rotated_similarity (F : ChildSimilarity d) (S : Set (E d)) :
    F.apply '' S = (fun x : E d => F.translation+F.ratio • x) '' (F.rotation '' S) := by
  rw [Set.image_image] <;> rfl

/-- The physical diameter includes the actual rotations and translations. -/
theorem diameter_image (F : ChildSimilarity d) (S : Set (E d)) :
    Metric.diam (F.apply '' S) = F.ratio*Metric.diam S := by
  rw [F.image_eq_rotated_similarity,diam_similarity _ _ _ F.ratioPos]
  exact congrArg (F.ratio * ·) (F.rotation.toIsometryEquiv.diam_image S)

theorem inradius_image [Nontrivial (E d)] (F : ChildSimilarity d)
    (S : Set (E d)) (hS : IsCompact S) (hne : S.Nonempty) :
    physicalInradius (F.apply '' S) = F.ratio*physicalInradius S := by
  rw [F.image_eq_rotated_similarity,
    physicalInradius_similarity (hne.image F.rotation)
      (hS.image F.rotation.continuous).isBounded _ _ F.ratioPos]
  exact congrArg (F.ratio * ·) (physicalInradius_image_isometryEquiv S F.rotation.toIsometryEquiv)

theorem shape_image [Nontrivial (E d)] (F : ChildSimilarity d)
    (S : Set (E d)) (hS : IsCompact S) (hne : S.Nonempty)
    (hpos : 0 < physicalInradius S) :
    0 < physicalInradius (F.apply '' S) ∧
      Metric.diam (F.apply '' S)/physicalInradius (F.apply '' S) =
        Metric.diam S/physicalInradius S := by
  rw [F.inradius_image S hS hne,F.diameter_image]
  exact ⟨mul_pos F.ratioPos hpos,by field_simp [F.ratioPos.ne',hpos.ne']⟩

end ChildSimilarity

theorem topCellHull_nonempty (K : PkComplex d) (s : simplicialTopCells K) :
    (simplicialTopCellHull K s).Nonempty := by
  obtain ⟨x,hx⟩ := K.nonempty_of_mem_faces s.property.1
  exact ⟨x,subset_convexHull ℝ (s.val : Set (E d)) hx⟩

theorem topCellHull_diameter_pos (hd : 0 < d) (K : PkComplex d)
    (s : simplicialTopCells K) : 0 < Metric.diam (simplicialTopCellHull K s) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  exact full_face_physical_diam_pos (physicalTopCellBasis K s) K
    s.property.1 s.property.2

/-- Ordered word diameters use the product of all actual child ratios. -/
theorem wordMap_diameter {ι : Type*} [Fintype ι] (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) (S : Set (E d)) :
    Metric.diam (wordMap F n w '' S) =
      wordWeight (fun i => (F i).ratio) w*Metric.diam S := by
  induction n with
  | zero => simp [wordMap,wordWeight]
  | succ n ih =>
    have he : wordMap F (n+1) w '' S =
        (F (w 0)).apply '' (wordMap F n (fun j => w j.succ) '' S) := by
      rw [Set.image_image] <;> rfl
    rw [he,ChildSimilarity.diameter_image,ih,wordWeight_cons,mul_assoc]

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

theorem outer_nonempty : (G.outer : Set (E d)).Nonempty :=
  G.parentNonempty.mono (subset_closure.trans G.parentCompactInOuter)

/-- No extra top cells are introduced by the fixed collar join. -/
theorem completedMesh_topFace (n : ℕ)
    (s : simplicialTopCells (G.completedMesh n).complex) :
    (∃ t : simplicialTopCells (G.finiteCore n).val.complex, t.val = s.val) ∨
      ∃ t : simplicialTopCells G.collarMesh.complex, t.val = s.val := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp s.property.1
  cases i
  · exact Or.inl ⟨⟨s.val,hi,s.property.2⟩,rfl⟩
  · exact Or.inr ⟨⟨s.val,hi,s.property.2⟩,rfl⟩

/-- The full outer boundary complex is identical at every depth. -/
theorem completedMesh_boundary_eq (n m : ℕ) :
    traceFaceSets (G.completedMesh n) (frontier (G.outer : Set (E d))) =
      traceFaceSets (G.completedMesh m) (frontier (G.outer : Set (E d))) :=
  (G.completedMesh_boundary n).trans (G.completedMesh_boundary m).symm

/-- The chosen original cap cell remains a genuine top cell in each
ordered terminal copy. Its vertices are not replaced by a nominal scale. -/
def terminalCell : (n : ℕ) → Word (Fin G.count) n →
    simplicialTopCells G.capMesh.complex → simplicialTopCells (G.finiteCore n).val.complex
  | 0, _, t => t
  | n+1, w, t => by
    let s := terminalCell n (fun j => w j.succ) t
    refine ⟨s.val.image (G.child (w 0)).affineMap,?_,?_⟩
    · have hi := simplicialComplexAffineImage_image_face (G.finiteCore n).val.complex
        (G.child (w 0)).affineMap (G.child (w 0)).injective s.property.1
      refine mem_iUnion.mpr ⟨some (w 0),?_⟩
      have he := (show s.val.image (G.child (w 0)).affineMap =
          @Finset.image (E d) (E d) (fun a b => Classical.propDecidable (a=b)) (G.child (w 0)).affineMap s.val by
            ext y; simp only [Finset.mem_image])
      rw [he]; exact hi
    · exact (Finset.card_image_of_injective s.val (show Function.Injective (G.child (w 0)).affineMap from (G.child (w 0)).injective)).trans s.property.2

theorem terminalCell_hull (n : ℕ) (w : Word (Fin G.count) n)
    (t : simplicialTopCells G.capMesh.complex) :
    simplicialTopCellHull (G.finiteCore n).val.complex (G.terminalCell n w t) =
      wordMap G.child n w '' simplicialTopCellHull G.capMesh.complex t := by
  induction n with
  | zero => simp [terminalCell,wordMap] <;> rfl
  | succ n ih =>
    change convexHull ℝ
      (((G.terminalCell n (fun j => w j.succ) t).val.image
        (G.child (w 0)).affineMap) : Set (E d)) = _
    rw [Finset.coe_image,← AffineMap.image_convexHull]
    change (G.child (w 0)).apply ''
      simplicialTopCellHull (G.finiteCore n).val.complex
        (G.terminalCell n (fun j => w j.succ) t) = _
    rw [ih,Set.image_image] <;> rfl

theorem terminalCell_diameter (n : ℕ) (w : Word (Fin G.count) n)
    (t : simplicialTopCells G.capMesh.complex) :
    Metric.diam (simplicialTopCellHull (G.finiteCore n).val.complex (G.terminalCell n w t)) =
      wordWeight (fun i => (G.child i).ratio) w*
        Metric.diam (simplicialTopCellHull G.capMesh.complex t) := by
  rw [G.terminalCell_hull,wordMap_diameter]

/-- The same actual core top cell is retained when the full collar is added. -/
def completedCoreCell (n : ℕ) (s : simplicialTopCells (G.finiteCore n).val.complex) :
    simplicialTopCells (G.completedMesh n).complex :=
  ⟨s.val,mem_iUnion.mpr ⟨false,s.property.1⟩,s.property.2⟩

@[simp] theorem completedCoreCell_hull (n : ℕ)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    simplicialTopCellHull (G.completedMesh n).complex (G.completedCoreCell n s) =
      simplicialTopCellHull (G.finiteCore n).val.complex s := rfl

/-- An explicit terminal cell bounds the actual minimum of ALL cells,
including the collar. It is an upper bound, never a definition of h_min. -/
theorem completedMesh_min_le_terminal (n : ℕ) (w : Word (Fin G.count) n)
    (t : simplicialTopCells G.capMesh.complex) :
    (G.completedMesh n).minDiameter ≤ wordWeight (fun i => (G.child i).ratio) w*
      Metric.diam (simplicialTopCellHull G.capMesh.complex t) := by
  have h := ((G.completedMesh n).minDiameter_isLeast G.outer_nonempty).2
    (mem_range_self (G.completedCoreCell n (G.terminalCell n w t)))
  simpa only [G.completedCoreCell_hull,G.terminalCell_diameter] using h

/-- Similarity preserves the ratio bound, and every actual successor
cell is covered by the literal lineage theorem. -/
theorem finiteCore_shape (hd : 0 < d) (κ : ℝ)
    (hf : G.frameMesh.ShapeBound κ) (hc : G.capMesh.ShapeBound κ) (n : ℕ) :
    (G.finiteCore n).val.ShapeBound κ := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  induction n with
  | zero => exact hc
  | succ n ih =>
    intro s
    rcases G.finiteCore_topFace_succ n s with ⟨t,ht⟩ | ⟨i,t,ht⟩
    · simpa only [simplicialTopCellHull,ht] using hf t
    · have he : simplicialTopCellHull (G.finiteCore (n+1)).val.complex s =
          (G.child i).apply '' simplicialTopCellHull (G.finiteCore n).val.complex t := by
        change convexHull ℝ (s.val : Set (E d)) = _
        rw [ht,Finset.coe_image,← AffineMap.image_convexHull] <;> rfl
      change 0 < physicalInradius (simplicialTopCellHull _ s) ∧
        Metric.diam (simplicialTopCellHull _ s)/physicalInradius (simplicialTopCellHull _ s) ≤ κ
      rw [he]
      have hshape := (G.child i).shape_image _ (simplicialTopCellHull_isCompact _ t)
        (topCellHull_nonempty _ t) (ih t).1
      exact ⟨hshape.1,hshape.2.trans_le (ih t).2⟩

theorem completedMesh_shape (hd : 0 < d) (κ : ℝ)
    (hf : G.frameMesh.ShapeBound κ) (hc : G.capMesh.ShapeBound κ)
    (hl : G.collarMesh.ShapeBound κ) (n : ℕ) : (G.completedMesh n).ShapeBound κ := by
  intro s
  rcases G.completedMesh_topFace n s with ⟨t,ht⟩ | ⟨t,ht⟩
  · simpa only [simplicialTopCellHull,ht] using G.finiteCore_shape hd κ hf hc n t
  · simpa only [simplicialTopCellHull,ht] using hl t

/-- Lower bound for every actual top cell, including frame cells at
shallower depths. Powers are compared using 0 ≤ τ ≤ 1. -/
theorem finiteCore_cell_diameter_lower (cm τ : ℝ) (hcm : 0 ≤ cm)
    (hτ : 0 ≤ τ) (hτone : τ ≤ 1) (hratio : ∀ i, τ ≤ (G.child i).ratio)
    (hf : ∀ t : simplicialTopCells G.frameMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.frameMesh.complex t))
    (hc : ∀ t : simplicialTopCells G.capMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.capMesh.complex t))
    (n : ℕ) (s : simplicialTopCells (G.finiteCore n).val.complex) :
    cm*τ^n ≤ Metric.diam (simplicialTopCellHull (G.finiteCore n).val.complex s) := by
  induction n with
  | zero => simpa using! hc s
  | succ n ih =>
    rcases G.finiteCore_topFace_succ n s with ⟨t,ht⟩ | ⟨i,t,ht⟩
    · have hpow : cm*τ^(n+1) ≤ cm :=
        mul_le_of_le_one_right hcm (pow_le_one₀ hτ hτone)
      exact hpow.trans (by simpa only [simplicialTopCellHull,ht] using hf t)
    · have he : Metric.diam (simplicialTopCellHull (G.finiteCore (n+1)).val.complex s) =
          (G.child i).ratio*Metric.diam (simplicialTopCellHull (G.finiteCore n).val.complex t) := by
        change Metric.diam (convexHull ℝ (s.val : Set (E d))) = _
        rw [ht,Finset.coe_image,← AffineMap.image_convexHull]
        exact (G.child i).diameter_image _
      rw [he]
      calc
        cm*τ^(n+1) = τ*(cm*τ^n) := by rw [pow_succ]; ring
        _ ≤ (G.child i).ratio*Metric.diam (simplicialTopCellHull (G.finiteCore n).val.complex t) :=
          mul_le_mul (hratio i) (ih t) (mul_nonneg hcm (pow_nonneg hτ n)) (G.child i).ratioPos.le

theorem completedMesh_cell_diameter_lower (cm τ : ℝ) (hcm : 0 ≤ cm)
    (hτ : 0 ≤ τ) (hτone : τ ≤ 1) (hratio : ∀ i, τ ≤ (G.child i).ratio)
    (hf : ∀ t : simplicialTopCells G.frameMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.frameMesh.complex t))
    (hc : ∀ t : simplicialTopCells G.capMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.capMesh.complex t))
    (hl : ∀ t : simplicialTopCells G.collarMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.collarMesh.complex t))
    (n : ℕ) (s : simplicialTopCells (G.completedMesh n).complex) :
    cm*τ^n ≤ Metric.diam (simplicialTopCellHull (G.completedMesh n).complex s) := by
  rcases G.completedMesh_topFace n s with ⟨t,ht⟩ | ⟨t,ht⟩
  · simpa only [simplicialTopCellHull,ht] using
      G.finiteCore_cell_diameter_lower cm τ hcm hτ hτone hratio hf hc n t
  · have hpow : cm*τ^n ≤ cm := mul_le_of_le_one_right hcm (pow_le_one₀ hτ hτone)
    exact hpow.trans (by simpa only [simplicialTopCellHull,ht] using hl t)

/-- The lower bound is passed through the attained actual minimum. -/
theorem completedMesh_minDiameter_lower (cm τ : ℝ) (hcm : 0 ≤ cm)
    (hτ : 0 ≤ τ) (hτone : τ ≤ 1) (hratio : ∀ i, τ ≤ (G.child i).ratio)
    (hf : ∀ t : simplicialTopCells G.frameMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.frameMesh.complex t))
    (hc : ∀ t : simplicialTopCells G.capMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.capMesh.complex t))
    (hl : ∀ t : simplicialTopCells G.collarMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.collarMesh.complex t)) (n : ℕ) :
    cm*τ^n ≤ (G.completedMesh n).minDiameter := by
  obtain ⟨s,hs⟩ := ((G.completedMesh n).minDiameter_isLeast G.outer_nonempty).1
  exact hs ▸ G.completedMesh_cell_diameter_lower cm τ hcm hτ hτone hratio hf hc hl n s

theorem child_ratio_minimum : ∃ (τ : ℝ) (i₀ : Fin G.count),
    0 < τ ∧ τ < 1 ∧ (G.child i₀).ratio = τ ∧ ∀ i, τ ≤ (G.child i).ratio := by
  let i : Fin G.count := ⟨0,G.countPos⟩
  obtain ⟨τ,hτ⟩ := (finite_range (fun j => (G.child j).ratio)).isCompact.exists_isLeast
    (show (range (fun j => (G.child j).ratio)).Nonempty from ⟨_,mem_range_self i⟩)
  obtain ⟨i₀,hi₀⟩ := hτ.1
  refine ⟨τ,i₀,hi₀ ▸ (G.child i₀).ratioPos,hi₀ ▸ (G.child i₀).ratioLtOne,hi₀,?_⟩
  intro j
  exact hτ.2 (mem_range_self j)

/-- One positive lower diameter is chosen from the union of the three
actual finite diameter sets; a possibly empty collar set is harmless. -/
theorem fixedCell_diameter_lower_exists (hd : 0 < d) : ∃ cm : ℝ, 0 < cm ∧
    (∀ t : simplicialTopCells G.frameMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.frameMesh.complex t)) ∧
    (∀ t : simplicialTopCells G.capMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.capMesh.complex t)) ∧
    (∀ t : simplicialTopCells G.collarMesh.complex,
      cm ≤ Metric.diam (simplicialTopCellHull G.collarMesh.complex t)) := by
  let S := (G.frameMesh.diameterValues ∪ G.capMesh.diameterValues) ∪ G.collarMesh.diameterValues
  have hfinite : S.Finite :=
    (G.frameMesh.diameterValues_finite.union G.capMesh.diameterValues_finite).union
      G.collarMesh.diameterValues_finite
  have hne : S.Nonempty := by
    obtain ⟨x,hx⟩ := G.capMesh.diameterValues_nonempty G.parentNonempty
    exact ⟨x,Or.inl (Or.inr hx)⟩
  have hpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    rcases hr with (hr | hr) | hr
    · obtain ⟨s,rfl⟩ := hr
      exact topCellHull_diameter_pos hd _ s
    · obtain ⟨s,rfl⟩ := hr
      exact topCellHull_diameter_pos hd _ s
    · obtain ⟨s,rfl⟩ := hr
      exact topCellHull_diameter_pos hd _ s
  obtain ⟨cm,hcm⟩ := hfinite.isCompact.exists_isLeast hne
  exact ⟨cm,hpos cm hcm.1,
    fun t => hcm.2 (Or.inl (Or.inl (mem_range_self t))),
    fun t => hcm.2 (Or.inl (Or.inr (mem_range_self t))),
    fun t => hcm.2 (Or.inr (mem_range_self t))⟩

theorem fixedMesh_shape_exists (hd : 0 < d) : ∃ κ : ℝ, 0 < κ ∧
    G.frameMesh.ShapeBound κ ∧ G.capMesh.ShapeBound κ ∧ G.collarMesh.ShapeBound κ := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨r,⟨t,ht⟩⟩ := G.capMesh.diameterValues_nonempty G.parentNonempty
  let b := physicalTopCellBasis G.capMesh.complex t
  obtain ⟨κf,hκf,hf⟩ := exists_finite_complex_full_face_shape_bound b
    G.frameMesh.complex G.frameMesh.finite_faces
  obtain ⟨κc,hκc,hc⟩ := exists_finite_complex_full_face_shape_bound b
    G.capMesh.complex G.capMesh.finite_faces
  obtain ⟨κl,hκl,hl⟩ := exists_finite_complex_full_face_shape_bound b
    G.collarMesh.complex G.collarMesh.finite_faces
  let κ := max κf (max κc κl)
  have hκf' : κf ≤ κ := le_max_left _ _
  have hκc' : κc ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hκl' : κl ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨κ,hκf.trans_le hκf',?_,?_,?_⟩
  · intro s
    exact ⟨(hf s.val s.property.1 s.property.2).1,
      (hf s.val s.property.1 s.property.2).2.trans hκf'⟩
  · intro s
    exact ⟨(hc s.val s.property.1 s.property.2).1,
      (hc s.val s.property.1 s.property.2).2.trans hκc'⟩
  · intro s
    exact ⟨(hl s.val s.property.1 s.property.2).1,
      (hl s.val s.property.1 s.property.2).2.trans hκl'⟩

/-- Uniform physical geometry for every finite depth, with a matching
terminal-cell upper bound for the actual minimum and the whole collar.
Neither extreme is defined from a nominal generation parameter. -/
theorem completedMesh_uniform_metrics (hd : 0 < d) :
    ∃ κ cm τ : ℝ, 0 < κ ∧ 0 < cm ∧ 0 < τ ∧ τ < 1 ∧
      (∀ n, (G.completedMesh n).ShapeBound κ) ∧
      (∀ n, cm*τ^n ≤ (G.completedMesh n).minDiameter ∧
        (G.completedMesh n).minDiameter ≤ τ^n*G.capMesh.minDiameter) ∧
      ∀ n m, traceFaceSets (G.completedMesh n) (frontier (G.outer : Set (E d))) =
        traceFaceSets (G.completedMesh m) (frontier (G.outer : Set (E d))) := by
  obtain ⟨κ,hκ,hf,hc,hl⟩ := G.fixedMesh_shape_exists hd
  obtain ⟨cm,hcm,hdf,hdc,hdl⟩ := G.fixedCell_diameter_lower_exists hd
  obtain ⟨τ,i₀,hτ,hτone,hi₀,hratio⟩ := G.child_ratio_minimum
  obtain ⟨t,ht⟩ := (G.capMesh.minDiameter_isLeast G.parentNonempty).1
  refine ⟨κ,cm,τ,hκ,hcm,hτ,hτone,G.completedMesh_shape hd κ hf hc hl,?_,
    G.completedMesh_boundary_eq⟩
  intro n
  refine ⟨G.completedMesh_minDiameter_lower cm τ hcm.le hτ.le hτone.le hratio hdf hdc hdl n,?_⟩
  have h := G.completedMesh_min_le_terminal n (fun _ => i₀) t
  simpa only [wordWeight,hi₀,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht] using h

theorem completedMesh_minDiameter_pos (hd : 0 < d) (n : ℕ) :
    0 < (G.completedMesh n).minDiameter := by
  obtain ⟨κ,cm,τ,hκ,hcm,hτ,hτone,hshape,hmin,hboundary⟩ :=
    G.completedMesh_uniform_metrics hd
  exact (mul_pos hcm (pow_pos hτ n)).trans_le (hmin n).1

end PhysicalFrameGeometry
end RitzPk
