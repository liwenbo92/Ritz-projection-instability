import RitzPk.Completion.Geometry.ChamberGluing

/-!
# A two-clock filling of a single ordered parent

The full fine ordered grid is unchanged on every proper face. Two
different translated copies of the same ordered parent are retained at
the coarse scale. They are disjoint even as closed cells. The uniform
estimates apply to all the full faces in the very same filling.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set Metric
open RitzMain.Analysis.ScaleSelection
open Transition (Point Addr Mesh Cell Order box cell scale basis standard count_pos
  cell_subset UsesCenters)
open scoped Classical

variable {d a b : ℕ} {K : Mesh d}

structure Filling (a b : ℕ) (K : Mesh d) : Prop where
  space : K.space = base d
  finite : K.faces.Finite
  rim : restrictComplex K (frontier (base d)) = restrictComplex (fine d b) (frontier (base d))
  centers : UsesCenters a b K
  deep : ∀ v : Addr d a, Deep v 8 → ∀ σ : Order d, basisCellVertices (basis v σ) ∈ K.faces

theorem exists_filling (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∃ K : Mesh d, Filling a b K := by
  choose A hA using fun k => fill d a b k
  let K := restrictComplex (assembled hA) (base d)
  refine ⟨K,ordered_cover hab hA,restrictComplex_finite_faces _ _ (assembled_finite hA),?_,?_,?_⟩
  · have hf : frontier (base d) ⊆ base d := (base_closed d).frontier_subset
    unfold K
    rw [fine_eq,restrictComplex_nested_of_subset _ hf,restrictComplex_nested_of_subset _ hf]
    exact assembled_rim hab hA
  · exact fun s hs hc => assembled_centers hA s hs.1 hc
  · intro v hd σ
    have hv : Leaf a b v :=
      ⟨le_rfl,hab,Or.inr (fun x hx => (hd x hx).mono (by norm_num)),Or.inl rfl⟩
    have hV : (basisCellVertices (basis v σ) : Cell d) = range (basis v σ) :=
      coe_basisCellVertices _
    refine ⟨kept_mem hA hv (Or.inr hd) σ (basisCellVertices_nonempty _) hV.subset,?_⟩
    intro x hx
    have hxv := cell_subset v σ (subset_convexHull ℝ _ (hV.subset hx))
    exact interior_subset ((hd x hxv).mono (by norm_num : (4:ℝ) ≤ 8)).inside

theorem Filling.trace (H : Filling a b K) {S : Cell d} (hs : S ⊆ frontier (base d)) :
    restrictComplex K S = restrictComplex (fine d b) S := by
  rw [← restrictComplex_nested_of_subset K hs,H.rim,restrictComplex_nested_of_subset _ hs]

theorem Filling.proper_face (H : Filling a b K) (I : Set (Fin (d+1))) (hi : I ≠ univ) :
    restrictComplex K (convexHull ℝ (chainBasis (Equiv.refl (Fin d)) '' I)) =
      restrictComplex (fine d b) (convexHull ℝ (chainBasis (Equiv.refl (Fin d)) '' I)) := by
  apply H.trace
  rw [base_hull]
  exact proper_exposed_subset_frontier (simplex_vertex_face_isExposed _ I)
    (simplex_vertex_face_ne_whole _ I hi)

theorem Filling.full_cover (H : Filling a b K) :
    base d = ⋃ t ∈ {t ∈ K.faces | t.card = d+1}, convexHull ℝ (t : Cell d) := by
  rw [← H.space]
  exact simplex_filling_space_eq_union_full_faces (chainBasis (Equiv.refl (Fin d)))
    K H.finite (H.space.trans (base_hull d))

theorem Filling.pure (H : Filling a b K) {s : Finset (Point d)} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = d+1 :=
  simplex_filling_face_contained_full_face (chainBasis (Equiv.refl (Fin d))) K
    H.finite (H.space.trans (base_hull d)) hs

/-- Coordinates are ordered from high to low with a gap of 16 units.
The offsets of the two slots differ by 3 in every coordinate. -/
def slot (d : ℕ) {a : ℕ} (ha : 16*(d+1) ≤ 2^a) (t : Bool) : Addr d a :=
  fun i => ⟨16*(d-i.val) + (if t then 3 else 0), by split <;> omega⟩

theorem slot_deep (d : ℕ) {a : ℕ} (ha : 16*(d+1) ≤ 2^a) (t : Bool) :
    Deep (slot d ha t) 8 := by
  intro x hx
  constructor
  · intro i
    have hlo : 8 ≤ (slot d ha t i).val := by
      dsimp only [slot]
      split <;> omega
    have hhi : (slot d ha t i).val+1+8 ≤ 2^a := by
      dsimp only [slot]
      split <;> omega
    have h1 : (8:ℝ) ≤ slot d ha t i := by exact_mod_cast hlo
    have h2 : (slot d ha t i : ℝ)+1+8 ≤ scale a := by unfold scale; exact_mod_cast hhi
    exact ⟨h1.trans (hx i).1,by linarith only [h2,(hx i).2]⟩
  · intro i j hij
    have hgap : (slot d ha t j).val+1+8 ≤ (slot d ha t i).val := by
      dsimp only [slot]
      split <;> omega
    have h : (slot d ha t j : ℝ)+1+8 ≤ slot d ha t i := by exact_mod_cast hgap
    linarith only [(hx i).1,(hx j).2,h]

theorem slot_inside (d : ℕ) {a : ℕ} (ha : 16*(d+1) ≤ 2^a) (t : Bool) :
    box (slot d ha t) ⊆ interior (base d) :=
  fun x hx => ((slot_deep d ha t x hx).mono (by norm_num : (4:ℝ) ≤ 8)).inside

theorem slot_disjoint (hd : 0 < d) (ha : 16*(d+1) ≤ 2^a) :
    Disjoint (box (slot d ha false)) (box (slot d ha true)) := by
  let i : Fin d := ⟨0,hd⟩
  have hdif : (slot d ha true i).val = (slot d ha false i).val + 3 := by simp [slot]
  have he : (slot d ha true i : ℝ) = (slot d ha false i : ℝ)+3 := by exact_mod_cast hdif
  apply disjoint_left.mpr
  intro x hx hy
  linarith only [he,(hx i).2,(hy i).1]

theorem slot_formula (d : ℕ) {a : ℕ} (ha : 16*(d+1) ≤ 2^a) (t : Bool) (j : Fin (d+1)) :
    basis (slot d ha t) (Equiv.refl (Fin d)) j =
      gridOrigin (slot d ha t) + dyadic a • chainBasis (Equiv.refl (Fin d)) j := by
  rw [← Transition.inv_scale]
  exact gridCellBasis_apply (2^a) (count_pos a) (slot d ha t) (Equiv.refl (Fin d)) j

theorem slot_ne (hd : 0 < d) (ha : 16*(d+1) ≤ 2^a) :
    basisCellVertices (basis (slot d ha false) (Equiv.refl (Fin d))) ≠
      basisCellVertices (basis (slot d ha true) (Equiv.refl (Fin d))) := by
  let V := fun t : Bool => basis (slot d ha t) (Equiv.refl (Fin d))
  have hi (t : Bool) : (basisCellVertices (V t) : Cell d) ⊆ box (slot d ha t) := by
    rw [coe_basisCellVertices]
    exact (subset_convexHull ℝ _).trans (cell_subset _ _)
  intro he
  obtain ⟨x,hx⟩ := basisCellVertices_nonempty (V false)
  have hx' : x ∈ basisCellVertices (V true) := by
    change x ∈ basisCellVertices (basis (slot d ha true) (Equiv.refl (Fin d)))
    rw [← he]
    exact hx
  exact disjoint_left.mp (slot_disjoint hd ha) (hi false hx) (hi true hx')

theorem Filling.slot_mem (H : Filling a b K) (ha : 16*(d+1) ≤ 2^a) (t : Bool) :
    basisCellVertices (basis (slot d ha t) (Equiv.refl (Fin d))) ∈ K.faces :=
  H.deep _ (slot_deep d ha t) _

open RitzMain.Geometry

theorem uniform_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (e : Point d ≃L[ℝ] F) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b (K : Mesh d), Filling a b K →
      ∀ s ∈ K.faces, s.card = d+1 →
        dyadic b * M⁻¹ ≤ physicalInradius (Transition.carrier e s) ∧
        dyadic b * M⁻¹ ≤ diam (Transition.carrier e s) ∧
        diam (Transition.carrier e s) ≤ dyadic a * M ∧
        diam (Transition.carrier e s) / physicalInradius (Transition.carrier e s) ≤ M^2 := by
  obtain ⟨M,hM,h⟩ := Transition.uniform_transition_bounds e
  exact ⟨M,hM,fun a b K hK => h a b K hK.centers⟩

end RitzPk.Completion.Geometry.Chamber
