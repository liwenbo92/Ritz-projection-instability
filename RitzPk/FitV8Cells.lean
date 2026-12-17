import RitzPk.FitV8Center

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set
open scoped Classical
variable {d a N : ℕ}

def gridCell (h : Large d N) (r : ℕ) (hr : r ≤ 2) :=
  gridCellBasis N h.pos (address h r hr) (Equiv.refl _)

theorem exact_cell (h : Large d (2^a)) (r : ℕ) (hr : r ≤ 2) :
    half (2^a) '' convexHull ℝ (range (gridCell h r hr)) = target d (a+1) r := by
  let N := 2^a
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hd : dyadic (a+1) = 1 / (2 * (N:ℝ)) := by
    simp only [N,dyadic,pow_succ,one_div,inv_pow,Nat.cast_pow,Nat.cast_ofNat]
    ring
  let v := address h r hr
  have hloc (y : Point d) : half N y = site (a+1) r (localGridCoordinates v y) := by
    funext i
    have hi : ((v i).val : ℝ) = (z N i : ℝ) + r := Nat.cast_add _ _
    simp only [half,o,site,hd,localGridCoordinates,hi,show 2^a = N from rfl]
    field_simp
    ring
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨localGridCoordinates v y,(mem_gridCell_iff_localOrdered N h.pos v _ y).mp hy,
      (hloc y).symm⟩
  · rintro ⟨y,hy,rfl⟩
    let w : Point d := fun i => ((v i).val + y i) / N
    have hw : localGridCoordinates v w = y := by
      funext i
      change (N:ℝ) * (((v i).val + y i) / N) - (v i).val = y i
      rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel_left]
    refine ⟨w,(mem_gridCell_iff_localOrdered N h.pos v _ w).mpr ?_,(hloc w).trans ?_⟩
    · rwa [hw]
    · rw [hw]

theorem both_cells (h : Large d (2^a)) :
    ∃ (K : Geometry.SimplicialComplex ℝ (Point d)) (c : ℕ → Set (Point d)),
      K = orderedGridReferenceComplex (2^a) h.pos ∧ K.space = P d ∧ K.faces.Finite ∧
      (∀ r ≤ 2, ∃ s ∈ K.faces, s.card = d+1 ∧
        c r = convexHull ℝ (s : Set (Point d))) ∧
      half (2^a) '' c 0 = target d (a+1) 0 ∧
      half (2^a) '' c 2 = target d (a+1) 2 := by
  let c := fun r => convexHull ℝ (range (gridCell h (min r 2) (min_le_right _ _)))
  refine ⟨_,c,rfl,orderedGridReferenceComplex_space _ _,orderedGridReferenceComplex_finite_faces _ _,
    ?_,exact_cell h 0 (by decide),exact_cell h 2 (by decide)⟩
  intro r hr
  refine ⟨basisCellVertices (gridCell h r hr),
    orderedGridReferenceComplex_cell_mem_faces _ _ _ _ (valid h r hr),?_,?_⟩
  · letI : DecidableEq (Point d) := fun a b => Classical.propDecidable (a = b)
    unfold basisCellVertices
    exact (Finset.card_image_of_injective _ (gridCell h r hr).ind.injective).trans
      (Finset.card_univ.trans (Fintype.card_fin _))
  · rw [coe_basisCellVertices]
    simp only [c,min_eq_left hr]

theorem nesting (m a r : ℕ) :
    site m 0 '' target d a r = target d (m+a) r := by
  unfold target
  rw [image_image]
  congr 1
  funext x i
  simp only [site,dyadic,pow_add,Nat.cast_zero]
  ring

theorem separate (hd : 0 < d) {i j : ℕ} (h : i < j) :
    Disjoint (target d i 2) (target d j 2) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  let l : Fin d := ⟨d-1,by omega⟩
  have hl : p l < 1 := lt_of_le_of_lt (p_bounds l).2 (sub_lt_self _ (by positivity))
  have hy' : 2 + y l - p l ≤ 3 - p l := by linarith [(hy.1 l).2]
  have hxy : dyadic j * (2 + y l - p l) < dyadic i * (2 + x l - p l) := by
    calc
      _ ≤ dyadic (i+1) * (3 - p l) := mul_le_mul (dyadic_le_of_le h) hy'
        (by linarith [(hy.1 l).1]) (dyadic_pos _).le
      _ = dyadic i * ((3-p l)/2) := by unfold dyadic; rw [pow_succ]; ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith [(hx.1 l).1]) (dyadic_pos i)
  have hh := congrFun he l
  simp only [site,Nat.cast_ofNat] at hh
  linarith

theorem all_large (d : ℕ) : ∃ a₀, ∀ a : ℕ, a₀ ≤ a → Large d (2^a) := by
  refine ⟨4*(d+1)+1,fun a ha => ha.trans ?_⟩
  exact (Nat.lt_two_pow_self).le

end RitzPk.FitV8.Step
