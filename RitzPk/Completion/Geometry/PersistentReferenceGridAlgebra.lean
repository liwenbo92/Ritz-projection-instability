import RitzMain.Geometry.MacroGridShape

/-!
# Birth-coordinate algebra for persistent ordered grids

With the protected antitone cumulative-coordinate convention, increasing
vertex heights give positive coordinate coefficients. Every grid chain
is therefore already ordered by its inherited height. Its cumulative
chart is a translation plus a positive scalar times a coordinate
permutation. Composition preserves that exact form, so later descendants
are compared with their birth chart once, rather than multiplying shape
losses at every refinement. These are actual identities of affine maps.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

variable {d : ℕ}

/-- Coordinates are permuted in the same direction as `chainVertex`. -/
def coordinatePermutation (σ : Equiv.Perm (Fin d)) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := x (σ.symm j)
  invFun x j := x (σ j)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinatePermutation_apply (σ : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (j : Fin d) : coordinatePermutation σ x j = x (σ.symm j) := rfl

theorem coordinatePermutation_chain (σ : Equiv.Perm (Fin d)) (a : Fin (d+1)) :
    coordinatePermutation σ (chainVertex (Equiv.refl (Fin d)) a) = chainVertex σ a := by
  ext j
  simp only [coordinatePermutation_apply, chainVertex, Equiv.refl_symm, Equiv.refl_apply] <;> rfl

theorem norm_coordinatePermutation (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ‖coordinatePermutation σ x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    exact norm_le_pi_norm x (σ.symm j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (coordinatePermutation σ x))).mpr
    intro j
    have h := norm_le_pi_norm (coordinatePermutation σ x) (σ j)
    simpa only [coordinatePermutation_apply, Equiv.symm_apply_apply] using h

/-- An explicit positive similarity in cumulative coordinates. -/
structure CoordinateSimilarity (d : ℕ) where
  scale : ℝ
  scale_pos : 0 < scale
  shift : Fin d → ℝ
  permutation : Equiv.Perm (Fin d)

namespace CoordinateSimilarity

def affine (A : CoordinateSimilarity d) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  AffineMap.const ℝ (Fin d → ℝ) A.shift +
    A.scale • (coordinatePermutation A.permutation).toLinearMap.toAffineMap

@[simp] theorem affine_apply (A : CoordinateSimilarity d) (x : Fin d → ℝ) :
    A.affine x = A.shift + A.scale • coordinatePermutation A.permutation x := rfl

def refl (d : ℕ) : CoordinateSimilarity d :=
  ⟨1, zero_lt_one, 0, Equiv.refl _⟩

def comp (A B : CoordinateSimilarity d) : CoordinateSimilarity d where
  scale := A.scale * B.scale
  scale_pos := mul_pos A.scale_pos B.scale_pos
  shift := A.shift + A.scale • coordinatePermutation A.permutation B.shift
  permutation := B.permutation.trans A.permutation

theorem affine_comp (A B : CoordinateSimilarity d) :
    (A.comp B).affine = A.affine.comp B.affine := by
  ext x j
  change (A.shift j + A.scale * B.shift (A.permutation.symm j)) +
      (A.scale * B.scale) * (x (B.permutation.symm (A.permutation.symm j))) =
    A.shift j + A.scale * (B.shift (A.permutation.symm j) +
      B.scale * x (B.permutation.symm (A.permutation.symm j)))
  ring

theorem affine_sub (A : CoordinateSimilarity d) (x y : Fin d → ℝ) :
    A.affine x - A.affine y =
      A.scale • coordinatePermutation A.permutation (x-y) := by
  ext j
  simp only [affine_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    coordinatePermutation_apply, smul_eq_mul]
  ring

def grid (N : ℕ) (hN : 0 < N) (v : Fin d → Fin N)
    (σ : Equiv.Perm (Fin d)) : CoordinateSimilarity d :=
  ⟨(N : ℝ)⁻¹, gridScale_pos N hN, gridOrigin v, σ⟩

theorem grid_chain (N : ℕ) (hN : 0 < N) (v : Fin d → Fin N)
    (σ : Equiv.Perm (Fin d)) (a : Fin (d+1)) :
    (grid N hN v σ).affine (chainVertex (Equiv.refl (Fin d)) a) =
      gridCellBasis N hN v σ a := by
  rw [affine_apply, coordinatePermutation_chain, gridCellBasis_apply]
  rfl

end CoordinateSimilarity

section Height
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite-chain monotonicity proof avoids any particular library name
for the successor characterization of strict monotonicity on `Fin`. -/
theorem strictMono_of_chain_edges {n : ℕ} (f : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, f i.castSucc < f i.succ) : StrictMono f := by
  have haux : ∀ m : ℕ, ∀ (hm : m < n+1) (i : Fin (n+1)),
      i.val < m → f i < f ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm i hi; omega
    | succ m ih =>
      intro hm i hi
      have hm' : m < n+1 := by omega
      have hm'' : m < n := by omega
      have hs : f ⟨m, hm'⟩ < f ⟨m+1, hm⟩ := h ⟨m, hm''⟩
      by_cases he : i.val = m
      · have hei : i = ⟨m, hm'⟩ := Fin.ext he
        simpa only [hei] using hs
      · exact (ih hm' i (by omega)).trans hs
  intro i j hij
  exact haux j.val j.isLt i hij

theorem height_coordinate_positive
    (b : AffineBasis (Fin (d+1)) ℝ V) (H : V →ᵃ[ℝ] ℝ)
    (hH : StrictMono (H ∘ b)) (j : Fin d) :
    0 < (H.comp (macroReferenceMap b)).linear (Pi.single j 1) := by
  have h := (H.comp (macroReferenceMap b)).linearMap_vsub
    (chainVertex (Equiv.refl (Fin d)) j.succ)
    (chainVertex (Equiv.refl (Fin d)) j.castSucc)
  simp only [vsub_eq_sub, chainVertex_succ_sub_castSucc, Equiv.refl_apply,
    AffineMap.comp_apply, macroReferenceMap_chainVertex] at h
  rw [h]
  exact sub_pos.mpr (hH (by change j.val < j.val+1; omega))

/-- This identity uses the actual protected prefix-chain convention. -/
theorem height_grid_edge
    (b : AffineBasis (Fin (d+1)) ℝ V) (H : V →ᵃ[ℝ] ℝ)
    (N : ℕ) (hN : 0 < N) (v : Fin d → Fin N)
    (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    H (macroGridCellBasis b N hN v σ j.succ) -
        H (macroGridCellBasis b N hN v σ j.castSucc) =
      (N : ℝ)⁻¹ * (H.comp (macroReferenceMap b)).linear (Pi.single (σ j) 1) := by
  have hdiff : gridCellBasis N hN v σ j.succ - gridCellBasis N hN v σ j.castSucc =
      (N : ℝ)⁻¹ • Pi.single (σ j) 1 := by
    rw [gridCellBasis_apply, gridCellBasis_apply]
    calc
      _ = (N : ℝ)⁻¹ • chainVertex σ j.succ -
          (N : ℝ)⁻¹ • chainVertex σ j.castSucc := by abel
      _ = (N : ℝ)⁻¹ •
          (chainVertex σ j.succ - chainVertex σ j.castSucc) := (smul_sub _ _ _).symm
      _ = _ := by rw [chainVertex_succ_sub_castSucc]
  have h := (H.comp (macroReferenceMap b)).linearMap_vsub
    (gridCellBasis N hN v σ j.succ) (gridCellBasis N hN v σ j.castSucc)
  simpa only [vsub_eq_sub, hdiff, map_smul, smul_eq_mul,
    AffineMap.comp_apply, macroGridCellBasis_apply] using h.symm

theorem height_grid_strictMono
    (b : AffineBasis (Fin (d+1)) ℝ V) (H : V →ᵃ[ℝ] ℝ)
    (hH : StrictMono (H ∘ b)) (N : ℕ) (hN : 0 < N)
    (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) :
    StrictMono (H ∘ macroGridCellBasis b N hN v σ) := by
  apply strictMono_of_chain_edges
  intro j
  apply sub_pos.mp
  change 0 < H (macroGridCellBasis b N hN v σ j.succ) -
    H (macroGridCellBasis b N hN v σ j.castSucc)
  rw [height_grid_edge]
  exact mul_pos (gridScale_pos N hN) (height_coordinate_positive b H hH (σ j))

theorem macro_grid_chart (b : AffineBasis (Fin (d+1)) ℝ V)
    (N : ℕ) (hN : 0 < N) (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) :
    macroReferenceMap (macroGridCellBasis b N hN v σ) =
      (macroReferenceMap b).comp (CoordinateSimilarity.grid N hN v σ).affine := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro x ⟨a, rfl⟩
  simp only [chainBasis_apply, macroReferenceMap_chainVertex,
    AffineMap.comp_apply, CoordinateSimilarity.grid_chain, macroGridCellBasis_apply]

/-- A concrete finite descendant of a fixed birth simplex. The constructors
below prove its chart identity from the actual refinement operation. -/
structure BirthDescendant (birth : AffineBasis (Fin (d+1)) ℝ V) where
  basis : AffineBasis (Fin (d+1)) ℝ V
  coordinates : CoordinateSimilarity d
  chart_eq : macroReferenceMap basis = (macroReferenceMap birth).comp coordinates.affine

namespace BirthDescendant

def root (birth : AffineBasis (Fin (d+1)) ℝ V) : BirthDescendant birth where
  basis := birth
  coordinates := CoordinateSimilarity.refl d
  chart_eq := by
    ext x
    simp only [AffineMap.comp_apply, CoordinateSimilarity.affine_apply,
      CoordinateSimilarity.refl, one_smul, zero_add]
    rfl

def refine {birth : AffineBasis (Fin (d+1)) ℝ V} (B : BirthDescendant birth)
    (N : ℕ) (hN : 0 < N) (v : Fin d → Fin N)
    (σ : Equiv.Perm (Fin d)) : BirthDescendant birth where
  basis := macroGridCellBasis B.basis N hN v σ
  coordinates := B.coordinates.comp (CoordinateSimilarity.grid N hN v σ)
  chart_eq := by
    rw [macro_grid_chart, B.chart_eq, CoordinateSimilarity.affine_comp]
    rfl

/-- The birth chart appears once in this exact linear identity. -/
theorem linear_eq {birth : AffineBasis (Fin (d+1)) ℝ V}
    (B : BirthDescendant birth) (z : Fin d → ℝ) :
    macroLinearEquiv B.basis z = B.coordinates.scale •
      macroLinearEquiv birth (coordinatePermutation B.coordinates.permutation z) := by
  calc
    _ = macroReferenceMap B.basis z - macroReferenceMap B.basis 0 := by
      simpa only [macroLinearEquiv_apply, vsub_eq_sub, sub_zero] using
        (macroReferenceMap B.basis).linearMap_vsub z 0
    _ = macroReferenceMap birth (B.coordinates.affine z) -
          macroReferenceMap birth (B.coordinates.affine 0) := by
      rw [B.chart_eq]
      rfl
    _ = (macroReferenceMap birth).linear
          (B.coordinates.affine z - B.coordinates.affine 0) := by
      simpa only [vsub_eq_sub] using
        ((macroReferenceMap birth).linearMap_vsub _ _).symm
    _ = _ := by
      rw [CoordinateSimilarity.affine_sub, sub_zero, map_smul]
      rfl

/-- Descendants inherit the same birth condition ratio. Only their one
accumulated scalar changes; no product of intermediate shape constants
occurs in either inequality. -/
theorem linear_bounds {birth : AffineBasis (Fin (d+1)) ℝ V}
    (B : BirthDescendant birth) {m M : ℝ}
    (hbirth : ∀ z, m * ‖z‖ ≤ ‖macroLinearEquiv birth z‖ ∧
      ‖macroLinearEquiv birth z‖ ≤ M * ‖z‖) (z : Fin d → ℝ) :
    (B.coordinates.scale*m) * ‖z‖ ≤ ‖macroLinearEquiv B.basis z‖ ∧
      ‖macroLinearEquiv B.basis z‖ ≤ (B.coordinates.scale*M) * ‖z‖ := by
  rw [linear_eq, norm_smul, Real.norm_eq_abs, abs_of_pos B.coordinates.scale_pos]
  have h := hbirth (coordinatePermutation B.coordinates.permutation z)
  rw [norm_coordinatePermutation] at h
  constructor
  · simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left h.1 B.coordinates.scale_pos.le
  · simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left h.2 B.coordinates.scale_pos.le

end BirthDescendant
end Height
end RitzPk.Completion.Geometry.PersistentReference
