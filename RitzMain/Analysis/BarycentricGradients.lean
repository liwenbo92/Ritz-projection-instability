import RitzMain.Analysis.AffineCellEnergy
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
Actual Euclidean gradients of barycentric affine coordinates.

Every coordinate is the literal Mathlib AffineBasis.coord affine map, and
its gradient is the actual Riesz vector of its continuous linear part.
The edge pairings, zero sum, affine interpolation and nodal-gradient
expansions follow from the affine basis identities. The physical-cell
energies are literal Lebesgue integrals and use the proved weak-gradient
identification when the functions belong to the genuine H01 closure.

Nodal values are taken only for actual affine maps. No point evaluation
of an arbitrary H01 or L2 class, stored matrix, or full instability claim
is introduced here.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal BigOperators

variable {d : ℕ}

/-- The defining Riesz identity, for the actual affine linear part. -/
theorem affineRieszGradient_inner (a : E d →ᵃ[ℝ] ℝ) (v : E d) :
    inner ℝ (affineRieszGradient a) v = a.linear v := by
  unfold affineRieszGradient
  exact InnerProductSpace.toDual_symm_apply

theorem affineRieszGradient_inner_sub (a : E d →ᵃ[ℝ] ℝ) (x y : E d) :
    inner ℝ (affineRieszGradient a) (x - y) = a x - a y := by
  rw [affineRieszGradient_inner]
  simpa only [vsub_eq_sub] using a.linearMap_vsub x y

/-- The actual Riesz gradient commutes with finite linear combinations
of actual affine maps. No differentiation or energy identity is assumed. -/
theorem affineRieszGradient_sum_smul {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (a : ι → E d →ᵃ[ℝ] ℝ) :
    affineRieszGradient (∑ i ∈ s, c i • a i) =
      ∑ i ∈ s, c i • affineRieszGradient (a i) := by
  let L : (E d →ᵃ[ℝ] ℝ) →ₗ[ℝ] (E d →ₗ[ℝ] ℝ) :=
    (LinearMap.snd ℝ ℝ (E d →ₗ[ℝ] ℝ)).comp
      (AffineMap.toConstProdLinearMap ℝ).toLinearMap
  apply ext_inner_right ℝ
  intro v
  rw [affineRieszGradient_inner, sum_inner]
  simp_rw [real_inner_smul_left, affineRieszGradient_inner]
  change L (∑ i ∈ s, c i • a i) v = ∑ i ∈ s, c i * L (a i) v
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem affine_sum_smul_apply {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (a : ι → E d →ᵃ[ℝ] ℝ) (x : E d) :
    (∑ i ∈ s, c i • a i) x = ∑ i ∈ s, c i * a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, AffineMap.coe_add, Pi.add_apply,
      AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]

/-- The literal Riesz gradient of the actual barycentric affine coordinate. -/
def barycentricGradient (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (i : Fin (d + 1)) : E d := affineRieszGradient (b.coord i)

theorem barycentricGradient_eq_gradient (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (i : Fin (d + 1)) (x : E d) :
    gradient (b.coord i) x = barycentricGradient b i :=
  affine_gradient_eq_riesz (b.coord i) x

/-- Edge pairings are exactly the two Kronecker coordinate values. -/
theorem barycentricGradient_inner_edge (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (i j k : Fin (d + 1)) :
    inner ℝ (barycentricGradient b i) (b j - b k) =
      (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
  change inner ℝ (affineRieszGradient (b.coord i)) (b j - b k) = _
  rw [affineRieszGradient_inner_sub, b.coord_apply, b.coord_apply]

theorem sum_barycentricGradient (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    ∑ i, barycentricGradient b i = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [sum_inner, inner_zero_left]
  calc
    ∑ i, inner ℝ (barycentricGradient b i) v =
        ∑ i, (b.coord i v - b.coord i 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [sub_zero, barycentricGradient] using
        affineRieszGradient_inner_sub (b.coord i) v 0
    _ = 0 := by
      rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]

/-- Actual affine interpolation from actual affine nodal values. -/
theorem affine_apply_eq_sum_barycentric (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    a x = ∑ i, a (b i) * b.coord i x := by
  calc
    a x = a (Finset.univ.affineCombination ℝ b (fun i => b.coord i x)) := by
      rw [b.affineCombination_coord_eq_self]
    _ = Finset.univ.affineCombination ℝ (a ∘ b) (fun i => b.coord i x) :=
      Finset.univ.map_affineCombination b _ (b.sum_coord_apply_eq_one x) a
    _ = ∑ i, a (b i) * b.coord i x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Function.comp_apply, smul_eq_mul, mul_comm]

theorem affine_eq_sum_barycentric (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (a : E d →ᵃ[ℝ] ℝ) : a = ∑ i, a (b i) • b.coord i := by
  apply AffineMap.ext
  intro x
  rw [affine_sum_smul_apply]
  exact affine_apply_eq_sum_barycentric b a x

theorem affineRieszGradient_eq_sum_barycentric
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a : E d →ᵃ[ℝ] ℝ) :
    affineRieszGradient a = ∑ i, a (b i) • barycentricGradient b i := by
  calc
    affineRieszGradient a = affineRieszGradient (∑ i, a (b i) • b.coord i) :=
      congrArg affineRieszGradient (affine_eq_sum_barycentric b a)
    _ = ∑ i, a (b i) • barycentricGradient b i :=
      affineRieszGradient_sum_smul Finset.univ (fun i => a (b i)) b.coord

theorem gradient_affine_eq_sum_barycentric
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    gradient a x = ∑ i, a (b i) • barycentricGradient b i := by
  rw [affine_gradient_eq_riesz]
  exact affineRieszGradient_eq_sum_barycentric b a

/-- The coordinate-cell product is genuinely integrable, and its actual
Lebesgue integral is the physical volume times the gradient pairing. -/
theorem barycentric_coord_cell_energy_with_guards
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (i j : Fin (d + 1)) :
    IntegrableOn (fun x => inner ℝ (gradient (b.coord i) x) (gradient (b.coord j) x))
      (convexHull ℝ (range b)) volume ∧
      (∫ x in convexHull ℝ (range b),
          inner ℝ (gradient (b.coord i) x) (gradient (b.coord j) x)) =
        volume.real (convexHull ℝ (range b)) *
          inner ℝ (barycentricGradient b i) (barycentricGradient b j) := by
  have heq : (fun x => inner ℝ (gradient (b.coord i) x) (gradient (b.coord j) x)) =
      (fun _x : E d => inner ℝ (barycentricGradient b i) (barycentricGradient b j)) := by
    funext x
    rw [barycentricGradient_eq_gradient, barycentricGradient_eq_gradient]
  have hfinite : volume (convexHull ℝ (range b)) ≠ ∞ :=
    ((finite_range b).isCompact_convexHull ℝ).isBounded.measure_lt_top.ne
  constructor
  · rw [heq]
    exact integrableOn_const hfinite
  · rw [heq]
    simp only [setIntegral_const, smul_eq_mul]

theorem barycentric_coord_cell_energy
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (i j : Fin (d + 1)) :
    (∫ x in convexHull ℝ (range b),
        inner ℝ (gradient (b.coord i) x) (gradient (b.coord j) x)) =
      volume.real (convexHull ℝ (range b)) *
        inner ℝ (barycentricGradient b i) (barycentricGradient b j) :=
  (barycentric_coord_cell_energy_with_guards b i j).2

/-- Genuine H01 affine restrictions have the literal physical cell energy
of their nodal gradient expansions; no H01 point evaluation is used. -/
theorem H01_affine_basis_cell_energy (Ω : TopologicalSpace.Opens (E d))
    (u v : H01 Ω) (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (a c : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict (convexHull ℝ (range b))] a)
    (hc : H01_value Ω v =ᵐ[volume.restrict (convexHull ℝ (range b))] c) :
    (∫ x in convexHull ℝ (range b),
        inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
      volume.real (convexHull ℝ (range b)) *
        inner ℝ (∑ i, a (b i) • barycentricGradient b i)
          (∑ i, c (b i) • barycentricGradient b i) := by
  rw [H01_affine_cell_energy Ω u v _ (convex_convexHull ℝ _)
    ((finite_range b).isCompact_convexHull ℝ).isBounded a c ha hc]
  rw [affineRieszGradient_eq_sum_barycentric b a, affineRieszGradient_eq_sum_barycentric b c]

end RitzMain.Analysis.Sobolev
