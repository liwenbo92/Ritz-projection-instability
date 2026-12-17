import RitzPk.Polynomial.FaceTrace

/-! Simultaneous simplex boundary extension at the homogeneous barycentric
coefficient level. Each face excludes one barycentric vertex. Compatible
coefficient data extend with zero *interior* coefficients; the polynomial
basis/unisolvence and face coefficient identification are separate producer
lemmas, not assumptions that arbitrary face traces are compatible. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev (E)
open scoped BigOperators
abbrev BaryIndex (d k : ℕ) := {a : Fin (d+1) → Fin (k+1) // ∑ i, (a i : ℕ) = k}
abbrev BaryFaceIndex (d k : ℕ) (i : Fin (d+1)) := {a : BaryIndex d k // (a.val i : ℕ) = 0}

structure CompatibleBoundaryCoefficients (d k : ℕ) where
  data : ∀ i : Fin (d+1), BaryFaceIndex d k i → ℝ
  compatible : ∀ (a : BaryIndex d k) (i j : Fin (d+1))
    (hi : (a.val i : ℕ) = 0) (hj : (a.val j : ℕ) = 0), data i ⟨a,hi⟩ = data j ⟨a,hj⟩

/-- The extension retains every prescribed face coefficient, including
intersections. Only coefficients not prescribed by any face are zero. -/
def CompatibleBoundaryCoefficients.extend {d k : ℕ} (B : CompatibleBoundaryCoefficients d k) : BaryIndex d k → ℝ := by
  classical
  intro a
  exact if h : ∃ i, (a.val i : ℕ) = 0 then B.data h.choose ⟨a,h.choose_spec⟩ else 0

theorem CompatibleBoundaryCoefficients.extend_face {d k : ℕ} (B : CompatibleBoundaryCoefficients d k)
    (i : Fin (d+1)) (a : BaryFaceIndex d k i) : B.extend a.val = B.data i a := by
  classical
  unfold extend
  rw [dif_pos ⟨i,a.property⟩]
  exact B.compatible a.val _ i _ a.property

theorem CompatibleBoundaryCoefficients.extend_interior {d k : ℕ} (B : CompatibleBoundaryCoefficients d k)
    (a : BaryIndex d k) (h : ∀ i, (a.val i : ℕ) ≠ 0) : B.extend a = 0 := by
  classical
  unfold extend
  exact dif_neg (by rintro ⟨i,hi⟩; exact h i hi)

/-- The remaining polynomial coordinate bridge. The basis consists of
all monomials in affine barycentric functions with sum of exponents k;
proof of span via homogenization using Σλ=1, dimension/independence via
restriction to simplex interior. This data is not asserted to exist here. -/
structure BarycentricBasisGate (d k : ℕ) where
  basisMap : (BaryIndex d k → ℝ) ≃ₗ[ℝ] totalDegreeSpace d k
  bary : Fin (d+1) → E d → ℝ
  evaluation : ∀ c x, (basisMap c).val x = ∑ a, c a * ∏ i, (bary i x)^(a.val i : ℕ)
  unity : ∀ x, ∑ i, bary i x = 1
  affine : ∀ i, bary i ∈ totalDegreeSpace d 1

/-- Once the actual homogeneous basis is supplied, the simultaneous
extension is an entire polynomial, agreeing with each prescribed face
polynomial on the corresponding zero-barycentric hyperplane. -/
theorem extend_boundary_polynomial {d k : ℕ} (G : BarycentricBasisGate d k)
    (B : CompatibleBoundaryCoefficients d k) (i : Fin (d+1)) (x : E d) (hx : G.bary i x = 0) :
    (G.basisMap B.extend).val x = ∑ a : BaryIndex d k,
      (if hi : (a.val i : ℕ) = 0 then B.data i ⟨a,hi⟩ else 0) * ∏ j, (G.bary j x)^(a.val j : ℕ) := by
  rw [G.evaluation]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hi : (a.val i : ℕ) = 0
  · rw [dif_pos hi,B.extend_face i ⟨a,hi⟩]
  · rw [dif_neg hi,zero_mul]
    have hz : (∏ j, (G.bary j x)^(a.val j : ℕ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hx,zero_pow hi]
    rw [hz,mul_zero]
end RitzPk
