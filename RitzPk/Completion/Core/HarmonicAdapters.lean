import RitzPk.Certificates.PolynomialPairObservation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

variable {d k : ℕ}

/-- Two actual harmonic polynomials with the same values on the whole
frontier of a bounded nonempty open set are the same ambient polynomial.
The result does not identify the open set with the interior of its closure. -/
theorem harmonicPolynomial_eq_of_frontier_bounded
    (hd : 0 < d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (P Q : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0)
    (hLapQ : polynomialLaplacian Q.val = 0)
    (hb : ∀ x ∈ frontier (Ω : Set (E d)), P.val x = Q.val x) :
    P = Q := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact harmonic_polynomial_zero_of_frontier_bounded hd Ω hΩ hne
    ((totalDegreeSpace d k).sub_mem P.property Q.property)
    (by rw [polynomialLaplacian_sub P.property Q.property,
      hLapP, hLapQ, sub_zero])
    (by
      intro x hx
      change P.val x - Q.val x = 0
      exact sub_eq_zero.mpr (hb x hx))

/-- The true forward similarity pullback remains harmonic after its
literal child-anchor subtraction. The rotation and positive ratio are the
ones in `F`; they are handled by the recovered Frechet chain-rule proof. -/
theorem anchoredSimilarity_harmonic
    (F : ChildSimilarity d) (anchor : E d) (P : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0) :
    polynomialLaplacian
      ((fun x => P.val (F.apply x)) -
        (fun _ => P.val (F.apply anchor))) = 0 := by
  have hcomp : polynomialLaplacian (fun x => P.val (F.apply x)) = 0 :=
    polynomialLaplacian_comp_child F P.property hLapP
  have hmem : (fun x => P.val (F.apply x)) ∈ totalDegreeSpace d k :=
    totalDegree_comp_affine P.property F.affineMap
  rw [polynomialLaplacian_sub hmem (const_mem d k _),
    hcomp, polynomialLaplacian_const, sub_zero]

/-- Harmonicity of the complete finite physical aggregate. All weights
may have either sign, and every child retains its own anchor value. -/
theorem anchoredSimilaritySum_harmonic
    {ι : Type*} [Fintype ι]
    (F : ι → ChildSimilarity d) (w : ι → ℝ)
    (anchor : E d) (P : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0) :
    polynomialLaplacian
      (∑ i, w i • ((fun x => P.val ((F i).apply x)) -
        (fun _ => P.val ((F i).apply anchor)))) = 0 := by
  classical
  apply polynomialLaplacian_sum (k := k)
  · intro i
    exact (totalDegreeSpace d k).smul_mem _
      ((totalDegreeSpace d k).sub_mem
        (totalDegree_comp_affine P.property (F i).affineMap)
        (const_mem d k _))
  · intro i
    have hmem : (fun x => P.val ((F i).apply x)) ∈ totalDegreeSpace d k :=
      totalDegree_comp_affine P.property (F i).affineMap
    rw [polynomialLaplacian_smul _ ((totalDegreeSpace d k).sub_mem hmem (const_mem d k _)),
      anchoredSimilarity_harmonic (F i) anchor P hLapP, smul_zero]

end RitzPk.Completion
