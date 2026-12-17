import RitzPk.Polynomial.CoefficientUniqueness
import RitzPk.Polynomial.SemanticExamples

/-! Complete restriction and right inverse on one affine reference face.
The section must be an actual affine retraction. The theorem does not
assert simultaneous compatibility of arbitrary independently chosen
face values. The latter is a separate whole-boundary assembly problem. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators
variable {d e k : ℕ}

def polynomialTrace (A : E e →ᵃ[ℝ] E d) :
    totalDegreeSpace d k →ₗ[ℝ] totalDegreeSpace e k where
  toFun p := ⟨fun x => p.val (A x), totalDegree_comp_affine p.property A⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

@[simp] theorem polynomialTrace_apply (A : E e →ᵃ[ℝ] E d)
    (p : totalDegreeSpace d k) (x : E e) :
    (polynomialTrace A p).val x = p.val (A x) := rfl

theorem polynomialTrace_section (A : E e →ᵃ[ℝ] E d) (B : E d →ᵃ[ℝ] E e)
    (hBA : ∀ x, B (A x) = x) :
    Function.RightInverse (polynomialTrace B : totalDegreeSpace e k → totalDegreeSpace d k)
      (polynomialTrace A : totalDegreeSpace d k → totalDegreeSpace e k) := by
  intro p
  apply Subtype.ext
  funext x
  simp only [polynomialTrace_apply, hBA]

theorem polynomialTrace_surjective (A : E e →ᵃ[ℝ] E d) (B : E d →ᵃ[ℝ] E e)
    (hBA : ∀ x, B (A x) = x) : Function.Surjective
      (polynomialTrace A : totalDegreeSpace d k → totalDegreeSpace e k) :=
  (polynomialTrace_section (k := k) A B hBA).surjective

theorem polynomialTrace_eq_of_eqOn_faceInterior (A : E e →ᵃ[ℝ] E d)
    (p q : totalDegreeSpace d k) {U : Set (E e)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, p.val (A x) = q.val (A x)) : polynomialTrace A p = polynomialTrace A q := by
  apply Subtype.ext
  exact totalDegree_eq_of_eqOn_open (totalDegree_comp_affine p.property A)
    (totalDegree_comp_affine q.property A) hU hne h

/-- Endpoint-zero block on a one-dimensional reference interval. Define
by actual conditions, not by Nat truncation of k-2. -/
def endpointZeroBlock (k : ℕ) (a b : E 1) : Submodule ℝ (totalDegreeSpace 1 k) where
  carrier := {p | p.val a = 0 ∧ p.val b = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    exact ⟨by change p.val a + q.val a = 0; rw [hp.1,hq.1,add_zero],
      by change p.val b + q.val b = 0; rw [hp.2,hq.2,add_zero]⟩
  smul_mem' r p hp := by
    exact ⟨by change r * p.val a = 0; rw [hp.1,mul_zero],
      by change r * p.val b = 0; rw [hp.2,mul_zero]⟩

/-- The degree-one block is genuinely zero when the endpoints differ.
The one-dimensional coordinate map is injective. -/
theorem endpointZeroBlock_one_eq_bot (a b : E 1) (hab : a ≠ b) :
    endpointZeroBlock 1 a b = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  change p.val a = 0 ∧ p.val b = 0 at hp
  have hmem : p.val ∈ affineFunctions 1 := (totalDegree_one_eq_affine 1).le p.property
  obtain ⟨c,L,hL⟩ := (mem_affineFunctions_iff p.val).mp hmem
  have ha : c + L a = 0 := by rw [congrFun hL a, hp.1]
  have hb : c + L b = 0 := by rw [congrFun hL b, hp.2]
  have hdiff : L (b-a) = 0 := by rw [map_sub]; linarith
  have hcoord : (b-a) 0 ≠ 0 := by
    intro hz
    apply hab
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [PiLp.sub_apply, sub_eq_zero] at hz
    exact hz.symm
  have hz (x : E 1) : L x = 0 := by
    have hx : x = (x 0 / (b-a) 0) • (b-a) := by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hcoord]
    rw [hx,map_smul,hdiff,smul_zero]
  have hc : c = 0 := by simpa only [hz a,add_zero] using ha
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext x
  change p.val x = 0
  rw [← congrFun hL x,hz,hc,add_zero]

/-- A product of barycentric factors on a proper subset of the vertices.
It vanishes on each omitted-coordinate hyperplane whose factor is in s;
this is the local boundary-mode building block, not global assembly. -/
def barycentricProduct (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) : E d → ℝ := ∏ i ∈ s, (b.coord i : E d → ℝ)

theorem barycentricProduct_mem (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) : barycentricProduct b s ∈ totalDegreeSpace d s.card := by
  simpa [barycentricProduct] using totalDegree_prod_mem s (fun _ => 1)
    (fun i => (b.coord i : E d → ℝ)) (fun i => affineMap_mem_totalDegree_one (b.coord i))

theorem barycentricProduct_zero (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) {i : Fin (d+1)} (hi : i ∈ s) {x : E d}
    (hx : b.coord i x = 0) : barycentricProduct b s x = 0 := by
  unfold barycentricProduct
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero hi hx

end RitzPk
