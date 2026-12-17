import RitzPk.Polynomial.BoundaryCoefficients
import RitzPk.Polynomial.SemanticExamples
import RitzPk.Polynomial.CoefficientUniqueness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import RitzMain.Realization.PhysicalNodalGluing

/-! The full degree-k Lagrange basis on the barycentric lattice. The
cardinal argument uses the already established polynomial coefficient
linear equivalence, not a new nodal-space assumption. This is the
alternative to homogeneous barycentric monomial coordinates for WP03a.
All k≥1; k=0 is not needed for the trace construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

/-- Fixed total mass, on an arbitrary finite vertex index. -/
abbrev MassIndex (V : Type*) [Fintype V] (k : ℕ) :=
  {a : V → Fin (k+1) // ∑ v, (a v : ℕ) = k}

def mass {V : Type*} [Fintype V] {k : ℕ} (a : MassIndex V k) (v : V) : ℕ := a.val v

@[simp] theorem mass_sum {V : Type*} [Fintype V] {k : ℕ} (a : MassIndex V k) :
    ∑ v, mass a v = k := a.property

/-- The missing exponent is k minus the sum of the other exponents.
This is a bijection, including d=0, with no dimension theorem for
homogeneous polynomials needed. -/
def massExponentEquiv (d k : ℕ) : BaryIndex d k ≃ Exponent d k where
  toFun a := ⟨fun j => a.val j.succ, by
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin d, (a.val i.succ : ℕ)) ≤ k
    omega⟩
  invFun a := ⟨Fin.cons ⟨k-∑ j, exponent a j, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ a.val,
    by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ];
       exact Nat.sub_add_cancel (exponent_sum_le a)⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    apply Fin.ext
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero,exponent]
    omega
  right_inv a := by apply Subtype.ext; funext j; rfl

/-- The normalized falling factorial; no product from 1 to k is imposed
on an index whose mass is zero. -/
def cardinalFactor (n : ℕ) (x : ℝ) : ℝ := (∏ j ∈ Finset.range n, (x-(j:ℝ)))/(n.factorial : ℝ)

theorem cardinalFactor_at_self (n : ℕ) : cardinalFactor n (n:ℝ) = 1 := by
  have hfac (m : ℕ) : (∏ j ∈ Finset.range m, ((m:ℝ)-(j:ℝ))) = (m.factorial:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_succ, Nat.cast_zero, sub_zero]
      have he : (∏ j ∈ Finset.range m, ((m:ℝ)+1-((j:ℝ)+1))) = ∏ j ∈ Finset.range m, ((m:ℝ)-(j:ℝ)) := by
        apply Finset.prod_congr rfl; intro j hj; ring
      rw [he,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] <;> ring
  unfold cardinalFactor
  rw [hfac,div_self (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem cardinalFactor_at_lt {m n : ℕ} (h : m < n) : cardinalFactor n (m:ℝ) = 0 := by
  unfold cardinalFactor
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (m:ℝ)),zero_div]

@[simp] theorem cardinalFactor_zero : cardinalFactor 0 = fun _ => 1 := by
  funext x; simp [cardinalFactor]

theorem cardinalFactor_mem {d : ℕ} (n : ℕ) (l : E d →ᵃ[ℝ] ℝ) :
    (fun x => cardinalFactor n (l x)) ∈ totalDegreeSpace d n := by
  have hp := totalDegree_prod_mem (Finset.range n) (fun _ => 1)
    (fun j => (fun x : E d => l x-(j:ℝ)))
    (fun j => (totalDegreeSpace d 1).sub_mem (affineMap_mem_totalDegree_one l) (const_mem d 1 (j:ℝ)))
  have he : (fun x => cardinalFactor n (l x)) = (n.factorial:ℝ)⁻¹ •
      ∏ j ∈ Finset.range n, (fun x : E d => l x-(j:ℝ)) := by
    funext x; simp [cardinalFactor,div_eq_mul_inv,mul_comm,Pi.smul_apply,smul_eq_mul,Finset.prod_apply]
  rw [he]
  apply (totalDegreeSpace d n).smul_mem
  simpa using hp

def latticeNode {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (a : BaryIndex d k) : E d :=
  ∑ j, ((mass a j : ℝ)/(k:ℝ)) • b j

theorem mass_real_sum {V : Type*} [Fintype V] {k : ℕ} (a : MassIndex V k) (hk : 0 < k) :
    (∑ j, (mass a j:ℝ)/(k:ℝ)) = 1 := by
  rw [← Finset.sum_div]
  have h : (∑ j, (mass a j:ℝ)) = (k:ℝ) := by exact_mod_cast mass_sum a
  rw [h,div_self (by exact_mod_cast hk.ne')]

theorem latticeNode_coord {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (a : BaryIndex d k) (i : Fin (d+1)) :
    b.coord i (latticeNode b a) = (mass a i:ℝ)/(k:ℝ) := by
  unfold latticeNode
  rw [← Finset.univ.affineCombination_eq_linear_combination b _ (mass_real_sum a hk)]
  exact b.coord_apply_combination_of_mem (s := Finset.univ) (Finset.mem_univ i) (mass_real_sum a hk)

theorem latticeNode_mem {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (a : BaryIndex d k) : latticeNode b a ∈ convexHull ℝ (range b) := by
  rw [b.convexHull_eq_nonneg_coord]
  intro i; rw [latticeNode_coord b hk]; positivity

theorem mass_eq_or_lt {V : Type*} [Fintype V] {k : ℕ} (a c : MassIndex V k) :
    a = c ∨ ∃ v, mass c v < mass a v := by
  classical
  by_cases h : ∃ v, mass c v < mass a v
  · exact Or.inr h
  · left; push_neg at h
    apply Subtype.ext; funext v; apply Fin.ext
    change mass a v = mass c v
    have he : (∑ j ∈ Finset.univ.erase v, mass a j) ≤ ∑ j ∈ Finset.univ.erase v, mass c j :=
      Finset.sum_le_sum (fun j _ => h j)
    have ha := Finset.sum_erase_add (Finset.univ : Finset V) (mass a) (Finset.mem_univ v)
    have hc := Finset.sum_erase_add (Finset.univ : Finset V) (mass c) (Finset.mem_univ v)
    rw [mass_sum] at ha hc
    have hv := h v
    omega

/-- The full product on actual integer barycentric masses is Kronecker.
This works on any finite vertex index, also the entire mesh vertex set. -/
theorem mass_cardinal {V : Type*} [Fintype V] {k : ℕ} (a c : MassIndex V k) :
    (∏ v, cardinalFactor (mass a v) (mass c v:ℝ)) = if a = c then 1 else 0 := by
  classical
  by_cases h : a = c
  · subst c; simp [cardinalFactor_at_self]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ := (mass_eq_or_lt a c).resolve_left h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (cardinalFactor_at_lt hv)

/-- A product of falling factorials in affine coordinates is a genuine
polynomial of total degree k. -/
theorem mass_cardinal_mem {V : Type*} [Fintype V] {d k : ℕ} (a : MassIndex V k)
    (l : V → E d →ᵃ[ℝ] ℝ) :
    (fun x => ∏ v, cardinalFactor (mass a v) (l v x)) ∈ totalDegreeSpace d k := by
  have hp := totalDegree_prod_mem Finset.univ (mass a) (fun v x => cardinalFactor (mass a v) (l v x))
    (fun v => cardinalFactor_mem (mass a v) (l v))
  rw [mass_sum] at hp
  have he : (fun x => ∏ v, cardinalFactor (mass a v) (l v x)) =
      ∏ v, (fun x => cardinalFactor (mass a v) (l v x)) := by
    funext x
    simp only [Finset.prod_apply]
  rw [he]
  exact hp

def latticeCardinal {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (a : BaryIndex d k) :
    totalDegreeSpace d k :=
  ⟨fun x => ∏ j, cardinalFactor (mass a j) ((k:ℝ)*b.coord j x), by
    exact mass_cardinal_mem a (fun j => (k:ℝ) • b.coord j)⟩

theorem latticeCardinal_node {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (a c : BaryIndex d k) : (latticeCardinal b a).val (latticeNode b c) = if a = c then 1 else 0 := by
  change (∏ j, cardinalFactor (mass a j) ((k:ℝ)*b.coord j (latticeNode b c))) = _
  have h (j : Fin (d+1)) : (k:ℝ)*b.coord j (latticeNode b c) = (mass c j:ℝ) := by
    rw [latticeNode_coord b hk]; field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne']
  simp_rw [h]; exact mass_cardinal a c

def latticeEval {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    totalDegreeSpace d k →ₗ[ℝ] (BaryIndex d k → ℝ) where
  toFun p a := p.val (latticeNode b a)
  map_add' p q := rfl
  map_smul' r p := rfl

def latticeLift {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (BaryIndex d k → ℝ) →ₗ[ℝ] totalDegreeSpace d k where
  toFun c := ∑ a, c a • latticeCardinal b a
  map_add' c e := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum,smul_smul,smul_eq_mul]

theorem latticeEval_lift {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (c : BaryIndex d k → ℝ) : latticeEval b (latticeLift b c) = c := by
  classical
  funext a
  change (latticeEval b (∑ j, c j • latticeCardinal b j)) a = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ j, c j * (latticeCardinal b j).val (latticeNode b a)) = _
  simp [latticeCardinal_node b hk]

/-- Unisolvence follows from equal finite dimensions and the explicit
right inverse, not from a hypothesis that the nodal span is full Pk. -/
theorem latticeEval_injective {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k) :
    Function.Injective (latticeEval (k := k) b) := by
  letI := totalDegreeSpace_finiteDimensional d k
  have hdim : Module.finrank ℝ (totalDegreeSpace d k) = Module.finrank ℝ (BaryIndex d k → ℝ) := by
    rw [← (polynomialEvalEquiv d k).finrank_eq]
    simpa [Coefficients,Module.finrank_pi] using (Fintype.card_congr (massExponentEquiv d k)).symm
  have hsur : Function.Surjective (latticeEval (k := k) b) :=
    fun c => ⟨latticeLift b c,latticeEval_lift b hk c⟩
  -- Pinned Mathlib: finite-dimensional surjective + equal finrank ⇒ injective.
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur

def latticeEquiv {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k) :
    totalDegreeSpace d k ≃ₗ[ℝ] (BaryIndex d k → ℝ) :=
  LinearEquiv.ofBijective (latticeEval b) ⟨latticeEval_injective b hk,fun c => ⟨latticeLift b c,latticeEval_lift b hk c⟩⟩

theorem lattice_reproduce {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (p : totalDegreeSpace d k) : latticeLift b (latticeEval b p) = p :=
  latticeEval_injective b hk (latticeEval_lift b hk (latticeEval b p))
end RitzPk
