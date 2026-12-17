import RitzPk.Polynomial.BarycentricNodes
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzMain.Geometry.AffineInterpolation
import Mathlib.Logic.Equiv.Fintype

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.FullMappedNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement Set
open scoped Classical BigOperators

variable {d k : ℕ}

/-- Extend the actual source-face vertex injection.  This does not
assert that the original affine map is injective away from that face. -/
theorem affine_face_vertex_permutation
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (s t : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1)))))) :
    ∃ σ : Equiv.Perm (Fin (d+1)), ∀ a ∈ s, A (b a) = c (σ a) := by
  have hex (a : s) : ∃ j : Fin (d+1), j ∈ t ∧ A (b a) = c j :=
    Public.AvailableHost.affine_face_vertex b c s t A hA a a.property
  choose j hj hmap using hex
  have hinj : Function.Injective j := by
    intro a a' he
    apply Subtype.ext
    apply b.ind.injective
    apply hA.injOn
    · exact subset_convexHull ℝ _ ⟨a,a.property,rfl⟩
    · exact subset_convexHull ℝ _ ⟨a',a'.property,rfl⟩
    · rw [hmap a,hmap a',he]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : s => (a : Fin (d+1))) j Subtype.val_injective hinj
  refine ⟨σ,?_⟩
  intro a ha
  rw [hσ ⟨a,ha⟩]
  exact hmap ⟨a,ha⟩

/-- The genuine affine map whose values on the entire source basis
are the permuted target basis.  Only its restriction to a given face
will later be identified with the original chart transition. -/
def basisTransport (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) : E d →ᵃ[ℝ] E d :=
  nodal b (fun a => c (σ a))

@[simp] theorem basisTransport_vertex
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (a : Fin (d+1)) :
    basisTransport b c σ (b a) = c (σ a) := nodal_vertex _ _ _

theorem basisTransport_coord
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (a : Fin (d+1)) (x : E d) :
    c.coord (σ a) (basisTransport b c σ x) = b.coord a x := by
  have he : (c.coord (σ a)).comp (basisTransport b c σ) = b.coord a := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨j,rfl⟩
    simp only [AffineMap.comp_apply,basisTransport_vertex,AffineBasis.coord_apply,
      σ.injective.eq_iff]
  exact congrArg (fun F : E d →ᵃ[ℝ] ℝ => F x) he

theorem basisTransport_eqOn_face
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (s : Finset (Fin (d+1)))
    (A : E d →ᵃ[ℝ] E d) (hvertex : ∀ a ∈ s, A (b a) = c (σ a)) :
    EqOn (basisTransport b c σ) A
      (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨a,ha,rfl⟩
  exact (basisTransport_vertex b c σ a).trans (hvertex a ha).symm

/-- Permute all masses, retaining their exact sum k. -/
def massPermutation (σ : Equiv.Perm (Fin (d+1))) : BaryIndex d k ≃ BaryIndex d k where
  toFun a := ⟨fun j => a.val (σ.symm j),by
    change (∑ j, (a.val (σ.symm j) : ℕ)) = k
    exact (Equiv.sum_comp σ.symm (fun j => (a.val j : ℕ))).trans a.property⟩
  invFun a := ⟨fun j => a.val (σ j),by
    change (∑ j, (a.val (σ j) : ℕ)) = k
    exact (Equiv.sum_comp σ (fun j => (a.val j : ℕ))).trans a.property⟩
  left_inv a := by
    apply Subtype.ext
    funext j
    exact congrArg a.val (σ.symm_apply_apply j)
  right_inv a := by
    apply Subtype.ext
    funext j
    exact congrArg a.val (σ.apply_symm_apply j)

@[simp] theorem massPermutation_mass
    (σ : Equiv.Perm (Fin (d+1))) (a : BaryIndex d k) (j : Fin (d+1)) :
    mass (massPermutation σ a) (σ j) = mass a j := by
  change (a.val (σ.symm (σ j)) : ℕ) = (a.val j : ℕ)
  rw [σ.symm_apply_apply]

theorem basisTransport_latticeNode
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (hk : 0 < k) (a : BaryIndex d k) :
    basisTransport b c σ (latticeNode b a) = latticeNode c (massPermutation σ a) := by
  apply c.ext_elem
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [basisTransport_coord,latticeNode_coord b hk,latticeNode_coord c hk,
    massPermutation_mass]

theorem latticeCardinal_transport
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (a : BaryIndex d k) (x : E d) :
    (latticeCardinal c (massPermutation σ a)).val (basisTransport b c σ x) =
      (latticeCardinal b a).val x := by
  change (∏ j, cardinalFactor (mass (massPermutation σ a) j)
    ((k : ℝ)*c.coord j (basisTransport b c σ x))) =
      ∏ j, cardinalFactor (mass a j) ((k : ℝ)*b.coord j x)
  rw [← Equiv.prod_comp σ (fun j => cardinalFactor (mass (massPermutation σ a) j)
    ((k : ℝ)*c.coord j (basisTransport b c σ x)))]
  simp only [Function.comp_apply,massPermutation_mass,basisTransport_coord]

private theorem latticeLift_at (b : AffineBasis (Fin (d+1)) ℝ (E d)) (v : BaryIndex d k → ℝ) (x : E d) :
    (latticeLift b v).val x = ∑ a, v a * (latticeCardinal b a).val x := by
  change (∑ a, v a • latticeCardinal b a : totalDegreeSpace d k).val x = _
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem latticeLift_transport
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (σ : Equiv.Perm (Fin (d+1))) (v : BaryIndex d k → ℝ) (x : E d) :
    (latticeLift c v).val (basisTransport b c σ x) =
      (latticeLift b (fun a => v (massPermutation σ a))).val x := by
  rw [latticeLift_at, latticeLift_at]
  rw [← (massPermutation (k := k) σ).sum_comp
    (fun a => v a * (latticeCardinal c a).val (basisTransport b c σ x))]
  simp only [Function.comp_apply,latticeCardinal_transport]

def MassSupported (s : Finset (Fin (d+1))) (a : BaryIndex d k) : Prop :=
  ∀ j ∉ s, mass a j = 0

theorem latticeNode_mem_face
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (s : Finset (Fin (d+1))) (a : BaryIndex d k) (ha : MassSupported s a) :
    latticeNode b a ∈ convexHull ℝ (b '' (s : Set (Fin (d+1)))) := by
  apply (mem_vertex_face_iff b (s : Set (Fin (d+1))) _).mpr
  refine ⟨latticeNode_mem b hk a,?_⟩
  intro j hj
  rw [latticeNode_coord b hk,ha j hj,Nat.cast_zero,zero_div]

theorem latticeCardinal_zero_on_face
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) (a : BaryIndex d k) (ha : ¬ MassSupported s a)
    {x : E d} (hx : x ∈ convexHull ℝ (b '' (s : Set (Fin (d+1))))) :
    (latticeCardinal b a).val x = 0 := by
  obtain ⟨j,hjs,hjmass⟩ := show ∃ j, j ∉ s ∧ mass a j ≠ 0 by
    by_contra h; apply ha; intro j hj; by_contra he; exact h ⟨j,hj,he⟩
  have hc := coord_eq_zero_on_vertex_face b (s : Set (Fin (d+1))) hx hjs
  change (∏ i, cardinalFactor (mass a i) ((k : ℝ)*b.coord i x)) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hc,mul_zero]
  simpa only [Nat.cast_zero] using cardinalFactor_at_lt (Nat.pos_of_ne_zero hjmass)

/-- A complete degree-k lift on a face depends on every face-lattice
node, and on no node with positive mass outside that face. -/
theorem latticeLift_face_congr
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) (u v : BaryIndex d k → ℝ)
    (huv : ∀ a, MassSupported s a → u a = v a) :
    EqOn (latticeLift b u).val (latticeLift b v).val
      (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  intro x hx
  rw [latticeLift_at, latticeLift_at]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : MassSupported s a
  · rw [huv a ha]
  · rw [latticeCardinal_zero_on_face b s a ha hx,mul_zero,mul_zero]

set_option maxHeartbeats 800000 in
/-- Whole-face polynomial gluing under the original affine BijOn.
The proof constructs its auxiliary vertex permutation internally. -/
theorem latticeLift_eqOn_affine_face
    (b c : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (s t : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1))))))
    (f g : E d → ℝ)
    (hfg : EqOn f (g ∘ A) (convexHull ℝ (b '' (s : Set (Fin (d+1)))))) :
    EqOn (latticeLift b (fun a : BaryIndex d k => f (latticeNode b a))).val
      (fun x => (latticeLift c (fun a : BaryIndex d k => g (latticeNode c a))).val (A x))
      (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  obtain ⟨σ,hσ⟩ := affine_face_vertex_permutation b c s t A hA
  have hface := basisTransport_eqOn_face b c σ s A hσ
  have hdata (a : BaryIndex d k) (ha : MassSupported s a) :
      f (latticeNode b a) = g (latticeNode c (massPermutation σ a)) := by
    have hn := latticeNode_mem_face b hk s a ha
    calc
      f (latticeNode b a) = g (A (latticeNode b a)) := hfg hn
      _ = g (basisTransport b c σ (latticeNode b a)) := congrArg g (hface hn).symm
      _ = g (latticeNode c (massPermutation σ a)) :=
        congrArg g (basisTransport_latticeNode b c σ hk a)
  intro x hx
  calc
    _ = (latticeLift b (fun a : BaryIndex d k => g (latticeNode c (massPermutation σ a)))).val x :=
      latticeLift_face_congr b s (fun a : BaryIndex d k => f (latticeNode b a)) (fun a : BaryIndex d k => g (latticeNode c (massPermutation σ a))) hdata hx
    _ = (latticeLift c (fun a : BaryIndex d k => g (latticeNode c a))).val (basisTransport b c σ x) :=
      (latticeLift_transport b c σ (fun a : BaryIndex d k => g (latticeNode c a)) x).symm
    _ = _ := congrArg (latticeLift c (fun a : BaryIndex d k => g (latticeNode c a))).val (hface hx)

end RitzPk.Completion.FullMappedNodal
