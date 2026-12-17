import RitzPk.Interface.FullNodalExtension
import RitzPk.Geometry.PhysicalSimilarity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {d k : ℕ}

section OneCell
variable (R : _root_.Geometry.SimplicialComplex ℝ (E d))
variable (V : Finset (E d))
variable (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)
variable (s : simplicialTopCells R)
variable (b : AffineBasis (Fin (d + 1)) ℝ (E d))
variable (hb : range b = (s.val : Set (E d)))

/-- Literal basis vertices, with their actual global physical labels. -/
def basisVertexEmbedding : Fin (d + 1) ↪ ↥V where
  toFun i := ⟨b i, hV s (by rw [← hb]; exact mem_range_self i)⟩
  inj' := by
    intro i j hij
    exact b.ind.injective (congrArg Subtype.val hij)

include hb in
/-- The canonical cell hat has the same Kronecker values on every
enumeration of the complete actual vertex set. -/
theorem cellHat_on_basis_vertex (v : ↥V) (i : Fin (d + 1)) :
    cellHat R V s v (b i) = if b i = v.val then 1 else 0 := by
  have hi : b i ∈ (s.val : Set (E d)) := by
    rw [← hb]
    exact mem_range_self i
  rw [← range_physicalTopCellBasis R s] at hi
  obtain ⟨j, hj⟩ := hi
  simpa only [hj] using cellHat_on_vertex R V s v j

theorem cellHat_eq_basis_coord (i : Fin (d + 1)) :
    cellHat R V s (basisVertexEmbedding R V hV s b hb i) = b.coord i := by
  apply AffineMap.ext_on b.tot
  rintro x ⟨j, rfl⟩
  rw [cellHat_on_basis_vertex R V s b hb, AffineBasis.coord_apply]
  simp only [basisVertexEmbedding, Function.Embedding.coeFn_mk, b.ind.injective.eq_iff]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

theorem cellHat_zero_off_basis (v : ↥V)
    (hv : v ∉ range (basisVertexEmbedding R V hV s b hb)) :
    cellHat R V s v = 0 := by
  apply AffineMap.ext_on b.tot
  rintro x ⟨i, rfl⟩
  rw [cellHat_on_basis_vertex R V s b hb]
  have h : b i ≠ v.val := by
    intro he
    apply hv
    exact ⟨i, Subtype.ext he⟩
  simp [h]

theorem globalLatticeNode_extend_basis (a : BaryIndex d k) :
    globalLatticeNode V (extendMass (basisVertexEmbedding R V hV s b hb) a) =
      latticeNode b a := by
  let e := basisVertexEmbedding R V hV s b hb
  unfold globalLatticeNode latticeNode
  rw [sum_embedded_zero e _ (fun v hv => by
    rw [extendMass_off e a v hv]
    simp)]
  simp only [e,extendMass_on]
  rfl

include hV hb in
/-- Nodal interpolation on an arbitrary actual basis of the given cell,
without identifying that basis with the canonical choice. -/
theorem globalCellInterpolant_basis_node (hk : 0 < k) (u : E d → ℝ)
    (a : BaryIndex d k) :
    (globalCellInterpolant (k := k) R V s u).val (latticeNode b a) =
      u (latticeNode b a) := by
  let e := basisVertexEmbedding R V hV s b hb
  have hval (v : ↥V) :
      (k : ℝ) * cellHat R V s v (latticeNode b a) =
        (mass (extendMass e a) v : ℝ) := by
    by_cases hv : v ∈ range e
    · obtain ⟨i, rfl⟩ := hv
      rw [cellHat_eq_basis_coord R V hV s b hb i,
        latticeNode_coord b hk, extendMass_on]
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']
    · rw [cellHat_zero_off_basis R V hV s b hb v hv,
        extendMass_off e a v hv]
      simp
  change (∑ c : MassIndex ↥V k, u (globalLatticeNode V c) *
    ∏ v, cardinalFactor (mass c v)
      ((k : ℝ) * cellHat R V s v (latticeNode b a))) = _
  simp_rw [hval, mass_cardinal]
  rw [Finset.sum_eq_single (extendMass e a)]
  · simp only [if_true, mul_one]
    exact congrArg u (globalLatticeNode_extend_basis R V hV s b hb a)
  · intro c hc hne
    simp [hne]
  · simp

end OneCell

/-- The barycentric lattice is affine-natural because its real weights
sum to one. The map need only be supplied on the chosen basis vertices. -/
theorem latticeNode_affineMap (hk : 0 < k)
    (b0 b1 : AffineBasis (Fin (d + 1)) ℝ (E d))
    (F : E d →ᵃ[ℝ] E d) (hF : ∀ i, F (b0 i) = b1 i)
    (a : BaryIndex d k) :
    F (latticeNode b0 a) = latticeNode b1 a := by
  unfold latticeNode
  rw [← Finset.univ.affineCombination_eq_linear_combination
    b0 _ (mass_real_sum a hk)]
  rw [Finset.univ.map_affineCombination _ _ (mass_real_sum a hk) F]
  rw [show (F : E d → E d) ∘ b0 = b1 from funext hF]
  exact Finset.univ.affineCombination_eq_linear_combination
    b1 _ (mass_real_sum a hk)

section TwoCells
variable (R0 R1 : _root_.Geometry.SimplicialComplex ℝ (E d))
variable (V0 V1 : Finset (E d))
variable (hV0 : ∀ s : simplicialTopCells R0, (s.val : Set (E d)) ⊆ V0)
variable (hV1 : ∀ s : simplicialTopCells R1, (s.val : Set (E d)) ⊆ V1)
variable (hk : 0 < k)
variable (s0 : simplicialTopCells R0) (s1 : simplicialTopCells R1)
variable (b0 b1 : AffineBasis (Fin (d + 1)) ℝ (E d))
variable (hb0 : range b0 = (s0.val : Set (E d)))
variable (hb1 : range b1 = (s1.val : Set (E d)))

include hV0 hV1 hk hb0 hb1
/-- Equality of complete degree-k cell polynomials. The two interpolants
may be constructed on different global complexes and vertex sets. -/
theorem globalCellInterpolant_affine_pullback (F : E d →ᵃ[ℝ] E d)
    (hF : ∀ i, F (b0 i) = b1 i) (u : E d → ℝ) :
    (⟨fun x => (globalCellInterpolant (k := k) R1 V1 s1 u).val (F x),
      totalDegree_comp_affine
        (globalCellInterpolant (k := k) R1 V1 s1 u).property F⟩ :
      totalDegreeSpace d k) =
      globalCellInterpolant R0 V0 s0 (u ∘ F) := by
  apply latticeEval_injective b0 hk
  funext a
  change (globalCellInterpolant (k := k) R1 V1 s1 u).val
      (F (latticeNode b0 a)) =
    (globalCellInterpolant (k := k) R0 V0 s0 (u ∘ F)).val (latticeNode b0 a)
  rw [latticeNode_affineMap hk b0 b1 F hF a,
    globalCellInterpolant_basis_node R1 V1 hV1 s1 b1 hb1 hk u a,
    globalCellInterpolant_basis_node R0 V0 hV0 s0 b0 hb0 hk (u ∘ F) a]
  exact congrArg u (latticeNode_affineMap hk b0 b1 F hF a).symm

/-- The exact pullback orientation used by the physical energy
comparison: current-cell polynomial composed with F is the reference
interpolant of the pulled-back nodal data. -/
theorem globalCellInterpolant_similarity_pullback (F : ChildSimilarity d)
    (hF : ∀ i, F.apply (b0 i) = b1 i) (u : E d → ℝ) :
    (F.polynomialEquiv k).symm (globalCellInterpolant R1 V1 s1 u) =
      globalCellInterpolant R0 V0 s0 (u ∘ F.apply) := by
  exact globalCellInterpolant_affine_pullback R0 R1 V0 V1 hV0 hV1 hk
    s0 s1 b0 b1 hb0 hb1
    (similarityAffine F.rotation F.translation F.ratio) hF u

/-- The equivalent pushforward equality can be used directly with the
existing physical similarity energy theorem. -/
theorem globalCellInterpolant_similarity_pushforward (F : ChildSimilarity d)
    (hF : ∀ i, F.apply (b0 i) = b1 i) (u : E d → ℝ) :
    globalCellInterpolant R1 V1 s1 u =
      F.polynomialEquiv k (globalCellInterpolant R0 V0 s0 (u ∘ F.apply)) := by
  rw [← globalCellInterpolant_similarity_pullback R0 R1 V0 V1 hV0 hV1 hk
    s0 s1 b0 b1 hb0 hb1 F hF u]
  exact ((F.polynomialEquiv k).apply_symm_apply _).symm

end TwoCells
end RitzPk.Completion.Planar
