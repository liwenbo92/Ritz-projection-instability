import RitzPk.Completion.Public.PolynomialNormalizedImage
import RitzPk.Completion.Public.IntrinsicData

/-!
# Canonical reference simplices for actual regular charts

Normalization only changes the independent variable of the forward
map. It changes the dependent variable of the physical inverse. The
closed physical cells and all physical vertex labels are unchanged.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical

open RitzMain.Analysis.Sobolev Set
open RitzPk.Completion.Geometry
open PolynomialHistory.NodalImage (normal toRaw)

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {m : ℕ}

private theorem affine_formula (A : E d ≃ᵃ[ℝ] E d) :
    (A : E d → E d) = fun x => A.linear.toContinuousLinearEquiv.toContinuousLinearMap x + A 0 := by
  funext x
  simpa only [vadd_eq_add,add_zero] using! A.toAffineMap.map_vadd (0 : E d) x

private theorem affine_regular (A : E d ≃ᵃ[ℝ] E d) (n : WithTop ℕ∞) :
    ContDiff ℝ n (A : E d → E d) := by
  rw [affine_formula A]
  exact A.linear.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const

private theorem affine_derivative (A : E d ≃ᵃ[ℝ] E d) (x : E d) :
    HasFDerivAt A A.linear.toContinuousLinearEquiv.toContinuousLinearMap x := by
  rw [affine_formula A]
  exact A.linear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const (A 0)

variable (M : MappedMesh Ω) (i : Fin M.n)

/-- Positive finite orders use the ordinary chain rule on open sets.
In particular the derivative is nonsingular even on a closed face. -/
def normal_forward_atOrder (hm : 1 ≤ m) (h : RegularCellExtension (M.T i) m) :
    RegularCellExtension ((normal M).T i) m where
  neighborhood := toRaw M i ⁻¹' h.neighborhood
  neighborhood_open := h.neighborhood_open.preimage
    (toRaw M i).toAffineMap.continuous_of_finiteDimensional
  contains := fun _ hx => h.contains
    ((Host.reparametrizeCell_parent (M.T i) (toRaw M i)).1.mapsTo hx)
  regular := h.regular.comp (affine_regular (toRaw M i) m).contDiffOn (fun _ hx => hx)
  nonsingular := by
    intro x hx
    let A := toRaw M i
    have hy : A x ∈ (M.T i).refCell :=
      (Host.reparametrizeCell_parent (M.T i) A).1.mapsTo hx
    obtain ⟨B,hB⟩ := h.nonsingular (A x) hy
    have hf : DifferentiableAt ℝ (M.T i).forward (A x) :=
      ((h.regular.of_le (by exact_mod_cast hm : (1 : WithTop ℕ∞) ≤ ↑m)).contDiffAt
        (h.neighborhood_open.mem_nhds (h.contains hy))).differentiableAt one_ne_zero
    refine ⟨A.linear.toContinuousLinearEquiv.trans B,?_⟩
    change fderiv ℝ ((M.T i).forward ∘ A) x =
      B.toContinuousLinearMap.comp A.linear.toContinuousLinearEquiv.toContinuousLinearMap
    rw [(hf.hasFDerivAt.comp x (affine_derivative A x)).fderiv,hB]

/-- The neighborhood of the physical cell need not shrink. -/
def normal_inverse_atOrder (h : InverseRegularCellExtension (M.T i) m) :
    InverseRegularCellExtension ((normal M).T i) m where
  neighborhood := h.neighborhood
  neighborhood_open := h.neighborhood_open
  contains := h.contains
  regular := (affine_regular (toRaw M i).symm m).contDiffOn.comp h.regular (mapsTo_univ _ _)

def normal_forward (h : RegularCellExtension (M.T i) 1) :
    RegularCellExtension ((normal M).T i) 1 :=
  normal_forward_atOrder M i le_rfl h

def normal_inverse (h : InverseRegularCellExtension (M.T i) 1) :
    InverseRegularCellExtension ((normal M).T i) 1 :=
  normal_inverse_atOrder M i h

/-- One fixed pair of neighborhoods works simultaneously at every order. -/
def normal_smooth (h : SmoothCellGeometry (M.T i)) :
    SmoothCellGeometry ((normal M).T i) where
  forward := normal_forward M i h.forward
  forwardSmooth := h.forwardSmooth.comp
    (affine_regular (toRaw M i) (↑(⊤ : ℕ∞))).contDiffOn (fun _ hx => hx)
  inverse := normal_inverse M i h.inverse
  inverseSmooth := (affine_regular (toRaw M i).symm (↑(⊤ : ℕ∞))).contDiffOn.comp
    h.inverseSmooth (mapsTo_univ _ _)

/-- Both implications use the affine identity on the actual reference
cell. No affine identity outside that cell is required. -/
theorem normal_whole_iff : (normal M).WholeMapAffine i ↔ M.WholeMapAffine i := by
  let A := toRaw M i
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B.comp A.symm.toAffineMap,?_⟩
    intro y hy
    have hx : A.symm y ∈ ((normal M).T i).refCell := ⟨y,hy,rfl⟩
    have he : (M.T i).forward (A (A.symm y)) = B (A.symm y) := hB hx
    rw [A.apply_symm_apply] at he
    exact he
  · rintro ⟨B,hB⟩
    refine ⟨B.comp A.toAffineMap,?_⟩
    intro x hx
    exact hB ((Host.reparametrizeCell_parent (M.T i) A).1.mapsTo hx)

theorem normal_vertex (a : Fin (d+1)) :
    ((normal M).T i).forward ((normal M).vertices i a) =
      (M.T i).forward (M.vertices i a) :=
  congrArg (M.T i).forward (AffineSimplexNormalization.basisEquiv_vertex
    (FixedGrid.canonicalBasis d) (CompatibleNodal.referenceBasis M i) a)

end RitzPk.Completion.Public.RegularPhysical
