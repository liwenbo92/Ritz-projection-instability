import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic

/-!
Actual affine-span coordinates for a nonempty compact convex cell.

The origin is chosen from the proved nonempty intrinsic interior. Its affine
span is identified isometrically with its direction space using constVSub.
The ordinary interior and frontier of the resulting body correspond to the
actual intrinsic geometry of the original cell. No full ambient basis,
relative-interior witness, or frontier-cover oracle is an input.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Chart

variable (P : Set E) [Nonempty P]

/-- An actual relative-interior point, constructed from convexity and
nonemptiness of the original cell. -/
def relativePolytopeCenter (hP : Convex ℝ P) : E :=
  ((intrinsicInterior_nonempty hP).mpr (Set.nonempty_coe_sort.mp inferInstance)).choose

theorem relativePolytopeCenter_mem_intrinsicInterior (hP : Convex ℝ P) :
    relativePolytopeCenter P hP ∈ intrinsicInterior ℝ P :=
  ((intrinsicInterior_nonempty hP).mpr (Set.nonempty_coe_sort.mp inferInstance)).choose_spec

theorem relativePolytopeCenter_mem (hP : Convex ℝ P) : relativePolytopeCenter P hP ∈ P :=
  intrinsicInterior_subset (relativePolytopeCenter_mem_intrinsicInterior P hP)

def relativePolytopeCenterPoint (hP : Convex ℝ P) : affineSpan ℝ P :=
  ⟨relativePolytopeCenter P hP, subset_affineSpan ℝ P (relativePolytopeCenter_mem P hP)⟩

/-- The actual affine isometry from affine-span points to direction vectors.
Its sign convention is center minus point. -/
def relativePolytopeChart (hP : Convex ℝ P) :
    affineSpan ℝ P ≃ᵃⁱ[ℝ] (affineSpan ℝ P).direction :=
  AffineIsometryEquiv.constVSub ℝ (relativePolytopeCenterPoint P hP)

@[simp] theorem relativePolytopeChart_apply_coe (hP : Convex ℝ P) (x : affineSpan ℝ P) :
    ((relativePolytopeChart P hP x : (affineSpan ℝ P).direction) : E) =
      relativePolytopeCenter P hP - (x : E) := rfl

@[simp] theorem relativePolytopeChart_center (hP : Convex ℝ P) :
    relativePolytopeChart P hP (relativePolytopeCenterPoint P hP) = 0 := by
  change relativePolytopeCenterPoint P hP -ᵥ relativePolytopeCenterPoint P hP = _
  exact vsub_self _

def relativePolytopeParam (hP : Convex ℝ P) :
    (affineSpan ℝ P).direction ≃ᵃⁱ[ℝ] affineSpan ℝ P :=
  (relativePolytopeChart P hP).symm

@[simp] theorem relativePolytopeChart_param (hP : Convex ℝ P)
    (v : (affineSpan ℝ P).direction) :
    relativePolytopeChart P hP (relativePolytopeParam P hP v) = v :=
  (relativePolytopeChart P hP).apply_symm_apply v

@[simp] theorem relativePolytopeParam_chart (hP : Convex ℝ P) (x : affineSpan ℝ P) :
    relativePolytopeParam P hP (relativePolytopeChart P hP x) = x :=
  (relativePolytopeChart P hP).symm_apply_apply x

@[simp] theorem relativePolytopeParam_zero (hP : Convex ℝ P) :
    relativePolytopeParam P hP 0 = relativePolytopeCenterPoint P hP := by
  apply (relativePolytopeChart P hP).injective
  rw [relativePolytopeChart_param, relativePolytopeChart_center]

/-- The inverse chart followed by the genuine affine-span inclusion. -/
def relativePolytopeInclusion (hP : Convex ℝ P) : (affineSpan ℝ P).direction →ᵃⁱ[ℝ] E :=
  (affineSpan ℝ P).subtypeₐᵢ.comp (relativePolytopeParam P hP).toAffineIsometry

@[simp] theorem relativePolytopeInclusion_apply (hP : Convex ℝ P)
    (v : (affineSpan ℝ P).direction) :
    relativePolytopeInclusion P hP v = (relativePolytopeParam P hP v : E) := rfl

theorem relativePolytopeInclusion_formula (hP : Convex ℝ P)
    (v : (affineSpan ℝ P).direction) :
    relativePolytopeInclusion P hP v = relativePolytopeCenter P hP - (v : E) := by
  have h := congrArg (fun w : (affineSpan ℝ P).direction => (w : E))
    (relativePolytopeChart_param P hP v)
  rw [relativePolytopeChart_apply_coe] at h
  rw [relativePolytopeInclusion_apply, ← h]
  abel

theorem relativePolytopeInclusion_injective (hP : Convex ℝ P) :
    Function.Injective (relativePolytopeInclusion P hP) :=
  (relativePolytopeInclusion P hP).injective

theorem relativePolytopeInclusion_range (hP : Convex ℝ P) :
    range (relativePolytopeInclusion P hP) = (affineSpan ℝ P : Set E) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact (relativePolytopeParam P hP v).property
  · intro hx
    refine ⟨relativePolytopeChart P hP ⟨x, hx⟩, ?_⟩
    rw [relativePolytopeInclusion_apply, relativePolytopeParam_chart]

@[simp] theorem relativePolytopeInclusion_zero (hP : Convex ℝ P) :
    relativePolytopeInclusion P hP 0 = relativePolytopeCenter P hP := by
  rw [relativePolytopeInclusion_apply, relativePolytopeParam_zero]
  rfl

/-- The actual body in the direction vector space. -/
def relativePolytopeBody (hP : Convex ℝ P) : Set (affineSpan ℝ P).direction :=
  relativePolytopeInclusion P hP ⁻¹' P

theorem relativePolytopeBody_convex (hP : Convex ℝ P) :
    Convex ℝ (relativePolytopeBody P hP) :=
  hP.affine_preimage (relativePolytopeInclusion P hP).toAffineMap

theorem relativePolytopeInclusion_image_body (hP : Convex ℝ P) :
    relativePolytopeInclusion P hP '' relativePolytopeBody P hP = P := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    let x' : affineSpan ℝ P := ⟨x, subset_affineSpan ℝ P hx⟩
    have heq : relativePolytopeInclusion P hP (relativePolytopeChart P hP x') = x := by
      rw [relativePolytopeInclusion_apply, relativePolytopeParam_chart]
    refine ⟨relativePolytopeChart P hP x', ?_, heq⟩
    change relativePolytopeInclusion P hP (relativePolytopeChart P hP x') ∈ P
    rw [heq]
    exact hx

theorem relativePolytopeParam_image_body (hP : Convex ℝ P) :
    relativePolytopeParam P hP '' relativePolytopeBody P hP =
      ((↑) : affineSpan ℝ P → E) ⁻¹' P := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    refine ⟨relativePolytopeChart P hP x, ?_, relativePolytopeParam_chart P hP x⟩
    change relativePolytopeInclusion P hP (relativePolytopeChart P hP x) ∈ P
    rw [relativePolytopeInclusion_apply, relativePolytopeParam_chart]
    exact hx

theorem relativePolytopeBody_isCompact (hP : Convex ℝ P) (hc : IsCompact P) :
    IsCompact (relativePolytopeBody P hP) := by
  apply (relativePolytopeInclusion P hP).isometry.isEmbedding.isCompact_iff.mpr
  rw [relativePolytopeInclusion_image_body]
  exact hc

theorem relativePolytopeBody_zero_mem_interior (hP : Convex ℝ P) :
    (0 : (affineSpan ℝ P).direction) ∈ interior (relativePolytopeBody P hP) := by
  obtain ⟨x, hx, hxc⟩ := relativePolytopeCenter_mem_intrinsicInterior P hP
  have hxeq : x = relativePolytopeCenterPoint P hP := Subtype.ext hxc
  rw [hxeq] at hx
  change (0 : (affineSpan ℝ P).direction) ∈ interior
    ((relativePolytopeParam P hP).toHomeomorph ⁻¹' (((↑) : affineSpan ℝ P → E) ⁻¹' P))
  rw [← (relativePolytopeParam P hP).toHomeomorph.preimage_interior]
  change relativePolytopeParam P hP 0 ∈ interior (((↑) : affineSpan ℝ P → E) ⁻¹' P)
  rw [relativePolytopeParam_zero]
  exact hx

/-- The ordinary chart-body frontier maps to the intrinsic frontier, rather
than the possibly much larger ambient frontier of a lower-dimensional cell. -/
theorem relativePolytopeInclusion_image_frontier (hP : Convex ℝ P) :
    relativePolytopeInclusion P hP '' frontier (relativePolytopeBody P hP) =
      intrinsicFrontier ℝ P := by
  have hfront : relativePolytopeParam P hP '' frontier (relativePolytopeBody P hP) =
      frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P) := by
    calc
      _ = frontier (relativePolytopeParam P hP '' relativePolytopeBody P hP) :=
        (relativePolytopeParam P hP).toHomeomorph.image_frontier _
      _ = _ := congrArg frontier (relativePolytopeParam_image_body P hP)
  calc
    _ = ((↑) : affineSpan ℝ P → E) ''
        (relativePolytopeParam P hP '' frontier (relativePolytopeBody P hP)) := by
      rw [Set.image_image]
      rfl
    _ = ((↑) : affineSpan ℝ P → E) '' frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P) :=
      congrArg (fun S : Set (affineSpan ℝ P) => ((↑) : affineSpan ℝ P → E) '' S) hfront
    _ = _ := rfl

end Chart

/-- A nonempty compact convex cell supplies its actual relative origin,
isometric affine inclusion and full-dimensional body in its direction space. -/
theorem exists_relative_polytope_geometry (P : Set E) (hP : Convex ℝ P)
    (hne : P.Nonempty) (hc : IsCompact P) :
    ∃ c : E, c ∈ intrinsicInterior ℝ P ∧
      ∃ i : (affineSpan ℝ P).direction →ᵃⁱ[ℝ] E,
        Function.Injective i ∧ range i = (affineSpan ℝ P : Set E) ∧ i 0 = c ∧
        i '' (i ⁻¹' P) = P ∧ Convex ℝ (i ⁻¹' P) ∧ IsCompact (i ⁻¹' P) ∧
        (0 : (affineSpan ℝ P).direction) ∈ interior (i ⁻¹' P) ∧
        i '' frontier (i ⁻¹' P) = intrinsicFrontier ℝ P := by
  letI : Nonempty P := hne.to_subtype
  exact ⟨relativePolytopeCenter P hP, relativePolytopeCenter_mem_intrinsicInterior P hP,
    relativePolytopeInclusion P hP, relativePolytopeInclusion_injective P hP,
    relativePolytopeInclusion_range P hP, relativePolytopeInclusion_zero P hP,
    relativePolytopeInclusion_image_body P hP, relativePolytopeBody_convex P hP,
    relativePolytopeBody_isCompact P hP hc, relativePolytopeBody_zero_mem_interior P hP,
    relativePolytopeInclusion_image_frontier P hP⟩

end
end RitzMain.Geometry.Collar
