import RitzMain.Analysis.H01Closure
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The FULL cellwise affine P1 subspace of the genuine H01 closure.

On a measurable bounded physical cell, every affine function a+Lx defines
an actual restricted Lebesgue L2 class. Its full finite-dimensional range is
used, rather than a chosen nodal span. The full P1 space consists of ALL H01
elements whose restrictions belong to those local affine ranges. A finite
cell family covering the open domain almost everywhere determines the actual
H01 function class, and weak-gradient uniqueness makes the product restriction
map injective. This proves finite-dimensionality of the defined full space.
No domain regularity, global nodal welding, desired finite-dimensionality,
or restriction-to-polynomial identification is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

abbrev AffineP1Parameters (d : ℕ) : Type := ℝ × (E d →L[ℝ] ℝ)
abbrev CellFunctionL2 (S : Set (E d)) : Type := Lp ℝ 2 (volume.restrict S)

/-- Boundedness supplies a finite measure and an actual pointwise affine
bound; no local L2 or affine-energy premise is supplied. -/
theorem cellAffine_memLp (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (p : AffineP1Parameters d) :
    MemLp (fun x => p.1 + p.2 x) 2 (volume.restrict S) := by
  have hfinite : volume S ≠ ∞ := hbounded.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfinite
  obtain ⟨R, hR, hbound⟩ := hbounded.exists_pos_norm_le
  apply MemLp.of_bound (continuous_const.add p.2.continuous).aestronglyMeasurable
    (‖p.1‖ + ‖p.2‖ * R)
  filter_upwards [ae_restrict_mem hS] with x hx
  calc
    ‖p.1 + p.2 x‖ ≤ ‖p.1‖ + ‖p.2 x‖ := norm_add_le _ _
    _ ≤ ‖p.1‖ + ‖p.2‖ * R := add_le_add le_rfl
      ((p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hbound x hx) (norm_nonneg _)))

def cellAffineLinear (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : AffineP1Parameters d →ₗ[ℝ] CellFunctionL2 S where
  toFun p := (cellAffine_memLp S hS hbounded p).toLp (fun x => p.1 + p.2 x)
  map_add' p q := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded (p + q)),
      Lp.coeFn_add ((cellAffine_memLp S hS hbounded p).toLp _) ((cellAffine_memLp S hS hbounded q).toLp _),
      MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded p),
      MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded q)] with x hsum hadd hp hq
    rw [hsum, hadd, Pi.add_apply, hp, hq]
    change p.1 + q.1 + (p.2 x + q.2 x) = (p.1 + p.2 x) + (q.1 + q.2 x)
    ring
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded (c • p)),
      Lp.coeFn_smul c ((cellAffine_memLp S hS hbounded p).toLp _),
      MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded p)] with x hsum hsmul hp
    simp only [RingHom.id_apply]
    rw [hsum, hsmul, Pi.smul_apply, hp]
    change c * p.1 + c * p.2 x = c * (p.1 + p.2 x)
    ring

theorem cellAffineLinear_ae (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (p : AffineP1Parameters d) :
    (cellAffineLinear S hS hbounded p : E d → ℝ) =ᵐ[volume.restrict S] (fun x => p.1 + p.2 x) :=
  MemLp.coeFn_toLp (cellAffine_memLp S hS hbounded p)

def cellAffineSpace (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : Submodule ℝ (CellFunctionL2 S) :=
  LinearMap.range (cellAffineLinear S hS hbounded)

theorem mem_cellAffineSpace_iff (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (f : CellFunctionL2 S) :
    f ∈ cellAffineSpace S hS hbounded ↔
      ∃ a : ℝ, ∃ L : E d →L[ℝ] ℝ, f =ᵐ[volume.restrict S] (fun x => a + L x) := by
  constructor
  · rintro ⟨⟨a, L⟩, heq⟩
    refine ⟨a, L, ?_⟩
    rw [← heq]
    exact cellAffineLinear_ae S hS hbounded (a, L)
  · rintro ⟨a, L, hfa⟩
    refine ⟨(a, L), ?_⟩
    exact Lp.ext ((cellAffineLinear_ae S hS hbounded (a, L)).trans hfa.symm)

theorem cellAffineSpace_finiteDimensional (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : FiniteDimensional ℝ (cellAffineSpace S hS hbounded) := by
  unfold cellAffineSpace
  infer_instance

/-- The local range is exactly the set of AE classes of actual affine maps,
not a preselected subset of affine or nodal functions. -/
theorem mem_cellAffineSpace_iff_affineMap (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (f : CellFunctionL2 S) :
    f ∈ cellAffineSpace S hS hbounded ↔
      ∃ a : E d →ᵃ[ℝ] ℝ, f =ᵐ[volume.restrict S] a := by
  rw [mem_cellAffineSpace_iff]
  constructor
  · rintro ⟨a, L, hfa⟩
    exact ⟨AffineMap.const ℝ (E d) a + L.toLinearMap.toAffineMap, hfa⟩
  · rintro ⟨a, hfa⟩
    refine ⟨a 0, a.linear.toContinuousLinearMap, ?_⟩
    filter_upwards [hfa] with x hx
    rw [hx]
    change a x = a 0 + a.linear x
    simpa only [Pi.add_apply, add_comm] using congrFun a.decomp x

/-- The literal restriction of the actual H01 function class to a physical cell. -/
def cellRestriction (Ω : TopologicalSpace.Opens (E d)) (S : Set (E d)) :
    H01 Ω →L[ℝ] CellFunctionL2 S := (restrictL2 S).comp (H01_value Ω)

theorem cellRestriction_ae (Ω : TopologicalSpace.Opens (E d)) (S : Set (E d)) (u : H01 Ω) :
    (cellRestriction Ω S u : E d → ℝ) =ᵐ[volume.restrict S] H01_value Ω u :=
  restrictL2_coeFn S (H01_value Ω u)

variable {ι : Type*}

/-- ALL H01 functions that are affine almost everywhere on every cell.
No choice of nodes or chosen finite-dimensional trial span enters this definition. -/
def fullP1 (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    Submodule ℝ (H01 Ω) :=
  ⨅ i, (cellAffineSpace (cells i) (hcell i) (hbounded i)).comap
    (cellRestriction Ω (cells i)).toLinearMap

theorem mem_fullP1_iff_range (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (u : H01 Ω) :
    u ∈ fullP1 Ω cells hcell hbounded ↔
      ∀ i, cellRestriction Ω (cells i) u ∈ cellAffineSpace (cells i) (hcell i) (hbounded i) := by
  simp only [fullP1, Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]

/-- Exact AE polynomial semantics for the full P1 space. -/
theorem mem_fullP1_iff (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (u : H01 Ω) :
    u ∈ fullP1 Ω cells hcell hbounded ↔
      ∀ i, ∃ a : ℝ, ∃ L : E d →L[ℝ] ℝ,
        H01_value Ω u =ᵐ[volume.restrict (cells i)] (fun x => a + L x) := by
  rw [mem_fullP1_iff_range]
  constructor
  · intro hu i
    obtain ⟨a, L, hfa⟩ := (mem_cellAffineSpace_iff _ (hcell i) (hbounded i) _).mp (hu i)
    exact ⟨a, L, (cellRestriction_ae Ω (cells i) u).symm.trans hfa⟩
  · intro hu i
    obtain ⟨a, L, hfa⟩ := hu i
    exact (mem_cellAffineSpace_iff _ (hcell i) (hbounded i) _).mpr
      ⟨a, L, (cellRestriction_ae Ω (cells i) u).trans hfa⟩

theorem mem_fullP1_iff_affineMap (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (u : H01 Ω) :
    u ∈ fullP1 Ω cells hcell hbounded ↔
      ∀ i, ∃ a : E d →ᵃ[ℝ] ℝ, H01_value Ω u =ᵐ[volume.restrict (cells i)] a := by
  rw [mem_fullP1_iff_range]
  constructor
  · intro hu i
    obtain ⟨a, hfa⟩ := (mem_cellAffineSpace_iff_affineMap _ (hcell i) (hbounded i) _).mp (hu i)
    exact ⟨a, (cellRestriction_ae Ω (cells i) u).symm.trans hfa⟩
  · intro hu i
    obtain ⟨a, hfa⟩ := hu i
    exact (mem_cellAffineSpace_iff_affineMap _ (hcell i) (hbounded i) _).mpr
      ⟨a, (cellRestriction_ae Ω (cells i) u).trans hfa⟩

/-- Map the full space to the product of ALL local affine restrictions. -/
def fullP1RestrictionMap (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    fullP1 Ω cells hcell hbounded →ₗ[ℝ] ∀ i, cellAffineSpace (cells i) (hcell i) (hbounded i) where
  toFun u i := ⟨cellRestriction Ω (cells i) (u : H01 Ω),
    (mem_fullP1_iff_range Ω cells hcell hbounded (u : H01 Ω)).mp u.property i⟩
  map_add' u v := by
    funext i
    apply Subtype.ext
    exact map_add (cellRestriction Ω (cells i)) (u : H01 Ω) (v : H01 Ω)
  map_smul' c u := by
    funext i
    apply Subtype.ext
    exact map_smul (cellRestriction Ω (cells i)) c (u : H01 Ω)

variable [Fintype ι]

/-- AE cell coverage and the genuine H01 zero-outside property make the
local restriction product injective. No global nodal welding is used. -/
theorem fullP1RestrictionMap_injective (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    Function.Injective (fullP1RestrictionMap Ω cells hcell hbounded) := by
  intro u v huv
  apply Subtype.ext
  apply H01_value_injective Ω
  apply Lp.ext
  have hrestrict (i : ι) : cellRestriction Ω (cells i) (u : H01 Ω) =
      cellRestriction Ω (cells i) (v : H01 Ω) :=
    congrArg Subtype.val (congrFun huv i)
  have hae (i : ι) : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ cells i →
      H01_value Ω (u : H01 Ω) x = H01_value Ω (v : H01 Ω) x := by
    apply (ae_restrict_iff' (hcell i)).mp
    have heq : (cellRestriction Ω (cells i) (u : H01 Ω) : E d → ℝ) =ᵐ[volume.restrict (cells i)]
        (cellRestriction Ω (cells i) (v : H01 Ω) : E d → ℝ) := by rw [hrestrict i]
    exact (cellRestriction_ae Ω (cells i) (u : H01 Ω)).symm.trans
      (heq.trans (cellRestriction_ae Ω (cells i) (v : H01 Ω)))
  have hall : ∀ᵐ x ∂(volume : Measure (E d)), ∀ i, x ∈ cells i →
      H01_value Ω (u : H01 Ω) x = H01_value Ω (v : H01 Ω) x := ae_all_iff.mpr hae
  have hzero_u := (H01_zero_outside Ω (u : H01 Ω).property).1
  have hzero_v := (H01_zero_outside Ω (v : H01 Ω).property).1
  filter_upwards [hcover, hall, hzero_u, hzero_v] with x hc ha hu0 hv0
  by_cases hx : x ∈ (Ω : Set (E d))
  · obtain ⟨i, hi⟩ := hc hx
    exact ha i hi
  · exact (hu0 hx).trans (hv0 hx).symm

/-- Finite-dimensionality of the defined FULL P1 space is derived from
actual finite local affine ranges and an injective restriction map. -/
theorem fullP1_finiteDimensional (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (fullP1 Ω cells hcell hbounded) := by
  letI (i : ι) : FiniteDimensional ℝ (cellAffineSpace (cells i) (hcell i) (hbounded i)) :=
    cellAffineSpace_finiteDimensional (cells i) (hcell i) (hbounded i)
  exact FiniteDimensional.of_injective (fullP1RestrictionMap Ω cells hcell hbounded)
    (fullP1RestrictionMap_injective Ω cells hcell hbounded hcover)

theorem fullP1_finiteDimensional_of_cover (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) (hcover : (Ω : Set (E d)) ⊆ ⋃ i, cells i) :
    FiniteDimensional ℝ (fullP1 Ω cells hcell hbounded) :=
  fullP1_finiteDimensional Ω cells hcell hbounded
    (Filter.Eventually.of_forall (fun _ hx => mem_iUnion.mp (hcover hx)))

end RitzMain.Analysis.Sobolev
