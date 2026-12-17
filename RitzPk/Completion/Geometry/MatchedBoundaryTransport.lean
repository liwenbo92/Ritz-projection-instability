import RitzPk.Completion.Core.PolynomialGeometry
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory
open scoped Topology NNReal ENNReal

variable {d : ℕ}

/-- A residual bound on a set supplies the actual forward metric bound
on that same set, including when the map has a large translation. -/
theorem map_dist_le_of_residual {s : Set (E d)} {Y : E d → E d} {b : ℝ}
    (hres : ∀ x ∈ s, ∀ y ∈ s,
      dist (Y x-x) (Y y-y) ≤ b*dist x y)
    {x y : E d} (hx : x ∈ s) (hy : y ∈ s) :
    dist (Y x) (Y y) ≤ (1+b)*dist x y := by
  have he : Y x-Y y=(x-y)+((Y x-x)-(Y y-y)) := by abel
  calc
    dist (Y x) (Y y) = ‖(x-y)+((Y x-x)-(Y y-y))‖ := by
      rw [dist_eq_norm,he]
    _ ≤ ‖x-y‖+‖(Y x-x)-(Y y-y)‖ := norm_add_le _ _
    _ = dist x y+dist (Y x-x) (Y y-y) := by
      rw [dist_eq_norm,dist_eq_norm]
    _ ≤ dist x y+b*dist x y := add_le_add le_rfl (hres x hx y hy)
    _ = (1+b)*dist x y := by ring

/-- The lower metric bound is also confined to the supplied set. -/
theorem residual_lower_dist {s : Set (E d)} {Y : E d → E d} {b : ℝ}
    (hres : ∀ x ∈ s, ∀ y ∈ s,
      dist (Y x-x) (Y y-y) ≤ b*dist x y)
    {x y : E d} (hx : x ∈ s) (hy : y ∈ s) :
    (1-b)*dist x y ≤ dist (Y x) (Y y) := by
  have he : x-y=(Y x-Y y)-((Y x-x)-(Y y-y)) := by abel
  have htriangle : dist x y ≤ dist (Y x) (Y y)+dist (Y x-x) (Y y-y) := by
    rw [dist_eq_norm,he]
    simpa only [dist_eq_norm] using
      norm_sub_le (Y x-Y y) ((Y x-x)-(Y y-y))
  have hbnd := hres x hx y hy
  nlinarith

theorem lipschitzOn_of_residual {s : Set (E d)} {Y : E d → E d}
    {b : ℝ} (hb : 0 ≤ b)
    (hres : ∀ x ∈ s, ∀ y ∈ s,
      dist (Y x-x) (Y y-y) ≤ b*dist x y) :
    LipschitzOnWith ⟨1+b,by linarith⟩ Y s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact map_dist_le_of_residual hres hx hy

/-- The inverse is controlled only on the image of the original set.
No global inverse-Lipschitz hypothesis on the given homeomorphism is used. -/
theorem inverse_lipschitzOn_image {s : Set (E d)} (Y : E d ≃ₜ E d)
    {b : ℝ} (hsmall : b ≤ 1/2)
    (hres : ∀ x ∈ s, ∀ y ∈ s,
      dist (Y x-x) (Y y-y) ≤ b*dist x y) :
    LipschitzOnWith (2 : ℝ≥0) Y.symm (Y '' s) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩
  rw [Y.symm_apply_apply,Y.symm_apply_apply]
  have h := residual_lower_dist hres hx hy
  have hnonneg : 0≤dist x y := dist_nonneg
  have hhalf : (1/2 : ℝ)*dist x y ≤ (1-b)*dist x y :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  change dist x y ≤ 2*dist (Y x) (Y y)
  linarith

theorem boundary_image {Ω U : TopologicalSpace.Opens (E d)}
    (Y : E d ≃ₜ E d)
    (himage : Y '' (Ω : Set (E d))=(U : Set (E d))) :
    Y '' frontier (Ω : Set (E d))=frontier (U : Set (E d)) := by
  rw [Y.image_frontier,himage]

/-- A general Hausdorff-null set is transported by a Lipschitz map
defined only on that set. Measurability of the set is unnecessary. -/
theorem hausdorff_image_null {s : Set (E d)} {f : E d → E d}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s)
    {p : ℝ} (hp : 0 ≤ p) (hs : (Measure.hausdorffMeasure p) s=0) :
    (Measure.hausdorffMeasure p) (f '' s)=0 := by
  refine le_antisymm ?_ zero_le
  have h := hf.hausdorffMeasure_image_le hp
  simpa only [hs,mul_zero] using h

/-- Actual original exceptional sets have null images under the given Y
using only the boundary residual premise in the original P11 header. -/
theorem boundary_exception_image_null {Ω : TopologicalSpace.Opens (E d)}
    (Y : E d ≃ₜ E d) {b : ℝ} (hb : 0 ≤ b)
    (hres : ∀ x ∈ frontier (Ω : Set (E d)),
      ∀ y ∈ frontier (Ω : Set (E d)),
      dist (Y x-x) (Y y-y) ≤ b*dist x y)
    {S : Set (E d)} (hS : S ⊆ frontier (Ω : Set (E d)))
    (hnull : (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) S=0) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (Y '' S)=0 := by
  exact hausdorff_image_null ((lipschitzOn_of_residual hb hres).mono hS)
    (Nat.cast_nonneg _) hnull

/-- Conversely, a target boundary null set has a null inverse image
on the original boundary. This is the surface measure, not volume. -/
theorem boundary_exception_inverse_null
    {Ω U : TopologicalSpace.Opens (E d)} (Y : E d ≃ₜ E d)
    {b : ℝ} (hsmall : b ≤ 1/2)
    (himage : Y '' (Ω : Set (E d))=(U : Set (E d)))
    (hres : ∀ x ∈ frontier (Ω : Set (E d)),
      ∀ y ∈ frontier (Ω : Set (E d)),
      dist (Y x-x) (Y y-y) ≤ b*dist x y)
    {S : Set (E d)} (hS : S ⊆ frontier (U : Set (E d)))
    (hnull : (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) S=0) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (Y.symm '' S)=0 := by
  have hinv := inverse_lipschitzOn_image Y hsmall hres
  rw [boundary_image Y himage] at hinv
  exact hausdorff_image_null (hinv.mono hS) (Nat.cast_nonneg _) hnull

/-- Original and target exceptional sets can be removed simultaneously
in the target coordinates of the public conclusion. -/
theorem combined_exception_null {Ω : TopologicalSpace.Opens (E d)}
    (Y : E d ≃ₜ E d) {b : ℝ} (hb : 0 ≤ b)
    (hres : ∀ x ∈ frontier (Ω : Set (E d)),
      ∀ y ∈ frontier (Ω : Set (E d)),
      dist (Y x-x) (Y y-y) ≤ b*dist x y)
    {S T : Set (E d)} (hS : S ⊆ frontier (Ω : Set (E d)))
    (hSnull : (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) S=0)
    (hTnull : (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) T=0) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (T ∪ Y '' S)=0 := by
  refine le_antisymm ?_ zero_le
  have h := measure_union_le (μ := Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ))
    T (Y '' S)
  simpa only [hTnull,boundary_exception_image_null Y hb hres hS hSnull,
    zero_add] using h

end RitzPk.Completion.Geometry.Matched
