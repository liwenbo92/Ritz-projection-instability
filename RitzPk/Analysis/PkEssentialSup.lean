import RitzPk.Analysis.FullAffinePk
import RitzMain.Realization.H01FiniteDimensionalEssentialSup

/-! The true essential supremum is finite before converting it to a real
number. Use the verified fixed finite-dimensional inclusion into L∞. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]

section
variable (Ω : TopologicalSpace.Opens (E d)) (degree : ι → ℕ) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)

include hcover in
theorem fullAffineP_essentialSup_ne_top (u : fullAffineP Ω degree cells hcell hbounded) :
    eLpNorm (H01_value Ω (u : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  classical
  have hp := (mem_fullAffineP_iff Ω degree cells hcell hbounded (u : H01 Ω)).mp u.property
  choose c hc using hp
  have hb (i : ι) := cellPolynomial_bound (degree i) (cells i) (hbounded i) (c i)
  choose C hC using hb
  apply essentialSup_ne_top_of_finite_local_bounds Ω cells hcell hcover (u : H01 Ω) C
  intro i
  filter_upwards [hc i, ae_restrict_mem (hcell i)] with x hx hxcell
  rw [hx]
  exact hC i x hxcell

def fullAffinePLpTop : fullAffineP Ω degree cells hcell hbounded →L[ℝ]
    Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  letI := fullAffineP_finiteDimensional Ω degree cells hcell hbounded hcover
  exact H01_finiteDimensionalLpTop Ω _ (fullAffineP_essentialSup_ne_top Ω degree cells hcell hbounded hcover)

theorem fullAffinePLpTop_ae (u : fullAffineP Ω degree cells hcell hbounded) :
    fullAffinePLpTop Ω degree cells hcell hbounded hcover u =ᵐ[volume.restrict (Ω : Set (E d))]
      H01_value Ω (u : H01 Ω) :=
  @H01_finiteDimensionalLpTop_ae d Ω (fullAffineP Ω degree cells hcell hbounded)
    (fullAffineP_finiteDimensional Ω degree cells hcell hbounded hcover)
    (fullAffineP_essentialSup_ne_top Ω degree cells hcell hbounded hcover) u

theorem fullAffinePLpTop_norm (u : fullAffineP Ω degree cells hcell hbounded) :
    ‖fullAffinePLpTop Ω degree cells hcell hbounded hcover u‖ =
      (eLpNorm (H01_value Ω (u : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d)))).toReal :=
  @H01_finiteDimensionalLpTop_norm d Ω (fullAffineP Ω degree cells hcell hbounded)
    (fullAffineP_finiteDimensional Ω degree cells hcell hbounded hcover)
    (fullAffineP_essentialSup_ne_top Ω degree cells hcell hbounded hcover) u

end

/-- Every zero-extended inner full-space function has exactly the same
restricted essential norm on the actual outer domain. -/
theorem inclusion_eLpNorm (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω) (u : H01 D)
    (p : ℝ≥0∞) : eLpNorm (H01_value Ω (H01_inclusion h u)) p (volume.restrict (Ω : Set (E d))) =
      eLpNorm (H01_value D u) p (volume.restrict (D : Set (E d))) := by
  rw [← H01_value_eLpNorm_eq_restrict, H01_inclusion_value, H01_value_eLpNorm_eq_restrict]

end RitzPk
