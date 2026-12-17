import RitzPk.HostV9Children
import RitzPk.HostV9Placement
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

theorem polynomial {R : FixedRealization D} (Y : OneHostReplacement R.mesh)
    (q : ℕ) (hpoly : R.mesh.PolynomialGeometryOn q) : Y.mesh.PolynomialGeometryOn q := by
  intro i a
  obtain ⟨p,hp,he⟩ := hpoly (Y.parent i) a
  refine ⟨fun x => p (Y.reference i x),totalDegree_comp_affine hp (Y.reference i),?_⟩
  intro x hx
  exact (congrArg (fun y : E d => y a) (Y.unchanged i hx)).trans
    (he (Y.referenceInto i hx))

structure Step (hd : 2 ≤ d) (R : FixedRealization D) (i : Fin R.mesh.n) (k n : ℕ)
    (κ L' c ρ B γ c₀ E₀ : ℝ) where
  Y : OneHostReplacement R.mesh
  selected : Y.host = i
  shape : Children R i Y κ L'
  full : ∀ r, (R.mesh.pkStage r).V ≤ (Y.mesh.pkStage r).V
  geometry : ∀ q, R.mesh.PolynomialGeometryOn q → Y.mesh.PolynomialGeometryOn q
  minimum : min R.mesh.minDiameter (c * diam (R.mesh.T i).cell * ρ^n) ≤ Y.mesh.minDiameter
  w : TestFunction D ℝ ⊤
  support : tsupport (w : E d → ℝ) ⊆ (region R i : Set (E d))
  positive : ∀ x, 0 ≤ w x
  unit : eLpNorm (w : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) = 1
  output : let m := physicalEssentialSup D ((Y.mesh.pkStage k).ritz hd (H01_test D w))
           m ≠ ⊤ ∧ c₀ * γ^n ≤ m.toReal
  energy : ‖H01_gradient D (H01_test D w)‖ ≤ E₀ * scale d (diam (R.mesh.T i).cell) * B^n
  z : H01 D
  member : z ∈ (Y.mesh.pkStage k).V
  compactDual : Tight (region R i) z
  signal : c₀ * γ^n * (diam (R.mesh.T i).cell)^(d-2) ≤ H01_dirichlet D (H01_test D w) z
  reaction : Reaction (region R i) Y.mesh (fun j => Y.parent j = i)
    k z ((diam (R.mesh.T i).cell)^(d-2))

theorem Reaction.scale {U : TopologicalSpace.Opens (E d)} {N : MappedMesh D}
    {p : Fin N.n → Prop} {z : H01 D} {C : ℝ} (h : Reaction U N p k z C) (a : ℝ) :
    Reaction U N p k (a • z) (|a| * C) := by
  intro v
  obtain ⟨hf,hv⟩ := h v
  refine ⟨hf,?_⟩
  rw [map_smul]
  have he : (∫ x in (U : Set (E d)), inner ℝ (v.gradient x) ((a • H01_gradient D z) x)) =
      a * ∫ x in (U : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a (H01_gradient D z))] with x hx
    rw [hx,Pi.smul_apply,real_inner_smul_right]
  rw [he,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

end RitzPk.Resolution.V09
