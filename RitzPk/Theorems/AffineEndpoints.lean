import RitzPk.Certificates.StageFinish
import RitzPk.Compatibility.SimplicialPkRitz
import RitzMain.Realization.AdmissibleRitzBackground

/-! G01/G20/G21: actual affine meshes and the common end-to-end consumer.
The missing producer is the higher-degree physical seed/host completion
for every requested generation and exterior level. These theorems are
explicitly conditional on that producer and do not close G01/G20/G21. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open RitzMain.Analysis.ScaleSelection
open scoped ENNReal Distributions Topology
variable {d : ℕ}

def affineTrialStage (D : TopologicalSpace.Opens (E d)) (hD : Bornology.IsBounded (D : Set (E d)))
    (k : ℕ) (M : BoundaryFittedMesh D) : TrialStage d where
  D := D
  bounded := hD
  V := simplicialFullPk D k M.complex
  finite := simplicialFullPk_finiteDimensional D k M.complex M.finite_faces M.carrier_eq
  supFinite := by
    classical
    intro v
    letI : Fintype (simplicialTopCells M.complex) := (simplicialTopCells_finite M.complex M.finite_faces).fintype
    exact fullAffineP_essentialSup_ne_top D (fun _ => k) _ _ _
      (simplicialTopCellHull_ae_cover D M.complex M.finite_faces M.carrier_eq) v

theorem affineTrialStage_ritz (D : TopologicalSpace.Opens (E d)) (hD : Bornology.IsBounded (D : Set (E d)))
    (k : ℕ) (M : BoundaryFittedMesh D) (hd : 2 ≤ d) :
    (affineTrialStage D hD k M).ritz hd = simplicialPkRitz hd D hD k M.complex M.finite_faces M.carrier_eq := by
  classical
  letI : Fintype (simplicialTopCells M.complex) := (simplicialTopCells_finite M.complex M.finite_faces).fintype
  rfl

/-- A physical completion at a fixed m,J. All mesh diameters and shape
bounds refer to the actual trusted mesh, not abstract scalar proxies. -/
structure AffineCompletion (D : TopologicalSpace.Opens (E d)) (hD : Bornology.IsBounded (D : Set (E d)))
    (k : ℕ) (K : Set (E d)) (s C κ : ℝ) where
  mesh : BoundaryFittedMesh D
  certificate : PositiveStageCertificate (affineTrialStage D hD k mesh) K s C
  shape : mesh.ShapeBound κ
  K_interior : K ⊆ (D : Set (E d))

/-- Producer contract for a dyadic affine background. It exposes the
exact remaining physical work; the proof of strong growth is *not* a field.
D and hD may come from a fixed exact Ω or an admitted B1–B3 sequence. -/
structure AffineSupply (D : ℕ → TopologicalSpace.Opens (E d))
    (hD : ∀ m, Bornology.IsBounded (D m : Set (E d))) (k : ℕ) (K : Set (E d))
    (start : ℕ) (a b ρ B c γ C κ CE : ℝ) where
  complete : ∀ m, start ≤ m → ∀ J : ℕ,
    AffineCompletion (D m) (hD m) k K (c*γ^J) C κ
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    M.minDiameter ≤ M.maxDiameter ∧ a*dyadic m*ρ^J ≤ M.minDiameter ∧ M.maxDiameter ≤ b*dyadic m
  -- Conservative squared energy envelope, from s^(d−2) at d≥3.
  energy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (D m) (H01_test (D m) (complete m hm J).certificate.input)‖^2 ≤ CE^2*dyadic m*B^J

/-- Conditional dyadic family finish. This is a concrete producer/consumer
boundary for first affine endpoints: the selected level is genuinely
linear, the certificate is instantiated on the resulting actual mesh,
and the finite Ritz equation is used for the output. -/
theorem affineSupply_strong (hd : 2 ≤ d) (D : ℕ → TopologicalSpace.Opens (E d))
    (hD : ∀ m, Bornology.IsBounded (D m : Set (E d))) (k : ℕ) (K : Set (E d))
    (start : ℕ) (a b ρ B c γ C κ CE : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hc : 0 < c) (hγ : 1 < γ) (hC : 0 < C) (hCE : 0 ≤ CE)
    (P : AffineSupply D hD k K start a b ρ B c γ C κ CE) (Λ ν : ℝ) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (n₀ M : ℕ) (hready : ∀ J, start ≤ linearLevel n₀ M J) (L : ℝ), 2 ≤ M ∧ 0 < L ∧
      let S := fun J => P.complete (linearLevel n₀ M J) (hready J) J
      (∀ J, 1 ≤ J →
        0 < (S J).mesh.minDiameter ∧ Λ*((S J).mesh.maxDiameter)^ν ≤ (S J).mesh.minDiameter ∧
        1+|Real.log (S J).mesh.minDiameter| ≤ L*(1+(J:ℝ)) ∧
        (S J).certificate.output hd ≠ ⊤ ∧ (c/C)*γ^J ≤ ((S J).certificate.output hd).toReal ∧
        (3 ≤ d → ‖H01_gradient (D (linearLevel n₀ M J))
          (H01_test _ (S J).certificate.input)‖ ≤ CE*(1/2:ℝ)^J)) ∧
      Tendsto (fun J => (S J).mesh.maxDiameter) atTop (𝓝 0) ∧
      (∀ p : ℝ, 0 ≤ p → Tendsto (fun J => ((S J).certificate.output hd).toReal /
        (1+|Real.log (S J).mesh.minDiameter|)^p) atTop atTop ∧
        ∀ A : ℝ, 0 < A → ∀ᶠ J : ℕ in atTop, A*(1+|Real.log (S J).mesh.minDiameter|)^p < ((S J).certificate.output hd).toReal) := by
  obtain ⟨mStar,hmStar,hsmall⟩ := exists_admissible_start b start
  obtain ⟨n₀,M,hn,hM,hth,hE⟩ := linearLevel_exists ha hb hρ hρ1 hB hΛ hν mStar
  have hr (J : ℕ) : start ≤ linearLevel n₀ M J := hmStar.trans (hn.trans (Nat.le_add_right _ _))
  let S := fun J => P.complete (linearLevel n₀ M J) (hr J) J
  obtain ⟨L,hL,hgeom,href⟩ := linearLevel_mesh_finish ha ha1 hb hρ hρ1 hΛ hν mStar n₀ M hn hM hsmall hth
    (fun J => (S J).mesh.minDiameter) (fun J => (S J).mesh.maxDiameter) (fun J _ => P.minmax _ (hr J) J)
  refine ⟨n₀,M,hr,L,hM,hL,?_,href,?_⟩
  · intro J hJ
    obtain ⟨hmin,hgrade,hlog⟩ := hgeom J hJ
    obtain ⟨hfin,hout⟩ := (S J).certificate.output_bound hd hC
    have hg : (c/C)*γ^J ≤ ((S J).certificate.output hd).toReal := by convert hout using 1 <;> ring
    refine ⟨hmin,hgrade,hlog,hfin,hg,?_⟩
    intro hd3
    apply energy_norm_finish _ CE (norm_nonneg _) hCE J
    exact (P.energy hd3 _ (hr J) J).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hE J) (sq_nonneg CE))
  · exact positiveStageFamily_polylog hd (fun J => affineTrialStage (D (linearLevel n₀ M J)) (hD _) k (S J).mesh)
      K c γ C L hc hγ hC hL (fun J => (S J).certificate) (fun J => (S J).mesh.minDiameter) (fun J hJ => (hgeom J hJ).2.2)

/-- These proposition-valued producer specifications are not theorems.
They locate the actual construction missing between the seed and G01/G20.
The common compact K and structural constants are selected before Λ,ν. -/
def ExactAffineProducer (D : TopologicalSpace.Opens (E d)) (hD : Bornology.IsBounded (D : Set (E d))) (k : ℕ) : Prop :=
  ∃ (K : Set (E d)) (start : ℕ) (a b ρ B c γ C κ CE : ℝ),
    IsCompact K ∧ K ⊆ (D : Set (E d)) ∧ 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < ρ ∧ ρ < 1 ∧
    0 ≤ B ∧ 0 < c ∧ 1 < γ ∧ 0 < C ∧ 0 < κ ∧ 0 ≤ CE ∧
    Nonempty (AffineSupply (fun _ => D) (fun _ => hD) k K start a b ρ B c γ C κ CE)

/-- Only the retained tail of the actual B1–B3 background is needed.
Before start, `D` is extended arbitrarily by the bounded Ω; no claim is
made about G.D before its admission threshold. -/
def admittedBackgroundDomain {Ω : TopologicalSpace.Opens (E d)} (G : AdmissibleRitzBackground Ω) (m : ℕ) : TopologicalSpace.Opens (E d) :=
  if G.start ≤ m then G.D m else Ω

theorem admittedBackgroundDomain_le {Ω : TopologicalSpace.Opens (E d)} (G : AdmissibleRitzBackground Ω) (m : ℕ) :
    admittedBackgroundDomain G m ≤ Ω := by
  unfold admittedBackgroundDomain
  split_ifs with h
  · exact G.inner m h
  · exact le_rfl

-- G20 must additionally retain every boundary-contact cell and the exact
-- `G.final_boundary_geometry` conclusions. The physical producer for it
-- is intentionally not fabricated here. G21 uses the trusted C² supplier
-- first, then exactly that G20 producer, without adding nesting.
end RitzPk
