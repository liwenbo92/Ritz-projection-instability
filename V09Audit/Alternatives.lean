import RitzPk.ChartV9Mesh
import V09Audit.Exclusion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion Completion.Public Completion.Geometry Completion.Public.ChartsV09
open scoped Classical Topology Distributions ENNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def Through (W : Ambient Ω) (m : WithTop ℕ∞) : Prop :=
  ∀ s : simplicialTopCells W.mesh.complex,
    let K := simplicialTopCellHull W.mesh.complex s
    ∃ (f : E d → E d) (U : Set (E d)), EqOn f W.F K ∧ IsOpen U ∧ K ⊆ U ∧
      ContDiffOn ℝ m f U ∧ ∀ x ∈ U, ∃ A : E d ≃L[ℝ] E d,
        fderiv ℝ f x = A.toContinuousLinearMap

theorem through {W : Ambient Ω} {q : ℕ} (R : Realized W q)
    {m : WithTop ℕ∞} (hm : m ≠ 0)
    (h : ∀ i, ContDiff ℝ m (R.mesh.T i).forward) : Through W m := by
  intro s
  obtain ⟨i,rfl⟩ := R.enumeration.surjective s
  intro K
  let f := (R.mesh.T i).forward
  let U := (fderiv ℝ f) ⁻¹' range ((↑) : (E d ≃L[ℝ] E d) → E d →L[ℝ] E d)
  have hK : K = (R.mesh.T i).refCell := (R.reference i).symm
  refine ⟨f,U,hK.symm ▸ R.agrees i,
    ContinuousLinearEquiv.isOpen.preimage ((h i).continuous_fderiv hm),?_,(h i).contDiffOn,?_⟩
  · intro x hx
    obtain ⟨A,hA⟩ := (R.regularCell i).nonsingular x (hK ▸ hx)
    exact ⟨A,hA.symm⟩
  · rintro x ⟨A,hA⟩
    exact ⟨A,hA.symm⟩

theorem appendix_B (hd : 2 ≤ d) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty) :
    (HasOneSidedLipschitzBoundary (Ω : Set (E d)) → Nonempty (Ambient Ω)) ∧
    (∀ m : ℕ, 1 ≤ m → HasOneSidedRegularBoundary (Ω : Set (E d)) m →
      ∃ W : Ambient Ω, Through W m) ∧
    (HasOneSidedSmoothBoundary (Ω : Set (E d)) →
      ∃ W : Ambient Ω, Through W ∞) := by
  refine ⟨ChartsV09.lipschitz hd hb hn,?_,?_⟩
  · intro m hm h
    obtain ⟨W,R,hR⟩ := ChartsV09.finite hd hm hb hn h
    exact ⟨W,through R (by exact_mod_cast (show m ≠ 0 by omega)) hR⟩
  · intro h
    obtain ⟨W,R,hR⟩ := ChartsV09.smooth hd hb hn h
    exact ⟨W,through R (by simp) hR⟩
end RitzPk.V09Audit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Completion.Inputs Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

def Quantified (B : IntrinsicApproximation.Sequence Ω) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ) : Prop :=
  ∃ F : IntrinsicStrongFamily Ω hd .nonnegative C ell Λ ν,
    ∃ idx : ℕ → ℕ, Tendsto idx atTop atTop ∧
    ∃ R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh,
      (∀ j, F.stage j = IntrinsicStage.ofMesh (R j).mesh (fun _ => k)) ∧
      (∀ j, (B.realization (idx j)).mesh.WholeMapAffine (R j).host) ∧
      (∀ j, tsupport (F.source j : E d → ℝ) ⊆
        ((B.realization (idx j)).mesh.T (R j).host).cell) ∧
      (∀ j, Λ*((B.realization (idx j)).mesh.maxDiameter)^ν ≤ (R j).mesh.minDiameter) ∧
      MeshApproximation (fun j => (R j).mesh) (fun _ _ => k) ∧
      MeshRitzConverges (fun j => (R j).mesh) (fun _ _ => k) hd ∧
      Excluded B idx R ∧ VolumeControl B idx R ∧
      (3 ≤ d → SumRate hd k (fun j => (R j).mesh) C (fun j => F.source j)) ∧
      (3 ≤ d → Selection.FixedOnMeshes hd k (fun j => (R j).mesh) C ell)

theorem application_E2 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    {μ : ℝ} (hμ : 0 < μ) (hu : Uniform B μ)
    (bad : VanishingBadVolume B) (clusters : BoundedExceptionalClusters B) (hell : 0 < ell)
    (supply : (∃ (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ m ≥ N, ∃ i,
       a*dyadic m ≤ (B.realization i).mesh.maxDiameter ∧
       (B.realization i).mesh.maxDiameter ≤ b*dyadic m) ∨
      (∃ K A T : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ t ≥ T, ∃ i,
        t ≤ Real.log (1/(B.realization i).mesh.maxDiameter) ∧
        Real.log (1/(B.realization i).mesh.maxDiameter) ≤ K*t+A)) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → Quantified B k hd C ell Λ ν := by
  obtain ⟨C,hC⟩ := exclude_E2 hd k hk B hne fine hμ hu bad clusters hell supply
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,idx,ht,R,hf,ha,hs,hg,happ,hritz,hx,hrest⟩ := hC Λ ν hΛ hν
  exact ⟨F,idx,ht,R,hf,ha,hs,hg,happ,hritz,hx,quantitative hd hx,hrest⟩

end RitzPk.AffineInterior.Harmonic
end
