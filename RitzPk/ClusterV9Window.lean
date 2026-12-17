import RitzPk.ChoiceV5Joint
import RitzPk.ClusterV5Levels
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

theorem change_unit (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω) (hell : 0 < ell)
    {a q : ℝ} (hw : Windows B 1 a q) : Windows B ell a q := by
  obtain ⟨K,A,T,hk,ha,h⟩ := hw
  let c := log₂ ell
  refine ⟨K,A+|(1-K)*c|,T+c,hk,by positivity,?_⟩
  intro t ht
  obtain ⟨i,hi,hu,hm⟩ := h (t-c) (by linarith)
  have hp := (Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh i)).2
  have he : log₂ (ell/(B.mesh i).maxDiameter) =
      c + log₂ (1/(B.mesh i).maxDiameter) := by
    unfold c log₂
    rw [Real.log_div hell.ne' hp.ne',Real.log_div one_ne_zero hp.ne',Real.log_one]
    ring
  refine ⟨i,?_,?_,hm⟩
  · rw [he]; linarith
  · rw [he]; linarith [le_abs_self ((1-K)*c)]

def Uniform (B : Sequence Ω) (μ : ℝ) :=
    ∀ j, μ*(B.realization j).mesh.maxDiameter ≤ (B.realization j).mesh.minDiameter

theorem neighbors {B : Sequence Ω} {μ : ℝ} (hm : 0 < μ) (hu : Uniform B μ) :
    LocalNeighborComparability B := by
  intro K _ _
  let D := max 1 μ⁻¹
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D,le_max_left _ _,Eventually.of_forall ?_⟩
  intro j i t _ _
  let M := (B.realization j).mesh
  have h (u v : Fin M.n) : diam (M.T u).cell ≤ D * diam (M.T v).cell := by
    have hv : M.minDiameter ≤ diam (M.T v).cell := csInf_le M.diameterValues_finite.bddBelow ⟨v,rfl⟩
    have hx : diam (M.T u).cell ≤ M.maxDiameter := le_csSup M.diameterValues_finite.bddAbove ⟨u,rfl⟩
    exact hx.trans (((le_inv_mul_iff₀ hm).mpr ((hu j).trans hv)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) diam_nonneg))
  exact ⟨(div_le_iff₀' hd).mpr (h i t),h t i⟩

theorem quasi_uniform_E2 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    {μ : ℝ} (hμ : 0 < μ) (hu : Uniform B μ)
    (bad : VanishingBadVolume B) (clusters : BoundedExceptionalClusters B) (hell : 0 < ell)
    (supply : (∃ (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ m ≥ N, ∃ i,
       a*dyadic m ≤ (B.realization i).mesh.maxDiameter ∧
       (B.realization i).mesh.maxDiameter ≤ b*dyadic m) ∨
      (∃ K A T : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ t ≥ T, ∃ i,
        t ≤ Real.log (1/(B.realization i).mesh.maxDiameter) ∧
        Real.log (1/(B.realization i).mesh.maxDiameter) ≤ K*t+A)) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → JointClusters B k hd C ell Λ ν := by
  obtain ⟨C,hC⟩ := appendix_E2 hd k hk B hne fine (neighbors hμ hu) bad clusters hell
  let S := clusterSupply B fine
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  rcases supply with ⟨a,b,N,ha,hb,h⟩|⟨K,A,T,hK,hA,h⟩
  · apply hC Λ ν (μ*a/b) 1 hΛ hν (by positivity) hν
    apply change_unit hd S hell
    apply late_dyadic hd S (mul_pos hμ ha) hb N
    intro m hm
    obtain ⟨i,hi,hi'⟩ := h m hm
    exact ⟨i,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hi hμ.le).trans (hu i),hi'⟩
  · apply hC Λ ν μ 1 hΛ hν hμ hν
    apply change_unit hd S hell
    apply natural_windows S (T := T) hK hA
    intro t ht
    obtain ⟨i,hi,hj⟩ := h t ht
    exact ⟨i,hi,hj,hu i⟩
end RitzPk.AffineInterior
