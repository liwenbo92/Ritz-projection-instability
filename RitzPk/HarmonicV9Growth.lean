import RitzPk.HarmonicV9Continuous
import RitzPk.HarmonicV9Row
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Completion.Inputs Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

def SumRate (hd : 2 ≤ d) (k : ℕ) (M : ℕ → MappedMesh Ω) (C : StructuralConstants d Ω)
    (f : ℕ → E d → ℝ) : Prop :=
  ∃ F : Pack Ω, (∀ j, (F.source j : E d → ℝ) = f j) ∧ F.common ⊆ C.support ∧
    let u := F.input continuousCoefficient
    let v := F.value continuousCoefficient
    Continuous v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧ tsupport v ⊆ C.support ∧
      H01_value Ω u =ᵐ[volume] v ∧ physicalEssentialSup Ω u = 1 ∧
      (∀ j : ℕ, C.signal*C.growth^j / (j+1:ℝ) ≤
        (physicalEssentialSup Ω (mappedRitz hd k (M j) u)).toReal) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, 1 ≤ j → b*C.growth^j ≤
        (physicalEssentialSup Ω (mappedRitz hd k (M (2*j)) u)).toReal

open Completion.Geometry.PersistentCommonInput
theorem rate (hd : 2 ≤ d) {P : Constants Ω ell} {M : ℕ → MappedMesh Ω}
    (Q : ∀ j, Row (M j) k P j)
    (hs : ∀ j, tsupport ((Q j).cert.input : E d → ℝ) ⊆ interior ((M j).T (Q j).R.host).cell)
    (hz : ∀ j, ∃ V : TopologicalSpace.Opens (E d), (V : Set (E d)) ⊆ ((M j).T (Q j).R.host).cell ∧
      ∃ (hv : V ≤ Ω) (z : H01 V), (Q j).cert.dual.val = H01_inclusion hv z)
    (hc : ∀ j, ((M j).T (Q j).R.host).cell ⊆ P.C.support)
    (hp : Pairwise (fun i j => Disjoint ((M i).T (Q i).R.host).cell ((M j).T (Q j).R.host).cell))
    (he : ∀ j, ‖H01_gradient Ω (H01_test Ω (Q j).cert.input)‖ ≤ P.C.sourceEnergy*(1/2 : ℝ)^j) :
    SumRate hd k (fun j => (Q j).R.mesh) P.C (fun j => (Q j).cert.input) := by
  let F : Pack Ω := {
    source := fun j => (Q j).cert.input
    host := fun j => ((M j).T (Q j).R.host).cell
    common := P.C.support
    commonCompact := P.C.compact
    hostCommon := hc
    disjoint := hp
    sourceSupport := fun j => (hs j).trans interior_subset
    sourceRange := fun j x => ⟨(Q j).positive x,(le_abs_self _).trans
      ((affineTest_essential_bound_iff (D := Ω) (Q j).cert.input 1 zero_le_one).mp
        (by rw [ENNReal.ofReal_one]; exact (Q j).cert.unit.le) x)⟩
    unit := fun j => (Q j).cert.unit
    bounded := (M 0).bounded
    CE := P.C.sourceEnergy
    pos := P.C.sourceEnergy_nonneg
    decay := he }
  let W := fun j => H01_test Ω (F.source j)
  let z := fun j => (Q j).cert.dual.val
  have orth (i j : ℕ) (hij : i ≠ j) : H01_dirichlet Ω (W i) (z j) = 0 := by
    obtain ⟨V,hV,hv,w,hw⟩ := hz j
    let U := AvailableHost.hostOpen (M i) (Q i).R.host
    let φ : TestFunction U ℝ ⊤ := ⟨F.source i,(F.source i).contDiff,(F.source i).hasCompactSupport,hs i⟩
    unfold z
    rw [hw]
    exact open_hosts_test_dual_zero (AvailableHost.hostOpen_inside _ _) hv
      ((hp hij).mono interior_subset hV) φ w
  have ha := continuousCoefficient_range
  have habs (j) : |continuousCoefficient j| ≤ 1 := by
    rw [abs_of_nonneg (ha j).1]; exact (ha j).2
  let u := F.input continuousCoefficient
  have low (j : ℕ) : P.C.signal*P.C.growth^j / (j+1:ℝ) ≤
      (physicalEssentialSup Ω (mappedRitz hd k (Q j).R.mesh u)).toReal := by
    let T := (Q j).R.mesh.pkStage k
    have hh := fixedSeries_pairing Ω W z continuousCoefficient (F.summable hd _ habs) orth j
    have a := mul_le_mul_of_nonneg_left (Q j).cert.signal_bound (ha j).1
    have bound : continuousCoefficient j * (P.C.signal*P.C.growth^j) ≤ |H01_dirichlet Ω u (z j)| := by
      change _ ≤ |H01_dirichlet Ω (fixedSeries Ω W continuousCoefficient) (z j)|
      rw [hh,abs_mul,abs_of_nonneg (ha j).1]
      exact a
    have b := (reaction_lower_bound Ω T.V (T.ritz hd) (T.ritz_mem hd) (T.ritz_variational hd)
      T.supFinite (Q j).cert.dual zero_lt_one (Q j).cert.allProbe u bound).2
    rw [div_one,continuousCoefficient,one_div,inv_mul_eq_div] at b
    exact b
  exact ⟨F,fun _ => rfl,Subset.rfl,F.continuous _ ha continuousCoefficient_tendsto,
    F.value_range _ ha,F.value_support _,F.input_value_ae hd _ habs,
    F.input_unit hd _ ha 0 (by norm_num [continuousCoefficient]),low,
    even P.C.growth_gt_one P.C.signal_pos low⟩
end RitzPk.AffineInterior.Harmonic
end
