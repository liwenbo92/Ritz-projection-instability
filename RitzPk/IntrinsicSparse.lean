import RitzPk.IntrinsicSparseBounds
import RitzPk.IntrinsicBankBuild

/-!
# A single sparse family for all polynomial grading requests

There is no linear logarithm requirement on the sparse label. The
canonical depth is retained explicitly and dominates that label.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

structure Sparse (B : AffineInteriorFamily Ω κ) (k : ℕ) (hd : 2 ≤ d)
    (P : Constants Ω ell) where
  index : ℕ → ℕ
  cofinal : Tendsto index atTop atTop
  depth : ℕ → ℕ
  depth_ge : ∀ j, j ≤ depth j
  row : ∀ j, Row (B.mesh (index j)) k P (depth j)
  fine : Tendsto (fun j => (row j).R.mesh.maxDiameter) atTop (𝓝 0)
  every_grading : ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ᶠ j in atTop,
    Λ*((row j).R.mesh.maxDiameter)^ν ≤ (row j).R.mesh.minDiameter
  powers : ∀ p : ℝ, 0 ≤ p → Tendsto (fun j => ((row j).cert.output hd).toReal /
    (logScale ell (row j).R.mesh.minDiameter)^p) atTop atTop
  logarithmic : ∀ j, (P.C.signal/P.C.growth)*Real.exp
    ((Real.log P.C.growth/logConstant P)*logScale ell (row j).R.mesh.minDiameter /
      Real.log (2+logScale ell (row j).R.mesh.minDiameter)) ≤ ((row j).cert.output hd).toReal
  energy : 3 ≤ d → ∀ j, ‖H01_gradient Ω (H01_test Ω (row j).cert.input)‖ ≤
    P.C.sourceEnergy*(1/2 : ℝ)^j

variable {B : AffineInteriorFamily Ω κ} {P : Constants Ω ell}

theorem Bank.sparse (hd : 2 ≤ d) (hκ : 0 < κ) (hell : 0 < ell) (F : Bank B k P)
    (hsub : CofinalSubpower (supply B hκ) ell) : Nonempty (Sparse B k hd P) := by
  obtain ⟨W⟩ := SuppliedCofinal.exists_clock hd (supply B hκ) ell P.β hell hsub F.onset
  let Q (j : ℕ) := F.replace (W.index j) (W.ready j) (W.depth j)
  refine ⟨{
    index := W.index
    cofinal := W.cofinal
    depth := W.depth
    depth_ge := W.depthAboveLabel
    row := Q
    fine := ?_
    every_grading := every_grading hd hell W Q
    powers := all_log_powers hd hell W Q
    logarithmic := fun j => actual_logarithmic_growth hd hell W j (Q j)
    energy := ?_ }⟩
  · exact squeeze_zero (fun j => (Completion.Geometry.FixedChart.diameters_pos
      (by omega) (Q j).R.mesh).2.le) (fun j => (Q j).R.maximumUpper) (B.fine.comp W.cofinal)
  · intro hd3 j
    have ht : 0 ≤ log₂ (ell/(B.mesh (W.index j)).maxDiameter) :=
      div_nonneg (zero_le_one.trans (W.lowerTime j)) log_two_pos.le
    exact ((Q j).decay hd3 hell ht (W.energyGate j)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (W.depthAboveLabel j)) P.C.sourceEnergy_nonneg)

theorem Sparse.approximation {hd : 2 ≤ d} (S : Sparse B k hd P)
    (h : MeshApproximation B.mesh (fun _ _ => k)) :
    MeshApproximation (fun j => (S.row j).R.mesh) (fun _ _ => k) := by
  intro u ε hε
  filter_upwards [S.cofinal.eventually (h u ε hε)] with j hj
  obtain ⟨v,hv⟩ := hj
  exact ⟨⟨v.val,(S.row j).R.fullSpace_le k v.property⟩,hv⟩

theorem Sparse.geometric {hd : 2 ≤ d} (S : Sparse B k hd P) (j : ℕ) :
    P.C.signal*P.C.growth^j ≤ ((S.row j).cert.output hd).toReal :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.C.growth_gt_one.le (S.depth_ge j))
    P.C.signal_pos.le).trans ((S.row j).growth hd)

end RitzPk.AffineInterior
