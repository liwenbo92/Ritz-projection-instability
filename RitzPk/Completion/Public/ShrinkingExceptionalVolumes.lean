import RitzPk.Completion.Public.ExceptionalHosts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory Filter
open scoped Classical ENNReal BigOperators Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem euclidean_coordinate_abs_le_norm (x : E d) (a : Fin d) : |x a| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (EuclideanSpace.basisFun (Fin d) ℝ a)
  simpa only [(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one a,mul_one,
    EuclideanSpace.inner_basisFun_real] using h

/-- The box is measured in the canonical product coordinates and then
transported by the existing volume-preserving Euclidean equivalence. -/
theorem volume_closedBall_le_box (c : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall c r) ≤ (ENNReal.ofReal (2*r))^d := by
  let lower : Fin d → ℝ := fun a => c a-r
  let upper : Fin d → ℝ := fun a => c a+r
  let box : Set (E d) := WithLp.ofLp ⁻¹' Icc lower upper
  have hsub : closedBall c r ⊆ box := by
    intro x hx
    have hxnorm : ‖x-c‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hx
    have hcoord (a : Fin d) : |x a-c a| ≤ r :=
      (euclidean_coordinate_abs_le_norm (x-c) a).trans hxnorm
    constructor
    · intro a
      have h := (abs_le.mp (hcoord a)).1
      dsimp only [lower]
      linarith
    · intro a
      have h := (abs_le.mp (hcoord a)).2
      dsimp only [upper]
      linarith
  have hbox : volume box = (ENNReal.ofReal (2*r))^d := by
    rw [show box=WithLp.ofLp ⁻¹' Icc lower upper from rfl,
      (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    have he (a : Fin d) : upper a-lower a=2*r := by dsimp only [upper,lower]; ring
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (measure_mono hsub).trans_eq hbox

theorem vanishingBadVolume_of_shrinkingBalls (hd : 0 < d)
    (B : MappedCatalogue Ω) (balls : ShrinkingExceptionalBalls B) :
    VanishingBadVolume B := by
  intro K hK hKΩ
  obtain ⟨N,radius,hpositive,hradius,hcover⟩ := balls K hK hKΩ
  have hbound : ∀ᶠ j in atTop,
      volume (K ∩ exceptionalRegion (B.realization j).mesh) ≤
        (N : ℝ≥0∞)*(ENNReal.ofReal (2*radius j))^d := by
    filter_upwards [hcover] with j hj
    obtain ⟨center,hcenter⟩ := hj
    have hsub : K ∩ exceptionalRegion (B.realization j).mesh ⊆
        ⋃ a : Fin N, closedBall (center a) (radius j) := by
      rintro x ⟨hxK,hx⟩
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      have hmeet : (((B.realization j).mesh.T i).cell ∩ K).Nonempty := ⟨x,hxi,hxK⟩
      obtain ⟨a,ha⟩ := hcenter i hi hmeet
      exact mem_iUnion.mpr ⟨a,ha hxi⟩
    calc
      _ ≤ volume (⋃ a : Fin N, closedBall (center a) (radius j)) := measure_mono hsub
      _ ≤ ∑ a : Fin N, volume (closedBall (center a) (radius j)) := by
        simpa only [tsum_fintype] using measure_iUnion_le (fun a : Fin N => closedBall (center a) (radius j))
      _ ≤ ∑ _a : Fin N, (ENNReal.ofReal (2*radius j))^d :=
        Finset.sum_le_sum (fun a _ => volume_closedBall_le_box (center a) (hpositive j).le)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hsmall : Tendsto (fun j => (N : ℝ≥0∞)*(ENNReal.ofReal (2*radius j))^d)
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j => ENNReal.ofReal (2*radius j)) atTop (𝓝 0) := by
      simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hradius.const_mul 2)
    have h₂ := ENNReal.Tendsto.pow (n := d) h₁
    have h₃ := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞)) h₂ (Or.inr (by simp))
    simpa only [zero_pow (Nat.ne_of_gt hd),mul_zero] using h₃
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall (fun _ => bot_le)) hbound

theorem eventualAffineHosts_of_shrinkingBalls (hd : 0 < d)
    (B : MappedCatalogue Ω) (hne : (Ω : Set (E d)).Nonempty)
    (fine : CatalogueFine B) (balls : ShrinkingExceptionalBalls B) :
    Nonempty (EventualAffineHosts B) :=
  eventualAffineHosts_of_badVolume B hne fine (vanishingBadVolume_of_shrinkingBalls hd B balls)

end RitzPk.Completion.Public
