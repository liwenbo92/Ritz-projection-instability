import RitzPk.ObstacleCommon

/-! The actual boundary and volume moduli have common good windows,
even after fixed dilations and multiplication by fixed constants. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Filter Metric RitzMain.Analysis.Sobolev RitzMain.Geometry RitzPk.Completion
open RitzPk.Completion.Geometry P18
open scoped NNReal

theorem rho_upper {ω : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (m : ℕ) (t : ℝ), ω t ≤ C * rho m |t|) : UpperOne ω := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ)<2)
  apply upper_of_good
  intro ε _
  refine ⟨N,?_⟩
  intro m hm r h1 h2
  have hr : (N:ℝ) ≤ R m := by exact_mod_cast hm.trans (le_R m)
  let e := -((1-ε)*(r:ℝ))
  have h3 : (2:ℝ)^(R m-(r:ℝ)) ≤ (2:ℝ)^(e-N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold e;linarith)
  have h4 : a (m+1) ≤ (2:ℝ)^(e-N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold e;linarith)
  apply (h m _).trans
  rw [abs_of_pos (by positivity),rho,lam,←Real.rpow_add (by norm_num),←sub_eq_add_neg]
  apply (mul_le_mul_of_nonneg_left (add_le_add h3 h4) hc).trans
  have hv : (2:ℝ)^(e-N)*2^N = (2:ℝ)^e := by
    rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num),sub_add_cancel]
  change _ ≤ (2:ℝ)^e
  linarith [mul_le_mul_of_nonneg_left hN.le
    (show 0 ≤ (2:ℝ)^(e-N) by positivity)]

theorem scaled_upper {ω : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (m : ℕ) (t : ℝ), ω t ≤ C * rho m |t|) (B D : ℝ) (hb : 0 ≤ B) :
    UpperOne (fun t => B*(ω (D*t)+|t|)) := by
  apply rho_upper (C:=B*(C*(|D|+1)+1)) (by positivity)
  intro m t
  rw [mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ hb
  apply add_le_add _ (sample.rho_dom _ (abs_nonneg _))
  apply (h m _).trans
  rw [abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold rho
  linarith [mul_nonneg (abs_nonneg D) (a_pos (m+1)).le,
    mul_nonneg (lam_pos m).le (abs_nonneg t)]

theorem upper_atlas :
    ∃ P : BoundaryPresentation oscDomain 1,
      (∃ J : P.MixedJoins 1, J.selected = ∅) ∧
      UpperOne (commonBoundaryModulus P) ∧
      UpperOne (fullVolumeModulus (volumeModel P) 1) ∧
      ∀ B D : ℝ, 0 ≤ B →
        UpperOne (fun t => B*(max (commonBoundaryModulus P (D*t))
          (fullVolumeModulus (volumeModel P) 1 (D*t)) + |t|)) := by
  obtain ⟨P,hJ,C,hC,h⟩ := common
  refine ⟨P,hJ,rho_upper hC.le (fun m t => (h m t).1),
    rho_upper hC.le (fun m t => (h m t).2),?_⟩
  exact scaled_upper (ω:=fun t => max (commonBoundaryModulus P t)
    (fullVolumeModulus (volumeModel P) 1 t)) hC.le
    (fun m t => max_le (h m t).1 (h m t).2)

end RitzPk.Obstacle.Sparse
