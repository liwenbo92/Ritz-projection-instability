import RitzPk.PlaceV5Limit
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

theorem eval_bound {ι : Type} [Fintype ι] (v : ι → V)
    (h : affineSpan ℝ (Set.range v) = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : V →ᵃ[ℝ] ℝ,
      ‖p.linear.toContinuousLinearMap‖ ≤ C * ‖fun i => p (v i)‖ := by
  let L : ((V →L[ℝ] ℝ) × ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun q i => q.1 (v i) + q.2
      map_add' := by intro x y; ext; simp; ring
      map_smul' := by intro c x; ext; simp; ring }
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨l,c⟩ he
    let p := l.toLinearMap.toAffineMap + AffineMap.const ℝ V c
    have hp : p = 0 := by
      apply AffineMap.ext_on h
      rintro _ ⟨i,rfl⟩
      exact congrFun he i
    have heq (x : V) : l x + c = 0 := DFunLike.congr_fun hp x
    have hc : c = 0 := by simpa using heq 0
    exact Prod.ext (ContinuousLinearMap.ext fun x => by simpa [hc] using heq x) hc
  obtain ⟨C,hC,ha⟩ := L.exists_antilipschitzWith hL
  refine ⟨C,by exact_mod_cast hC,fun p => ?_⟩
  let q := (p.linear.toContinuousLinearMap,p 0)
  have hq : L q = fun i => p (v i) := by
    funext i
    exact (congrFun p.decomp _).symm
  have hb := ha.le_mul_dist q 0
  rw [dist_zero_right,map_zero,dist_zero_right,hq] at hb
  exact (le_max_left _ _).trans hb

theorem uniform_cell (s : Finset (Nodes m)) (hc : s.card = m+2+1)
    (ha : AffineIndependent ℝ (fun i : s => loc 0 (i.val : Nodes m))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ p : V →ᵃ[ℝ] ℝ,
      (∀ i ∈ s, ‖p (loc t i)‖ ≤ 3) → ‖p.linear.toContinuousLinearMap‖ ≤ C := by
  have hn : Nonempty ↥s := Finset.Nonempty.to_subtype
    (Finset.card_pos.mp (by omega))
  obtain ⟨C,hC,hp⟩ := eval_bound (fun i : s => loc 0 i.val)
    (ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hc]))
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Nodes m, ‖loc 0 i - loc t i‖ < 1/(2*C) := by
    refine eventually_all.mpr fun i => ?_
    have h : Continuous (fun t => ‖loc 0 i - loc t i‖) :=
      (continuous_const.sub (loc_cont i)).norm
    exact h.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [ht] with t h
  intro p hv
  let l := p.linear.toContinuousLinearMap
  have hb : ‖fun i : s => p (loc 0 i.val)‖ ≤ 3 + ‖l‖ * (1/(2*C)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he : p (loc 0 i.val) = p (loc t i.val) + l (loc 0 i.val - loc t i.val) := by
      rw [map_sub]
      change _ = _ + (p.linear _ - p.linear _)
      rw [congrFun p.decomp (loc 0 i.val),congrFun p.decomp (loc t i.val)]
      simp
      ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hv _ i.property)
      ((l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h _).le (norm_nonneg _))))
  have hh : ‖l‖ ≤ C * (3 + ‖l‖ * (1/(2*C))) :=
    (hp p).trans (mul_le_mul_of_nonneg_left hb hC.le)
  rw [show C * (3 + ‖l‖ * (1/(2*C))) = 3*C + ‖l‖/2 by field_simp] at hh
  change ‖l‖ ≤ _
  linarith

end RitzPk.CornerV5.Placing
