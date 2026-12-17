import RitzPk.LoadV5Pair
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
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open scoped Distributions ContDiff RealInnerProductSpace

theorem positive (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    {k j l : D} (hk : Last k) (hj : j ≠ k) (hl : l ≠ k) (hjl : j ≠ l)
    (hr : 0 < r) (hc : Metric.closedBall (ridge k) r ⊆ room k j) :
    let f := bumpTest (ridge k) hr (hc.trans (room_box _ _))
    0 < ∫ x in zone m, ⟪gradient f x,gradient (hat m ε) x⟫ := by
  intro f
  let z := ridge k
  have hs : tsupport f ⊆ room k j := (bump_support _ hr).trans hc
  let F := fun x => ⟪gradient f x,gradient (hat m ε) x⟫
  let G := fun x => ⟪gradient f x,slope j⟫
  let U : Set V := zone m
  have hF : IntegrableOn F U := pair_finite (mesh m he hu) f (datum 1 0)
  have hG : IntegrableOn G U := (pair_const f (slope j)).integrableOn
  have h0 : (∫ x in U, G x) = 0 :=
    (pair_restrict f (fun _ => slope j) (hs.trans (room_zone _ _))).trans (pair_zero _ _)
  have hp (x : V) (hd : DifferentiableAt ℝ (hat m ε) x) (hx : x ∈ room k j) :
      0 ≤ F x - G x ∧ (x ∈ Metric.ball z r → level l x < level j x → 0 < F x - G x) := by
    obtain ⟨a,ha,hpos,hg⟩ := bump_grad z x hr
    change gradient f x = _ at hg
    unfold F G
    rw [← inner_sub_right,hg,real_inner_smul_left,gap hm he hu hk hj hx hd]
    have h := (contact hm he hu hk hx).2.1
    exact ⟨mul_nonneg ha (sub_nonneg.mpr (h _)),fun hb hlt =>
      mul_pos (hpos hb) (sub_pos.mpr (lt_of_le_of_lt (h _) hlt))⟩
  have hn : 0 ≤ᵐ[volume.restrict U] (F-G) := by
    filter_upwards [hat_diff m he hu] with x hd
    by_cases hx : x ∈ tsupport f
    · exact (hp x hd (hs hx)).1
    simp only [Pi.zero_apply,Pi.sub_apply,F,G,grad_off hx,inner_zero_left,sub_zero,le_refl]
  have hne : ¬ (F-G) =ᵐ[volume.restrict U] 0 := by
    intro h
    apply (strict_gap hj hl hjl hr).ne'
    suffices h : ∀ᵐ x ∂volume, x ∉ Metric.ball (ridge k) r ∩ {x | level l x < level j x} by
      simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp h
    have hd := (ae_restrict_iff' (zone m).isOpen.measurableSet).mp
      ((hat_diff m he hu).and h)
    filter_upwards [hd] with x hx hin
    have hy := hc (Metric.ball_subset_closedBall hin.1)
    obtain ⟨hd',heq⟩ := hx (room_zone _ _ hy)
    exact ((hp x hd' hy).2 hin.1 hin.2).ne' heq
  have hpos := lt_of_le_of_ne (integral_nonneg_of_ae hn)
    (Ne.symm (mt (integral_eq_zero_iff_of_nonneg_ae hn (hF.sub hG)).mp hne))
  rw [integral_sub' hF hG,h0,sub_zero] at hpos
  exact hpos

end RitzPk.CornerV5.Placing
