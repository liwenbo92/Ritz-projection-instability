import RitzPk.PlaceV5Uniform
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

theorem band_compact (m : ℕ) : IsCompact (band m) := by
  rw [← layer_space m (le_refl (0:ℝ)) (by norm_num),layer,space _ pri_inj]
  exact (Set.finite_range _).isCompact_convexHull ℝ

theorem shell_trial (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t, ∀ hu : t ≤ 11/32,
      (shellForm m ht hu).Q 1 (-2) ≤ C := by
  obtain ⟨L,hL,h⟩ := trial_grad m
  let U : Set (E (m+2)) := zone m
  have hb : volume U ≠ ⊤ :=
    ((measure_mono (show U ⊆ band m from interior_subset)).trans_lt
      (band_compact m).measure_lt_top).ne
  refine ⟨volume.real U * L^2 + 1,by positivity,?_⟩
  filter_upwards [h] with t ht
  intro he hu
  rw [shell_energy]
  have heq : (∫ _x in U, L^2) = volume.real U * L^2 := by
    rw [setIntegral_const,smul_eq_mul]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [← heq]
  apply integral_mono_ae (integrable_sq _ _) (integrableOn_const hb)
  apply on_cells (mesh m he hu)
  intro s
  filter_upwards [grad_on (mesh m he hu) (datum 1 (-2)) s] with x hx
  simp only [hx,affineRieszGradient,LinearIsometryEquiv.norm_map]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht he hu s) 2

theorem select_layer (m : ℕ) (B : ℝ) :
    ∃ ε : ℝ, ∃ he : 0 < ε, ∃ hu : ε ≤ 11/32, ∃ C : ℝ, 0 < C ∧
      (∀ a b, penaltyConstant m / ε * (2*a+b)^2 ≤ (shellForm m he hu).Q a b) ∧
      (shellForm m he hu).Q 1 (-2) ≤ C ∧
      4*max B (C/(1-4*(1/16:ℝ)^m)) ≤ penaltyConstant m / ε := by
  obtain ⟨C,hC,h⟩ := shell_trial m
  let L := 4*max B (C/(1-4*(1/16:ℝ)^m))
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, L*t < penaltyConstant m := by
    have hc : Continuous (fun t : ℝ => L*t) := by fun_prop
    exact hc.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using penalty_pos m : L*0 < penaltyConstant m))
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 11/32 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 11/32)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hl,hp⟩ := (h.and (hb.and (ha.and self_mem_nhdsWithin))).exists
  exact ⟨t,hp,hu.le,C,hC,shell_lower m hp hu.le,ht hp hu.le,
    (le_div_iff₀ hp).mpr hl.le⟩

end RitzPk.CornerV5.Placing
