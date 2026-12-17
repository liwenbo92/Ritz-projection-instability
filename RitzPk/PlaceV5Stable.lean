import RitzPk.PlaceV5Shift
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

variable {s : Finset (Nodes m)} {w : Nodes m → ℝ}

theorem outer_zero (he : 0 < ε) (hu : ε < 11/32) (hs : Legal (loc ε) priority s)
    (hw : circuit (loc 0) w) (hz : ∀ i, i ∉ s → w i = 0) :
    ∀ i : Bool × D, w (.inl i) = 0 := by
  have hn : circuit (loc 0) (-w) := by
    simp [circuit,neg_smul,sum_neg_distrib,hw.1,hw.2]
  obtain ⟨u,hu',hpu,heu⟩ := recover he hu hw hz
  obtain ⟨v,hv,hpv,hev⟩ := recover he hu hn (s:=s) (fun i hi => by simp [hz i hi])
  intro i
  induction i using WellFounded.induction (measure (ord (α:=Bool × D))).wf with
  | h i ih =>
    have ha {a : Nodes m → ℝ} (hc : circuit (loc ε) a)
        (hp : ∀ j, j ∉ s → 0 ≤ a j) (ha : ∀ j : Bool × D, w (.inl j) = 0 → a (.inl j) = 0) :
        0 ≤ a (.inl i) := by
      apply hs a hc hp
      rintro (j|b|k) hj
      · exact ha j (ih j hj)
      all_goals simp only [priority] at hj; have := ord_lt i; omega
    have h1 := ha hu' hpu (fun j hj => (heu j).trans hj)
    have h2 := ha hv hpv (fun j hj => by simp [hev,hj])
    rw [heu] at h1
    rw [hev,Pi.neg_apply] at h2
    exact le_antisymm (neg_nonneg.mp h2) h1

theorem no_poles (he : 0 < ε) (hu : ε < 11/32) (hs : Legal (loc ε) priority s) :
    ¬ (pole true ∈ s ∧ pole false ∈ s) := by
  rintro ⟨h1,h2⟩
  let a := (11/32+ε)/(11/16)
  let b := (11/32-ε)/(11/16)
  let u : Nodes m → ℝ := spike mover 1 - spike (pole true) a - spike (pole false) b
  have hc : circuit (loc ε) u := by
    constructor
    · simp only [u,Pi.sub_apply,sum_sub_distrib,spike_sum]
      unfold a b
      ring
    simp only [u,Pi.sub_apply,sub_smul,sum_sub_distrib,spike_loc,pole_eq,
      show loc (m:=m) ε mover = mid ε 0 from rfl]
    rw [mid_shift m ε,mid_shift m (tip true),mid_shift m (tip false)]
    norm_num [a,b,tip]
    module
  have h := hs.unique (seed_legal he) hc
    (fun i hi => by
      have ht : pole true ≠ i := fun h => hi (h ▸ h1)
      have hf : pole false ≠ i := fun h => hi (h ▸ h2)
      simp [u,spike,ht,hf]; split <;> norm_num)
    (fun i hi => by
      have ht : mover ≠ i := by rintro rfl; exact hi (mem_image_of_mem core (mem_univ _))
      have hb : 0 < b := div_pos (sub_pos.mpr hu) (by norm_num)
      have ha : 0 < a := by unfold a; positivity
      simp only [u,spike,Pi.sub_apply,if_neg ht]
      split_ifs <;> linarith)
    mover
  simp [u,spike,mover,pole,core] at h

theorem pole_zero (he : 0 < ε) (hu : ε < 11/32) (hs : Legal (loc ε) priority s)
    (hw : circuit (loc 0) w) (hz : ∀ i, i ∉ s → w i = 0) :
    ∀ b, w (pole b) = 0 := by
  have ho := outer_zero he hu hs hw hz
  have hh := hw.2
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool] at hh
  simp only [ho,zero_smul,sum_const_zero,zero_add] at hh
  change w (pole true) • loc 0 (pole true) + w (pole false) • loc 0 (pole false) +
    (∑ i : J, w (core i) • vertex 0 i) = 0 at hh
  rw [← pack_point,pole_eq,pole_eq] at hh
  unfold mid point at hh
  rw [← map_smul,← map_smul,← map_add,← map_add] at hh
  have h := congrArg Prod.snd (chart_inj _ (hh.trans (map_zero _).symm))
  norm_num [tip] at h
  have heq : w (pole true) = w (pole false) := by linarith
  by_cases h₁ : pole true ∈ s
  · have h₂ := hz (pole false) (fun h => no_poles he hu hs ⟨h₁,h⟩)
    intro b
    cases b <;> simp [heq,h₂]
  intro b
  cases b <;> simp [← heq,hz _ h₁]

end RitzPk.CornerV5.Placing
