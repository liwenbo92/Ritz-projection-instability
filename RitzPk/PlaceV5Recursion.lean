import RitzPk.PlaceV5Split
import Mathlib.Tactic
import RitzPk.PlaceV5Nodes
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

open scoped Pointwise
def wallZero (w : V → ℝ) : Prop := ∀ z, ¬(∀ j, 0 < z j) → w z = 0

theorem common_values (hm : 0 < m) (w : V → ℝ) (hw : wallZero w)
    (x : V) (hx : x ∈ (layer m ε).vertices) :
    w x = datum (w (top m)) (w (bot m)) x := by
  obtain ⟨i,rfl⟩ := net_nodes _ _ hx
  by_cases h : ∀ j, 0 < loc ε i j
  · obtain ⟨ha,hb,_⟩ := values m (w (top m)) (w (bot m)) ε
    rcases (walls hm ε i).mp h with rfl|rfl
    · exact ha.symm
    exact hb.symm
  have ha : loc ε i ≠ top m := fun e => h (e.symm ▸ top_positive m)
  have hb : loc ε i ≠ bot m := fun e => h (by
    rw [e]; exact fun j => mul_pos (by norm_num : (0:ℝ)<1/16) (top_positive m j))
  simp [hw _ h,datum,up,down,ha,hb]

theorem inner_in (B : Block m) (he : 0 < ε) (hu : ε ≤ 11/32) :
    included (fitted B) (fitted (append B he hu)) (1/16) := by
  intro s
  apply Or.inl
  rw [innerBlock,simplicialComplexAffineImage_mem_faces]
  exact ⟨s.val,s.property.1,by ext; simp [mem_image,shrink]⟩

theorem outer_in (B : Block m) (he : 0 < ε) (hu : ε ≤ 11/32) :
    included (mesh m he hu) (fitted (append B he hu)) 1 := by
  intro s
  apply Or.inr
  simp only [one_smul,image_id']
  exact s.property.1

theorem append_energy (hm : 0 < m) (B : Block m) (he : 0 < ε) (hu : ε ≤ 11/32)
    (w : V → ℝ) (hw : wallZero w) :
    energy (fitted (append B he hu)) w =
      (shellForm m he hu).Q (w (top m)) (w (bot m)) +
        (1/16:ℝ)^m * energy (fitted B) (w ∘ shrink m) := by
  have hi := scaled_energy _ _ (by norm_num : (0:ℝ)<1/16) (inner_in B he hu)
    (w ∘ shrink m) w (fun _ _ => rfl) (by omega)
  have ho := scaled_energy _ _ zero_lt_one (outer_in B he hu)
    (datum (w (top m)) (w (bot m))) w
    (fun z hz => by rw [one_smul]; exact common_values hm w hw z hz) (by omega)
  rw [one_smul,one_pow,one_mul,← shell_energy] at ho
  rw [Nat.add_sub_cancel] at hi
  exact (split_integral _ (integrable_sq (fitted (append B he hu)) w)).trans (congrArg₂ (·+·) ho hi)

theorem plug_energy (w : V → ℝ) (hw : wallZero w) :
    energy (fitted (plug m)) w = capEnergy m * w (top m)^2 := by
  have hv (z : V) (hz : z ∈ (plug m).complex.vertices) :
      w ((1:ℝ) • z) = (w (top m) • up) z := by
    rw [one_smul]
    obtain ⟨i,rfl⟩ := net_nodes (ap (m:=m) 1) capPri hz
    rcases i with _|(_|j)
    · have ht : (0:V) ≠ top m := fun h => by
        have hh := top_positive m 0; rw [← h] at hh; simp at hh
      simp [ap,up,ht,hw 0 (by intro h; simpa using h 0)]
    · simp [ap,up]
    obtain ⟨k,hk⟩ := exists_ne j
    have hn : ¬∀ i, 0 < axis 1 j i := fun h => by simpa [axis,hk] using h k
    have ht : axis 1 j ≠ top m := by simpa using axis_ne zero_lt_one j
    simp [ap,up,ht,hw _ hn]
  have hh : included (fitted (plug m)) (fitted (plug m)) 1 := by
    intro s
    simpa using s.property.1
  have h := scaled_energy _ _ zero_lt_one hh _ _ hv (by omega)
  rwa [one_smul,one_pow,one_mul,cap_quadratic] at h

theorem stack_energy (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    (n : ℕ) (w : V → ℝ) (hw : wallZero w) :
    energy (fitted (stack m he hu n)) w =
      (shellForm m he hu).chain ((1/16:ℝ)^m) (capEnergy m) n (fun i => w (mark m i)) := by
  induction n generalizing w with
  | zero => simpa [stack,Form.chain,mark] using plug_energy w hw
  | succ n ih =>
    have hz : wallZero (w ∘ shrink m) := by
      intro z h
      apply hw
      intro hp
      exact h fun j => by
        have hj : 0 < (1/16:ℝ)*z j := hp j
        linarith
    rw [stack,append_energy hm _ he hu w hw,ih _ hz,Form.chain]
    simp only [Function.comp_apply,← mark_step]
    simp [mark,bot]

end RitzPk.CornerV5.Placing
