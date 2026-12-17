import RitzPk.CornerV5Volume
import RitzMain.Geometry.SimplicialComplexFromCells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.CornerV5
open Finset RitzMain.Geometry.Collar
open scoped Classical
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))
local notation "J" => Option (Option I)
open Weights

section
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℝ W]

def pad (s : Finset ι) (w : s → ℝ) (j : ι) := if h : j ∈ s then w ⟨j,h⟩ else 0

theorem pad_sum (s : Finset ι) (w : s → ℝ) :
    ∑ j, pad s w j = ∑ j, w j := by
  rw [← sum_subset (subset_univ s) (f:=pad s w) (fun i _ hi => by simp [pad,hi]),
    sum_subtype s (F:=inferInstanceAs (Fintype ↥s)) (p:=fun i => i ∈ s) (fun i => Iff.rfl)]
  simp [pad]

theorem pad_smul (s : Finset ι) (w : s → ℝ) (v : ι → W) :
    ∑ j, pad s w j • v j = ∑ j : s, w j • v j := by
  rw [← sum_subset (subset_univ s) (f:=fun j => pad s w j • v j)
    (fun i _ hi => by simp [pad,hi]),
    sum_subtype s (F:=inferInstanceAs (Fintype ↥s)) (p:=fun i => i ∈ s) (fun i => Iff.rfl)]
  simp [pad]

theorem hull_image (s : Finset ι) (v : ι → W) (x : W) :
    x ∈ convexHull ℝ (v '' (s : Set ι)) ↔
      ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        (∀ j, j ∉ s → w j = 0) ∧ (∑ j, w j • v j) = x := by
  constructor
  · rw [Set.image_eq_range,convexHull_range_eq_exists_affineCombination]
    rintro ⟨t,u,hu,ht,he⟩
    let w : s → ℝ := fun i => if i ∈ t then u i else 0
    refine ⟨pad s w,fun i => ?_,?_,fun i hi => by simp [pad,hi],?_⟩
    · unfold pad w
      split_ifs with h k
      · exact hu _ k
      all_goals exact le_rfl
    · rw [pad_sum]
      simpa [show s.attach ∩ t = t by ext; simp,w,← sum_filter] using ht
    rw [pad_smul]
    rw [affineCombination_eq_linear_combination _ _ _ ht] at he
    simpa [show s.attach ∩ t = t by ext; simp,w,ite_smul,← sum_filter] using he
  rintro ⟨w,hp,hs,hz,rfl⟩
  rw [← sum_subset (subset_univ s) (f:=fun j => w j • v j)
    (fun i _ hi => by rw [hz _ hi,zero_smul])]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hp i)
  · exact (sum_subset (subset_univ s) (fun i _ hi => hz i hi)).trans hs
  exact fun i hi => subset_convexHull ℝ (v '' (s : Set ι)) ⟨i,hi,rfl⟩

end

def dropOne (j : J) := (Finset.univ : Finset J).erase j
def face (ε : ℝ) (j : J) := (dropOne j).image (vertex ε)

theorem face_iff (ε : ℝ) (j : J) (x : V) :
    x ∈ convexHull ℝ (face ε j : Set V) ↔
      ∃ u : Weights m, u.valid ∧ unpack u j = 0 ∧ point ε u = x := by
  rw [face,coe_image,hull_image]
  constructor
  · rintro ⟨w,hw,ht,hz,he⟩
    refine ⟨pack w,⟨(pack_total w).trans ht,hw none,hw (some none),fun i => hw _⟩,?_,
      (pack_point ε w).trans he⟩
    have h := hz j (by simp [dropOne])
    rcases j with _|(_|i) <;> exact h
  rintro ⟨u,hu,hz,rfl⟩
  refine ⟨unpack u,?_,(pack_total _).symm.trans hu.1,?_,(pack_point ε _).symm⟩
  · rintro (_|(_|i))
    · exact hu.2.1
    · exact hu.2.2.1
    exact hu.2.2.2 i
  · intro k hk
    simp [dropOne] at hk
    exact hk.symm ▸ hz

end RitzPk.CornerV5
