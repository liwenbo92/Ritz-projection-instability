import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import RitzPk.CornerV5Chart
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

open Weights

local notation "J" => Option (Option I)

def vertex (ε : ℝ) : J → V
  | none => top m
  | some none => bot m
  | some (some i) => mid ε i

def pack (w : J → ℝ) : Weights m :=
  ⟨w none, w (some none),fun i => w (some (some i))⟩

def unpack (w : Weights m) : J → ℝ
  | none => w.a
  | some none => w.b
  | some (some i) => w.w i

theorem pack_total (w : J → ℝ) : (pack w).total = ∑ i, w i := by
  simp [pack,total,Fintype.sum_option,add_assoc]

theorem pack_point (ε : ℝ) (w : J → ℝ) :
    point ε (pack w) = ∑ i, w i • vertex ε i := by
  simp [point_eq,pack,Fintype.sum_option,vertex,add_assoc]

theorem independent {ε : ℝ} (hε : 0 < ε) :
    AffineIndependent ℝ (vertex (m:=m) ε) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro u v hu hv he
  rw [affineCombination_eq_linear_combination _ _ _ hu,
    affineCombination_eq_linear_combination _ _ _ hv,← pack_point,← pack_point] at he
  obtain ⟨hp,hw⟩ := Prod.mk.inj (chart_inj _ he)
  have h := mul_left_cancel₀ hε.ne' hw
  obtain ⟨s,hs,_⟩ := unique_relation
    (((pack_total u).trans hu).trans ((pack_total v).trans hv).symm) hp
  rw [hs] at h
  simp only [slide] at h
  rw [show s = 0 by linarith] at hs
  simp only [slide,mul_zero,sub_zero,add_zero] at hs
  have ht : pack v = pack u := hs
  funext i
  rcases i with _|(_|i)
  · exact congrArg Weights.a ht.symm
  · exact congrArg Weights.b ht.symm
  exact congrArg (fun x => x.w i) ht.symm

def thin (m : ℕ) (ε : ℝ) := convexHull ℝ (Set.range (vertex (m:=m) ε))

theorem thin_iff (ε : ℝ) (x : V) :
    x ∈ thin m ε ↔ ∃ u : Weights m, u.valid ∧ point ε u = x := by
  rw [thin,convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,hw,ht,he⟩
    let v := fun i => if i ∈ s then w i else 0
    have hv (i) : 0 ≤ v i := by unfold v;split <;> simp_all
    refine ⟨pack v,⟨?_,hv none,hv (some none),fun i => hv (some (some i))⟩,?_⟩
    · rw [pack_total]
      simpa [v,← sum_filter] using ht
    rw [affineCombination_eq_linear_combination _ _ _ ht] at he
    rw [pack_point]
    simpa [v,ite_smul,← sum_filter] using he
  rintro ⟨u,hu,rfl⟩
  have ht : ∑ i, unpack u i = 1 := (pack_total _).symm.trans hu.1
  refine ⟨univ,unpack u,?_,ht,?_⟩
  · rintro (_|(_|i)) _
    · exact hu.2.1
    · exact hu.2.2.1
    exact hu.2.2.2 i
  rw [affineCombination_eq_linear_combination _ _ _ ht,← pack_point]
  rfl

end RitzPk.CornerV5
