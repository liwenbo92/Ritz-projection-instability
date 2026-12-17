import RitzPk.LoadV5Peak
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

theorem delta_value (hm : 0 < m) (a b ε : ℝ) (i : Nodes m) :
    datum a b (loc ε i) = spike (core none) a i + spike (core (some none)) b i := by
  by_cases h : ∀ j, 0 < loc ε i j
  · rcases (walls hm ε i).mp h with rfl|rfl
    · simp [spike,core,loc,vertex,(values m a b ε).1]
    simp [spike,core,loc,vertex,(values m a b ε).2.1]
  have hn := mt (walls hm ε i).mpr h
  push Not at hn
  have ha : loc ε i ≠ top m := fun e => h (e.symm ▸ top_positive m)
  have hb : loc ε i ≠ bot m := fun e => h (by
    rw [e]; exact fun j => mul_pos (by norm_num : (0:ℝ)<1/16) (top_positive m j))
  simp [datum,up,down,spike,ha,hb,Ne.symm hn.1,Ne.symm hn.2]

theorem formula (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    {k : D} (hl : Last k) {x : V} (hx : x ∈ zone m) {a : ℝ} (ha : 0 ≤ a)
    (ht : a ≤ amount x) (hk : amount x ≤ x k)
    (hb : ∀ j, a * top m j ≤ x j) (hi : ∃ j, a * top m j = x j)
    (u v : ℝ) :
    physicalNodalInterpolant (layer m ε) (datum u v) x = a * u := by
  obtain ⟨t,hxt⟩ := Set.mem_iUnion.mp (simplicialTopCellHull_cover _
    _ (mesh m he hu).finite_faces (mesh m he hu).carrier_eq hx)
  rw [physicalNodalInterpolant_on_cell (layer m ε) _ t hxt]
  let p := physicalCellNodalAffine (layer m ε) (datum u v) t
  obtain ⟨s,hs,heq⟩ := extract (v:=loc (m:=m) ε) (p:=priority) t.property.1
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  change x ∈ convexHull ℝ (t.val : Set V) at hxt
  rw [← heq,coe_image,hull_image] at hxt
  obtain ⟨w,hw,hw1,hz,hv⟩ := hxt
  obtain ⟨h1,h2⟩ := peak he hu hl hs hw hw1 hz hv (mix_nonneg hk ha ht hb) hi
  have h : p x = ∑ i, w i * p (loc ε i) := by
    have hp (z : V) : p z = p.linear z + p 0 := congrFun p.decomp _
    rw [hp x]
    simp only [fun i => hp (loc ε i),mul_add,sum_add_distrib,← sum_mul,hw1,one_mul]
    rw [← hv,map_sum]
    simp [map_smul]
  rw [h]
  have h3 : ∑ i, w i * p (loc ε i) = ∑ i, w i * datum u v (loc ε i) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · exact congrArg (w i * ·) (physicalCellNodalAffine_at_vertex (layer m ε) (datum u v) t
        (heq ▸ mem_image_of_mem _ hi))
    simp [hz i hi]
  rw [h3]
  simp only [delta_value hm u v ε,spike,mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,if_true,h1,h2,zero_mul,add_zero]

end RitzPk.CornerV5.Placing
