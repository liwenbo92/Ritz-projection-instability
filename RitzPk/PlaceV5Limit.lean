import RitzPk.PlaceV5Stable
import Mathlib.Tactic
import RitzPk.V05Bipyramid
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

variable {s : Finset (Nodes m)}
theorem limit_zero (he : 0 < ε) (hu : ε < 11/32) (hs : Legal (loc ε) priority s)
    (ht : ¬seed m ⊆ s) {w : Nodes m → ℝ} (hw : circuit (loc 0) w)
    (hz : ∀ i, i ∉ s → w i = 0) : ∀ i, w i = 0 := by
  have ho := outer_zero he hu hs hw hz
  have hp := pole_zero he hu hs hw hz
  obtain ⟨j,hj,hjs⟩ := not_subset.mp ht
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  let u : J → ℝ := fun i => w (core i)
  have h1 : (pack u).total = (pack (0 : J → ℝ)).total := by
    rw [pack_total,pack_total]
    unfold pole at hp
    simpa [Fintype.sum_sum_type,ho,hp,u,core] using hw.1
  have h2 : point 0 (pack u) = point 0 (pack (0 : J → ℝ)) := by
    rw [pack_point,pack_point]
    unfold pole at hp
    simpa [Fintype.sum_sum_type,ho,hp,u,core,loc] using hw.2
  have hk (a : J → ℝ) (j : J) : unpack (pack a) j = a j := by
    rcases j with _|(_|i) <;> rfl
  have h := projected_unique k h1 (Prod.mk.inj (chart_inj _ h2)).1
    ((hk u k).trans (hz _ hjs)) (hk _ k)
  rintro (i|b|j)
  · exact ho _
  · exact hp _
  change u j = 0
  rw [← hk u,h,hk]
  rfl

theorem thick_independent (he : 0 < ε) (hu : ε < 11/32)
    (hs : Legal (loc ε) priority s) (ht : ¬seed m ⊆ s) :
    AffineIndependent ℝ (fun i : s => loc 0 (i.val : Nodes m)) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro u w hu' hw h
  rw [affineCombination_eq_linear_combination _ _ _ hu',
    affineCombination_eq_linear_combination _ _ _ hw,← pad_smul,← pad_smul] at h
  have hc : circuit (loc 0) (pad s u - pad s w) := by
    simp only [circuit,Pi.sub_apply,sub_smul,sum_sub_distrib,pad_sum,h,hu',hw,sub_self,and_self]
  have hz := limit_zero he hu hs ht hc (fun i hi => by simp [pad,hi])
  funext i
  simpa [pad,i.property] using sub_eq_zero.mp (hz i)

theorem loc_cont (i : Nodes m) : Continuous (fun t : ℝ => loc t i) := by
  rcases i with ⟨b,i⟩|b|_|(_|i) <;> try exact continuous_const
  by_cases h : i = 0
  · subst i
    change Continuous (fun t : ℝ => mid (m:=m) t 0)
    rw [show (fun t : ℝ => mid (m:=m) t 0) = (fun t => mid 0 0 + t • normal m) from funext (mid_shift m)]
    exact (continuous_const.add (continuous_id.smul continuous_const))
  simp [loc,vertex,mid,h]
  exact continuous_const

end RitzPk.CornerV5.Placing
