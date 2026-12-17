import RitzPk.SphereV9Label
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

def wall (o : Bool) (σ : Perm) (u : Bool) :=
  (labels o σ).erase (key o σ (if u then 0 else Fin.last d))

def faces (d : ℕ) : Finset (Finset (Label d)) :=
  Finset.univ.image (fun a : Bool × Equiv.Perm (Fin d) × Bool => wall a.1 a.2.1 a.2.2)

theorem size (o : Bool) (σ : Perm) (u : Bool) : (wall o σ u).card = d := by
  rw [wall,labels,Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    Finset.card_image_of_injective _ (unique o σ)]
  simp

theorem sorted {o : Bool} {σ : Perm} {t : Param d} (ht : t ∈ face (labels o σ)) :
    decode d t ∈ orderedUnitSimplex σ := by
  rw [← convexHull_chainVertex_eq_orderedUnitSimplex,← decoded_face o]
  exact mem_image_of_mem _ ht

theorem bit {o : Bool} {σ : Perm} {u : Bool} [NeZero d] :
    ∃ (i : Fin d) (c : ℝ), (c = 0 ∨ c = 1) ∧
      ∀ t ∈ face (wall o σ u), decode d t i = c := by
  have aux (i : Fin d) (c : ℝ) (h : ∀ k, key o σ k ∈ wall o σ u → chainVertex σ k i = c) :
      ∀ t ∈ face (wall o σ u), decode d t i = c := by
    intro t ht
    have ht' (v : Label d) : t v * vec v i = t v*c := by
      by_cases hv : v ∈ wall o σ u
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
        rw [vec_key,h _ hv]
      rw [ht.2.1 _ hv,zero_mul,zero_mul]
    change (∑ v, t v • vec v) i = c
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ht',← Finset.sum_mul,ht.2.2,one_mul]
  cases u
  · let j : Fin d := ⟨d-1,by have := NeZero.ne d; omega⟩
    refine ⟨σ j,0,Or.inl rfl,aux _ _ ?_⟩
    intro k hk
    have hn : k ≠ Fin.last d := fun he => (Finset.mem_erase.mp hk).1 (congrArg _ he)
    simp only [chainVertex,Equiv.symm_apply_apply,j,ite_eq_right_iff]
    intro h
    exact (hn (Fin.ext (by simp; omega))).elim
  refine ⟨σ 0,1,Or.inr rfl,aux _ _ ?_⟩
  intro k hk
  have hn : k ≠ 0 := fun he => (Finset.mem_erase.mp hk).1 (congrArg _ he)
  have hz : 0 < k.val := Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
  simp [chainVertex,hz]

theorem covers (o : Bool) (x : P) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hb : ∃ i, x i = 0 ∨ x i = 1) :
    ∃ (σ : Perm) (u : Bool) (t : Param d), t ∈ face (wall o σ u) ∧ decode d t = x := by
  obtain ⟨σ,hσ⟩ := exists_perm_antitone x
  have he : x ∈ decode d '' face (labels o σ) := by
    rw [decoded_face,convexHull_chainVertex_eq_orderedUnitSimplex]
    exact ⟨hx,hσ⟩
  obtain ⟨t,ht,rfl⟩ := he
  obtain ⟨i,hi⟩ := hb
  have hm (u : Bool) (h : t (key o σ (if u then 0 else Fin.last d)) = 0) :
      t ∈ face (wall o σ u) := by
    refine ⟨ht.1,fun j hj => ?_,ht.2.2⟩
    by_cases ha : j = key o σ (if u then 0 else Fin.last d)
    · exact ha.symm ▸ h
    exact ht.2.1 _ (fun he => hj (Finset.mem_erase.mpr ⟨ha,he⟩))
  have hl : ∑ v, t v * vec v i = decode d t i := by
    change _ = (∑ v, t v • vec v) i
    simp
  rcases hi with hi | hi
  · refine ⟨σ,false,t,hm false ?_,rfl⟩
    have h := Finset.single_le_sum (f := fun v => t v * vec v i)
      (fun v _ => mul_nonneg (ht.1 v) (by unfold vec; split <;> norm_num))
      (Finset.mem_univ (key o σ (Fin.last d)))
    rw [hl,hi,vec_key,chainVertex_last,Pi.one_apply,mul_one] at h
    exact le_antisymm h (ht.1 _)
  refine ⟨σ,true,t,hm true ?_,rfl⟩
  have h := Finset.single_le_sum (f := fun v => t v - t v * vec v i)
    (fun v _ => sub_nonneg.mpr (mul_le_of_le_one_right (ht.1 v) (by unfold vec; split <;> norm_num)))
    (Finset.mem_univ (key o σ 0))
  rw [Finset.sum_sub_distrib,hl,hi,ht.2.2,vec_key,chainVertex_zero,Pi.zero_apply,mul_zero,sub_zero,sub_self] at h
  exact le_antisymm h (ht.1 _)

end RitzPk.FitV9.Shell.Radial
end
