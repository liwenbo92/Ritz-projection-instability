import RitzPk.V05Faces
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

theorem projected_unique {u v : Weights m} (j : J) (ht : u.total = v.total)
    (hp : u.proj = v.proj) (hu : unpack u j = 0) (hv : unpack v j = 0) :
    u = v := by
  obtain ⟨t,rfl,_⟩ := unique_relation ht hp
  have hz : t = 0 := by
    have h : (m:ℝ)+1 ≠ 0 := by positivity
    rcases j with _|(_|i) <;> simp only [unpack,slide] at hu hv
    · exact (mul_eq_zero.mp (show 2*((m:ℝ)+1)*t=0 by linarith)).resolve_left
        (mul_ne_zero (by norm_num) h)
    · exact (mul_eq_zero.mp (show ((m:ℝ)+1)*t=0 by linarith)).resolve_left h
    linarith
  simp [hz,slide]

theorem face_independent (ε : ℝ) (j : J) :
    AffineIndependent ℝ ((↑) : face ε j → V) := by
  have he : (face ε j : Set V) =
      Set.range (fun i : dropOne j => vertex ε i) := by
    rw [face,coe_image,Set.image_eq_range]
    rfl
  change AffineIndependent ℝ (fun x : (face ε j : Set V) => (x : V))
  rw [he]
  apply AffineIndependent.range
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro u v hu hv h
  rw [affineCombination_eq_linear_combination _ _ _ hu,
    affineCombination_eq_linear_combination _ _ _ hv,← pad_smul,← pad_smul,
    ← pack_point,← pack_point] at h
  have hz (w : dropOne j → ℝ) : unpack (pack (pad (dropOne j) w)) j = 0 := by
    have heq : ∀ (a : J → ℝ), unpack (pack a) j = a j := by
      intro a
      rcases j with _|(_|i) <;> rfl
    rw [heq]
    simp [pad,dropOne]
  have hh := projected_unique j (by rw [pack_total,pack_total,pad_sum,pad_sum,hu,hv])
    (Prod.mk.inj (chart_inj _ h)).1 (hz u) (hz v)
  funext i
  have hk (w : dropOne j → ℝ) : unpack (pack (pad (dropOne j) w)) i.val = w i := by
    have heq : ∀ k : J, unpack (pack (pad (dropOne j) w)) k = pad (dropOne j) w k := by
      rintro (_|(_|k)) <;> rfl
    rw [heq]
    simp [pad,i.property]
  rw [← hk u,hh,hk]

def sideIndex : J → Bool
  | some (some _) => true
  | _ => false

theorem side_iff (u : Weights m) (b : Bool) :
    (∃ j : J, sideIndex j = b ∧ unpack u j = 0) ↔
      if b then u.axis else u.base := by
  cases b <;> simp [Option.exists,sideIndex,unpack,axis,base]

theorem face_inter (ε : ℝ) (j k : J) (hs : sideIndex j = sideIndex k ∨ 0 < ε) :
    convexHull ℝ (face ε j : Set V) ∩ convexHull ℝ (face ε k : Set V) =
      convexHull ℝ ((face ε j : Set V) ∩ (face ε k : Set V)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hj,hk⟩
  obtain ⟨u,hu,huj,rfl⟩ := (face_iff ε j _).mp hj
  obtain ⟨v,hv,hvk,he⟩ := (face_iff ε k _).mp hk
  have huv : v = u := by
    rcases hs with h|h
    · apply same_side hv hu (Prod.mk.inj (chart_inj _ he)).1
      have a := (side_iff v (sideIndex j)).mp ⟨k,h.symm,hvk⟩
      have b := (side_iff u (sideIndex j)).mp ⟨j,rfl,huj⟩
      cases hj' : sideIndex j <;> rw [hj'] at a b
      · exact Or.inr ⟨a,b⟩
      · exact Or.inl ⟨a,b⟩
    exact point_inj h hv hu he
  subst v
  apply (convexHull_mono (s:=vertex ε '' (↑(dropOne j ∩ dropOne k) : Set J)) ?_)
  · rw [hull_image]
    refine ⟨unpack u,?_,(pack_total _).symm.trans hu.1,?_,(pack_point ε _).symm⟩
    · rintro (_|(_|i))
      · exact hu.2.1
      · exact hu.2.2.1
      exact hu.2.2.2 i
    intro i hi
    by_cases hij : i = j
    · exact hij.symm ▸ huj
    by_cases hik : i = k
    · exact hik.symm ▸ hvk
    simp [dropOne,hij,hik] at hi
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨mem_image_of_mem _ (mem_inter.mp hi).1,mem_image_of_mem _ (mem_inter.mp hi).2⟩

end RitzPk.CornerV5
