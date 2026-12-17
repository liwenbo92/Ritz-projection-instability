import RitzPk.Seeds.PhysicalFrame
import RitzPk.Response.WordEnumeration

/-! Physical ordered child words. The first letter is the outermost
physical map, whereas the transfer state applies that letter first.
Exact containment and disjointness are proved independently of a later
mesh-equivalence producer. All coordinates remain Euclidean. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators
variable {d : ℕ} {ι : Type*} [Fintype ι]

namespace ChildSimilarity
theorem injective (F : ChildSimilarity d) : Function.Injective F.apply :=
  (show Function.LeftInverse F.inv F.apply from F.inv_apply).injective

theorem dist_apply (F : ChildSimilarity d) (x y : E d) :
    dist (F.apply x) (F.apply y) = F.ratio*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have h : F.apply x-F.apply y = F.ratio • F.rotation (x-y) := by
    simp only [ChildSimilarity.apply,map_sub,smul_sub]; abel
  rw [h,norm_smul,F.rotation.norm_map,Real.norm_eq_abs,abs_of_pos F.ratioPos]
end ChildSimilarity

/-- Actual physical word map and accumulated similarity ratio. -/
def wordMap (F : ι → ChildSimilarity d) : (n : ℕ) → Word ι n → E d → E d
  | 0, _, x => x
  | n+1,w,x => (F (w 0)).apply (wordMap F n (fun j => w j.succ) x)

theorem wordMap_injective (F : ι → ChildSimilarity d) (n : ℕ) (w : Word ι n) :
    Function.Injective (wordMap F n w) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (F (w 0)).injective.comp (ih (fun j => w j.succ))

theorem wordMap_dist (F : ι → ChildSimilarity d) (n : ℕ) (w : Word ι n) (x y : E d) :
    dist (wordMap F n w x) (wordMap F n w y) = wordWeight (fun i => (F i).ratio) w * dist x y := by
  induction n with
  | zero => simp [wordMap,wordWeight]
  | succ n ih => rw [wordMap,wordMap,(F (w 0)).dist_apply,ih,wordWeight_cons,mul_assoc]

/-- An n-fold child image of the closed parent is contained in that
closed parent, with no shape or derivative assumptions needed here. -/
theorem wordMap_image_subset (F : ι → ChildSimilarity d) (P : Set (E d))
    (hF : ∀ i, (F i).apply '' P ⊆ P) (n : ℕ) (w : Word ι n) : wordMap F n w '' P ⊆ P := by
  induction n with
  | zero => simpa [wordMap]
  | succ n ih =>
    rintro x ⟨y,hy,rfl⟩
    exact hF (w 0) ⟨wordMap F n (fun j => w j.succ) y,ih _ ⟨y,hy,rfl⟩,rfl⟩

theorem wordMap_first_child (F : ι → ChildSimilarity d) (P : Set (E d))
    (hF : ∀ i, (F i).apply '' P ⊆ P) (n : ℕ) (w : Word ι (n+1)) :
    wordMap F (n+1) w '' P ⊆ (F (w 0)).apply '' P := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨wordMap F n (fun j => w j.succ) y,wordMap_image_subset F P hF n _ ⟨y,hy,rfl⟩,rfl⟩

/-- Equal-depth words with different labels have disjoint closed images.
The proof splits at the first different letter, preserving true ordered
geometry rather than using a count or a nominal mesh level. -/
theorem wordMap_pairwise_disjoint (F : ι → ChildSimilarity d) (P : Set (E d))
    (hF : ∀ i, (F i).apply '' P ⊆ P)
    (hdis : Pairwise (fun i j => Disjoint ((F i).apply '' P) ((F j).apply '' P))) (n : ℕ) :
    Pairwise (fun w v : Word ι n => Disjoint (wordMap F n w '' P) (wordMap F n v '' P)) := by
  induction n with
  | zero => intro w v h; exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro w v hne
    by_cases h : w 0 = v 0
    · have ht : (fun j : Fin n => w j.succ) ≠ (fun j : Fin n => v j.succ) := by
        intro he; apply hne; funext j
        refine Fin.cases h (fun i => congrFun he i) j
      rw [Set.disjoint_left]
      rintro x ⟨y,hy,hxy⟩ ⟨z,hz,hxz⟩
      change (F (w 0)).apply (wordMap F n (fun j => w j.succ) y) = x at hxy
      change (F (v 0)).apply (wordMap F n (fun j => v j.succ) z) = x at hxz
      rw [← h] at hxz
      have he := (F (w 0)).injective (hxy.trans hxz.symm)
      exact Set.disjoint_left.mp (ih ht) ⟨y,hy,rfl⟩ ⟨z,hz,he.symm⟩
    · exact (hdis h).mono (wordMap_first_child F P hF n w) (wordMap_first_child F P hF n v)

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

theorem closedChild_subset (i : Fin G.count) :
    (G.child i).apply '' closure (G.parent : Set (E d)) ⊆ closure (G.parent : Set (E d)) :=
  (G.childInterior i).trans subset_closure

theorem word_closed_disjoint (n : ℕ) :
    Pairwise (fun w v : Word (Fin G.count) n => Disjoint
      (wordMap G.child n w '' closure (G.parent : Set (E d)))
      (wordMap G.child n v '' closure (G.parent : Set (E d)))) :=
  wordMap_pairwise_disjoint G.child _ G.closedChild_subset G.childDisjoint n

/-- Each positive-depth closed word lies in the actual open parent. -/
theorem word_closed_interior (n : ℕ) (w : Word (Fin G.count) (n+1)) :
    wordMap G.child (n+1) w '' closure (G.parent : Set (E d)) ⊆ (G.parent : Set (E d)) :=
  (wordMap_first_child G.child _ G.closedChild_subset n w).trans (G.childInterior (w 0))
end PhysicalFrameGeometry
end RitzPk
