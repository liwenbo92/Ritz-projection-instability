import RitzPk.PlaceV5Cover
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {v : ι → E} {p : ι → ℕ} {s t : Finset ι}

theorem Legal.indep (hs : Legal v p s) :
    AffineIndependent ℝ (fun i : s => v i) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro u w hu hw h
  rw [affineCombination_eq_linear_combination _ _ _ hu,
    affineCombination_eq_linear_combination _ _ _ hw,← pad_smul,← pad_smul] at h
  have hc : circuit v (pad s u - pad s w) := by
    simp only [circuit,Pi.sub_apply,sub_smul,sum_sub_distrib,pad_sum,h,hu,hw,sub_self,and_self]
  have hz := hs.unique hs hc (fun i hi => by simp [pad,hi]) (fun i hi => by simp [pad,hi])
  funext i
  simpa [pad,i.property] using sub_eq_zero.mp (hz i)

theorem Legal.cells (hs : Legal v p s) :
    AffineIndependent ℝ ((↑) : s.image v → E) := by
  change AffineIndependent ℝ (fun x : (s.image v : Set E) => (x : E))
  rw [coe_image,Set.image_eq_range]
  exact hs.indep.range

theorem Legal.meet (hs : Legal v p s) (ht : Legal v p t) :
    convexHull ℝ (s.image v : Set E) ∩ convexHull ℝ (t.image v : Set E) =
      convexHull ℝ ((s.image v : Set E) ∩ (t.image v : Set E)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  simp only [coe_image]
  rintro x ⟨a,b⟩
  obtain ⟨u,hu,su,zu,eu⟩ := (hull_image s v x).mp a
  obtain ⟨w,hw,sw,zw,ew⟩ := (hull_image t v x).mp b
  have hc : circuit v (w - u) := by
    simp only [circuit,Pi.sub_apply,sub_smul,sum_sub_distrib,su,sw,eu,ew,sub_self,and_self]
  have h := hs.unique ht hc (fun i hi => by simpa [zu i hi] using hw i)
    (fun i hi => by simpa [zw i hi] using hu i)
  have eq : w = u := funext fun i => sub_eq_zero.mp (h i)
  subst w
  refine convexHull_mono (Set.image_inter_subset v (s:Set ι) t) ?_
  rw [← coe_inter,hull_image]
  refine ⟨u,hu,su,fun i hi => ?_,eu⟩
  by_cases hj : i ∈ s
  · exact zw _ fun hk => hi (mem_inter.mpr ⟨hj,hk⟩)
  exact zu _ hj

def net (v : ι → E) (p : ι → ℕ) :=
  simplicialComplexFromCells (fun q : {s : Finset ι // Legal v p s} => q.val.image v)
    (fun q => q.property.cells) (fun q r => q.property.meet r.property)

theorem finite (v : ι → E) (p : ι → ℕ) : (net v p).faces.Finite :=
  simplicialComplexFromCells_finite_faces _ _ _ (Set.finite_range _)

theorem Legal.mem (hs : Legal v p s) (hne : s.Nonempty) : s.image v ∈ (net v p).faces :=
  ⟨hne.image _,⟨s,hs⟩,Finset.Subset.refl _⟩

theorem extract {f : Finset E} (hf : f ∈ (net v p).faces) :
    ∃ s : Finset ι, Legal v p s ∧ s.image v = f := by
  obtain ⟨_,⟨s,hs⟩,h⟩ := hf
  refine ⟨s.filter (fun i => v i ∈ f),hs.mono (filter_subset _ _),?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  intro hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (h hx)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)

theorem space (v : ι → E) {p : ι → ℕ} (inj : Function.Injective p) :
    (net v p).space = convexHull ℝ (Set.range v) := by
  rw [net,simplicialComplexFromCells_space]
  refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
    convexHull_mono (by rw [coe_image]; exact Set.image_subset_range _ _)) ?_
  intro x hx
  obtain ⟨s,hs,_,h⟩ := solve v p inj x hx
  exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,by simpa only [coe_image] using h⟩

end RitzPk.CornerV5.Placing
