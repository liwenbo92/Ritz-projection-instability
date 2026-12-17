import RitzPk.SphereV9Normals
import RitzPk.SphereV9Data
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

variable [NeZero d] {s : Finset (Label d)}
def seams (d : ℕ) [NeZero d] := (data d 1).skeleton.filter fun τ =>
  ∃ s : Finset (Label d), ∃ hs : s ∈ faces d, (info hs).o = false ∧ τ ⊂ s

def normalField (s : Finset (Label d)) (x : E d) : E d :=
  if h : s ∈ faces d then
    if (info h).o then (d+3:ℝ)⁻¹ • x else (-(info h).a) • e (info h).i
  else 0

theorem seam_exact {q : ℕ} (hq : 1 ≤ q) (hs : s ∈ seams d) (j : Fin d) :
    ∃ p ∈ totalDegreeSpace (count d) q, EqOn (fun t => β t j) p (face s) := by
  obtain ⟨_,t,ht,h,h'⟩ := Finset.mem_filter.mp hs
  let A := (EuclideanSpace.proj (𝕜:=ℝ) j).toLinearMap.toAffineMap.comp (plane d)
  refine ⟨A,totalDegreeSpace_mono hq (affineMap_mem_totalDegree_one A),?_⟩
  intro w hw
  change β w j = A w
  rw [(info ht).eq (face_mono h'.1 hw),fn,h]
  rfl

theorem continuous_field (hs : s ∈ faces d) : Continuous (normalField s) := by
  change Continuous (fun x => normalField s x)
  simp only [normalField,dif_pos hs]
  cases (info hs).o <;> simp <;> fun_prop

theorem extends_field (hs : s ∈ faces d) {t : Param d} (ht : t ∈ face s) {n : E d}
    (hn : IsOutwardNormal (region d) (β t) n) : normalField s (β t) = n := by
  let I := info hs
  have hk := plane_skin (I.he ▸ ht : t ∈ face (wall I.o I.σ I.u))
  rw [normalField,dif_pos hs]
  split
  · rename_i h
    exact on_outer (by rw [I.eq ht,fn,show I.o = true from h]; exact proj_sphere hk) hn
  rename_i h
  have he : β t = plane d t := by rw [I.eq ht,fn,if_neg (show I.o ≠ true from h)]
  exact on_box (he.symm ▸ hk.1) _ _ I.ha (by rw [he,I.const _ ht]) hn

theorem agreement {r : Finset (Label d)} (hs : s ∈ faces d) (hr : r ∈ faces d)
    {x : E d} (hx : x ∈ β '' face s) (hy : x ∈ β '' face r)
    (hu : x ∉ β '' carrier (seams d)) : normalField s x = normalField r x := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨v,hv,he⟩ := hy
  have hev := inj (face_subset hr hv) (face_subset hs ht) he
  subst v
  let I := info hs
  let J := info hr
  have ho : I.o = J.o := mark_eq ⟨I.σ,I.u,I.he ▸ ht⟩ ⟨J.σ,J.u,J.he ▸ hv⟩
  by_cases h : I.o = true
  · have h' : (info hr).o = true := ho.symm.trans h
    simp only [normalField,dif_pos hs,dif_pos hr,show (info hs).o = true from h,h',↓reduceIte]
  by_cases he' : s = r
  · rw [he']
  exfalso
  have hl : s ∩ r ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun eq => ?_⟩
    have sub : s ⊆ r := by rw [← eq]; exact Finset.inter_subset_right
    exact he' (Finset.eq_of_subset_of_card_le sub (by
      rw [(data d 1).size _ hr,(data d 1).size _ hs]))
  have hm : s ∩ r ∈ seams d := Finset.mem_filter.mpr
    ⟨((data d 1).mem_skeleton _).mpr ⟨s,hs,hl⟩,s,hs,Bool.eq_false_iff.mpr h,hl⟩
  apply hu
  refine ⟨t,face_subset hm ⟨ht.1,fun i hi => ?_,ht.2.2⟩,rfl⟩
  by_cases ha : i ∈ s
  · exact hv.2.1 i fun hb => hi (Finset.mem_inter.mpr ⟨ha,hb⟩)
  exact ht.2.1 i ha

def incident (d : ℕ) [NeZero d] {q : ℕ} (hq : 1 ≤ q) : Incident (data d q) where
  pieces := seams d
  original := Finset.filter_subset _ _
  exact := fun _ h => seam_exact hq h
  branch := normalField
  continuous := fun _ h => (continuous_field h).continuousOn
  extendsNormal := fun _ h _ ht _ _ hn => extends_field h ht hn
  agree := fun _ h _ h' _ hx hy hu => agreement h h' hx hy hu

end RitzPk.FitV9.Shell.Radial
end
