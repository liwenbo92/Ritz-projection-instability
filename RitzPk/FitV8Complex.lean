import RitzPk.FitV8Warp
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

variable {g : Point d → Point d}

def deform (hg : LipschitzWith (1/2) g) (H : OnCells K g) : Mesh d := by
  let f := move g
  have hf := move_inj hg
  refine {
    faces := (fun s : Finset (Point d) => s.image f) '' K.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro t ⟨s, hs, rfl⟩
    refine ⟨(_root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hs).image f, ?_⟩
    intro u hus hune
    obtain ⟨v, hvs, hvu⟩ := Finset.subset_image_iff.mp hus
    have hvne : v.Nonempty := by
      obtain ⟨y, hy⟩ := hune
      have hy' : y ∈ v.image f := by rw [hvu]; exact hy
      obtain ⟨x, hx, _hfx⟩ := Finset.mem_image.mp hy'
      exact ⟨x, hx⟩
    exact ⟨v, K.down_closed hs hvs hvne, hvu⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact (H.image hs).2
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    change hull (u.image (move g)) ∩ hull (v.image (move g)) ⊆ _
    rw [(H.image hu).1,(H.image hv).1,← image_inter hf,Finset.coe_image,Finset.coe_image,
      ← image_inter hf]
    unfold hull
    rw [K.convexHull_inter_convexHull hu hv]
    by_cases h : (u ∩ v).Nonempty
    · have hw := K.down_closed hu (Finset.inter_subset_left (s₁ := u) (s₂ := v)) h
      have he := (H.image hw).1
      unfold hull at he
      rw [Finset.coe_image,Finset.coe_inter] at he
      exact he.symm.subset
    · have he : (u : Cell d) ∩ (v : Cell d) = ∅ := by
        rw [← Finset.coe_inter,Finset.not_nonempty_iff_eq_empty.mp h,Finset.coe_empty]
      simp [he]

variable (hg : LipschitzWith (1/2) g) (H : OnCells K g)
theorem deform_space : (deform hg H).space = move g '' K.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,⟨s,hs,rfl⟩,hy⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨y,hy₁,rfl⟩ := (H.image hs).1.subset hy
    exact ⟨y,_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hy₁⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hy⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hy
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s.image (move g),⟨s,hs,rfl⟩,(H.image hs).1.symm.subset (mem_image_of_mem _ hy)⟩

theorem deform_rim (hz : ∀ x, x ∉ interior (P d) → g x = 0) :
    restrictComplex (deform hg H) (frontier (P d)) = restrictComplex K (frontier (P d)) := by
  have hfix (x : Point d) (hx : x ∈ frontier (P d)) : move g x = x := add_eq_left.mpr (hz _ hx.2)
  have heq (u : Finset (Point d)) (he : ∀ x ∈ u, move g x = x) :
      u.image (move g) = u := (Finset.image_congr (g := id) he).trans Finset.image_id
  ext s
  change (s ∈ (deform hg H).faces ∧ (s : Cell d) ⊆ frontier (P d)) ↔
    s ∈ K.faces ∧ (s : Cell d) ⊆ frontier (P d)
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,h⟩
    have he : u.image (move g) = u := heq u (fun x hx =>
      move_inj hg (hfix _ (h (Finset.mem_image_of_mem _ hx))))
    exact ⟨show u.image (move g) ∈ K.faces by rw [he]; exact hu,h⟩
  · rintro ⟨hs,h⟩
    exact ⟨⟨s,hs,heq s (fun x hx => hfix x (h hx))⟩,h⟩

end RitzPk.FitV8.Step
