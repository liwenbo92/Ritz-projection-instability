import RitzPk.Completion.Geometry.MatchedFacetIncidence
import RitzPk.Completion.Geometry.SurfaceLip
import RitzPk.Completion.Geometry.TileNull
import RitzPk.Completion.Public.AvailableHostFaceRestriction

/-!
# Joining curved tiles along a single old boundary face

A new tile specifies its bottom trace in just one old cell. Intersect
the two old faces there and transport that subface in both directions.
This includes an empty bottom and attachments only at lower strata.
No orientation choice for the vertex sets is required.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped NNReal Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

structure Tile (d : ℕ) where
  T : MappedCell d
  basis : AffineBasis (Fin (d+1)) ℝ (E d)
  hull : convexHull ℝ (range basis) = T.refCell
  lip : ∃ K : ℝ≥0, LipschitzOnWith K T.forward T.refCell

namespace Tile
variable (X Y Z : Tile d) (s t : Finset (Fin (d+1)))

def ref (s : Finset (Fin (d+1))) := convexHull ℝ (X.basis '' (s : Set (Fin (d+1))))
def face (s : Finset (Fin (d+1))) := X.T.forward '' X.ref s

theorem ref_sub : X.ref s ⊆ X.T.refCell := by
  rw [← X.hull]
  exact convexHull_mono (image_subset_range _ _)

theorem inj : InjOn X.T.forward X.T.refCell := by
  intro x hx y hy h
  exact (X.T.leftInverse hx).symm.trans ((congrArg X.T.inverse h).trans (X.T.leftInverse hy))

theorem face_sub : X.face s ⊆ X.T.cell := by
  rintro _ ⟨x,hx,rfl⟩
  exact X.T.mapsForward (X.ref_sub s hx)

theorem full : X.face Finset.univ = X.T.cell := by
  apply Subset.antisymm (X.face_sub _)
  intro x hx
  refine ⟨X.T.inverse x,?_,X.T.rightInverse hx⟩
  rw [ref,Finset.coe_univ,image_univ,X.hull]
  exact X.T.mapsInverse hx

theorem ref_of_face_eq (he : X.face s = X.face t) : X.ref s = X.ref t := by
  have h (a b : Finset (Fin (d+1))) (hab : X.face a = X.face b) : X.ref a ⊆ X.ref b := by
    intro x hx
    have hy : X.T.forward x ∈ X.face b := by
      rw [← hab]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,heq⟩ := hy
    exact (X.inj (X.ref_sub b hy) (X.ref_sub a hx) heq) ▸ hy
  exact Subset.antisymm (h s t he) (h t s he.symm)

def Arrow (s t : Finset (Fin (d+1))) : Prop :=
  ∃ A : E d →ᵃ[ℝ] E d, BijOn A (X.ref s) (Y.ref t) ∧
    EqOn (Y.T.forward ∘ A) X.T.forward (X.ref s)

def Link (s t : Finset (Fin (d+1))) : Prop := X.Arrow Y s t ∧ Y.Arrow X t s

def Meets : Prop := ∃ s t, X.T.cell ∩ Y.T.cell = X.face s ∧ X.Link Y s t

variable {X Y Z s t}

theorem Arrow.eq (h : X.Arrow Y s t) : X.face s = Y.face t := by
  obtain ⟨A,hA,ha⟩ := h
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨A x,hA.mapsTo hx,ha hx⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hA.surjOn hy
    exact ⟨x,hx,(ha hx).symm⟩

theorem Arrow.comp {v : Finset (Fin (d+1))} (h : X.Arrow Y s t) (k : Y.Arrow Z t v) :
    X.Arrow Z s v := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  exact ⟨B.comp A,hB.comp hA,fun _ hx => (hb (hA.mapsTo hx)).trans (ha hx)⟩

theorem Link.symm (h : X.Link Y s t) : Y.Link X t s := ⟨h.2,h.1⟩

theorem Link.comp {v : Finset (Fin (d+1))} (h : X.Link Y s t) (k : Y.Link Z t v) :
    X.Link Z s v := ⟨h.1.comp k.1,k.2.comp h.2⟩

theorem Link.restrict (h : X.Link Y s t) (a : Finset (Fin (d+1))) (ha : a ⊆ s) :
    ∃ b, X.Link Y a b := by
  obtain ⟨⟨A,hA,he⟩,⟨B,hB,hf⟩⟩ := h
  obtain ⟨b,hb,hab⟩ := Public.AvailableHost.affine_face_subface X.basis Y.basis s t A hA a ha
  have has : X.ref a ⊆ X.ref s := convexHull_mono (image_mono ha)
  have hbt : Y.ref b ⊆ Y.ref t := convexHull_mono (image_mono hb)
  have hfwd : X.Arrow Y a b := ⟨A,hab,he.mono has⟩
  obtain ⟨c,_,hbc⟩ := Public.AvailableHost.affine_face_subface Y.basis X.basis t s B hB b hb
  have hbwd : Y.Arrow X b c := ⟨B,hbc,hf.mono hbt⟩
  have heq := X.ref_of_face_eq a c (hfwd.eq.trans hbwd.eq)
  refine ⟨b,hfwd,B,?_,hf.mono hbt⟩
  rw [heq]
  exact hbc

theorem Meets.symm (h : X.Meets Y) : Y.Meets X := by
  obtain ⟨a,b,hc,hl⟩ := h
  exact ⟨b,a,(inter_comm _ _).trans (hc.trans hl.1.eq),hl.symm⟩

theorem Meets.transition (h : X.Meets Y)
    (hs : X.face s = X.T.cell ∩ Y.T.cell) (ht : Y.face t = X.T.cell ∩ Y.T.cell) :
    X.Arrow Y s t := by
  obtain ⟨a,b,hc,hl⟩ := h
  have e := X.ref_of_face_eq s a (hs.trans hc)
  have f := Y.ref_of_face_eq t b (ht.trans (hc.trans hl.1.eq))
  unfold Arrow
  rw [e,f]
  exact hl.1

theorem Meets.ae (h : X.Meets Y) (hne : X.T.cell ≠ Y.T.cell) :
    AEDisjoint volume X.T.cell Y.T.cell := by
  obtain ⟨a,b,hc,hl⟩ := h
  change volume (X.T.cell ∩ Y.T.cell) = 0
  rw [hc]
  by_cases ha : a = Finset.univ
  · have hb : b ≠ Finset.univ := by
      intro hb
      apply hne
      simpa only [ha,hb,X.full,Y.full] using hl.1.eq
    rw [hl.1.eq]
    obtain ⟨_,hY⟩ := Y.lip
    exact tile_face_null Y.T Y.basis Y.hull hY b hb
  · obtain ⟨_,hX⟩ := X.lip
    exact tile_face_null X.T X.basis X.hull hX a ha

/-- Reuse the actual level cells with their existing parameterizations. -/
def old (Q : SurfaceP1Hierarchy D) (m : ℕ) (i : Fin (Q.mesh m).n) : Tile d where
  T := (Q.mesh m).T i
  basis := CompatibleNodal.referenceBasis (Q.mesh m) i
  hull := CompatibleNodal.referenceBasis_hull (Q.mesh m) i
  lip := SurfaceParent.forward_lipschitz (Q.unchanged m) i

theorem old_meets (Q : SurfaceP1Hierarchy D) (m : ℕ) (i j : Fin (Q.mesh m).n) :
    (old Q m i).Meets (old Q m j) := by
  by_cases hij : i = j
  · subst j
    let X := old Q m i
    have h : X.Arrow X Finset.univ Finset.univ :=
      ⟨AffineMap.id ℝ _,⟨fun _ hx => hx,fun _ _ _ _ e => e,fun x hx => ⟨x,hx,rfl⟩⟩,fun _ _ => rfl⟩
    exact ⟨Finset.univ,Finset.univ,by rw [inter_self]; exact X.full.symm,h,h⟩
  obtain ⟨s,t,hs,ht⟩ := (Q.unchanged m).faceToFace i j hij
  refine ⟨s,t,hs,(Q.unchanged m).compatible i j hij s t hs.symm ht.symm,?_⟩
  exact (Q.unchanged m).compatible j i (Ne.symm hij) t s
    (ht.symm.trans (inter_comm _ _)) (hs.symm.trans (inter_comm _ _))

/-- Only the bottom face inside a single old cell is named. The empty
face is allowed at positive layers. -/
def Attached (X : Tile d) (Q : SurfaceP1Hierarchy D) (m : ℕ) : Prop :=
  ∃ j : Fin (Q.mesh m).n, ∃ a b, X.T.cell ∩ closure (D : Set (E d)) =
    (old Q m j).face a ∧ (old Q m j).Link X a b

theorem Attached.meets {Q : SurfaceP1Hierarchy D} {m : ℕ} (h : X.Attached Q m)
    (i : Fin (Q.mesh m).n) : (old Q m i).Meets X := by
  obtain ⟨j,a,b,hbot,hlink⟩ := h
  obtain ⟨s,t,hs,hjt⟩ := old_meets Q m j i
  let J := old Q m j
  let I := old Q m i
  have hi : I.T.cell ⊆ closure (D : Set (E d)) := by
    rw [(Q.mesh m).cover]
    exact subset_iUnion (fun k => ((Q.mesh m).T k).cell) i
  have hcut : I.T.cell ∩ X.T.cell = J.face (a ∩ s) := by
    have hf : J.face a ∩ J.face s = J.face (a ∩ s) :=
      Matched.physicalFace_inter (Q.mesh m) j a s
    have hsub : J.face a ⊆ J.T.cell := J.face_sub a
    rw [← hf,← hs]
    have he : I.T.cell ∩ X.T.cell = I.T.cell ∩ J.face a := by
      rw [← hbot]
      exact Subset.antisymm (fun _ hx => ⟨hx.1,hx.2,hi hx.1⟩)
        (fun _ hx => ⟨hx.1,hx.2.1⟩)
    rw [he]
    exact Subset.antisymm (fun _ hx => ⟨hx.2,hsub hx.2,hx.1⟩)
      (fun _ hx => ⟨hx.2.2,hx.1⟩)
  obtain ⟨r,hr⟩ := hjt.restrict (a ∩ s) Finset.inter_subset_right
  obtain ⟨v,hv⟩ := hlink.restrict (a ∩ s) Finset.inter_subset_left
  exact ⟨r,v,hcut.trans hr.1.eq,hr.symm.comp hv⟩

end Tile
end RitzPk.Completion.Geometry.Prism
