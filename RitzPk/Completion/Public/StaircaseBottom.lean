import RitzPk.Completion.Public.StaircaseCap

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism.Tile
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set
open scoped Classical

variable {d : ℕ}

/-- Vertex preservation and agreement with the actual forward maps
give a bidirectional affine identification on the selected face. The
projection may collapse other edges of the full reference simplex. -/
theorem link_of_projection (X Y : Tile d) (s : Finset (Fin (d+1)))
    (B : E d →ᵃ[ℝ] E d)
    (hv : ∀ k ∈ s, ∃ r, B (X.basis k) = Y.basis r)
    (hf : EqOn (Y.T.forward ∘ B) X.T.forward (X.ref s)) :
    ∃ t, X.Link Y s t := by
  let S := X.basis '' (s : Set (Fin (d+1)))
  let t := Finset.univ.filter (fun r => Y.basis r ∈ B '' S)
  have hgen : B '' S = Y.basis '' (t : Set (Fin (d+1))) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
      obtain ⟨r,hr⟩ := hv k hk
      have hm : Y.basis r ∈ B '' S := ⟨X.basis k,⟨k,hk,rfl⟩,hr⟩
      exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hr.symm⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact (Finset.mem_filter.mp hr).2
  have him : B '' X.ref s = Y.ref t := by
    change B '' convexHull ℝ S = convexHull ℝ (Y.basis '' (t : Set (Fin (d+1))))
    rw [B.image_convexHull,hgen]
  have hi : InjOn B (X.ref s) := by
    intro x hx y hy hxy
    apply X.inj (X.ref_sub s hx) (X.ref_sub s hy)
    exact (hf hx).symm.trans ((congrArg Y.T.forward hxy).trans (hf hy))
  have hB : BijOn B (X.ref s) (Y.ref t) := by
    rw [← him]
    exact ⟨fun _ hx => mem_image_of_mem _ hx,hi,fun _ hx => hx⟩
  have hpre : ∀ r : Fin (d+1), ∃ x : E d, r ∈ t → x ∈ X.ref s ∧ B x = Y.basis r := by
    intro r
    by_cases hr : r ∈ t
    · have hy : Y.basis r ∈ Y.ref t :=
        subset_convexHull ℝ _ (mem_image_of_mem _ hr)
      obtain ⟨x,hx,he⟩ := hB.surjOn hy
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose v hv' using hpre
  let A := nodal Y.basis v
  have ha (r : Fin (d+1)) : A (Y.basis r) = v r := nodal_vertex _ _ _
  have hA : MapsTo A (Y.ref t) (X.ref s) := by
    have hsub : A '' Y.ref t ⊆ X.ref s := by
      unfold ref
      rw [A.image_convexHull]
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
      rw [ha]
      exact (hv' r hr).1
    exact fun _ hy => hsub (mem_image_of_mem _ hy)
  have hBA : EqOn (B.comp A) (AffineMap.id ℝ (E d)) (Y.ref t) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨r,hr,rfl⟩
    change B (A (Y.basis r)) = Y.basis r
    rw [ha]
    exact (hv' r hr).2
  have hb (y : E d) (hy : y ∈ Y.ref t) : B (A y) = y := hBA hy
  have hab (x : E d) (hx : x ∈ X.ref s) : A (B x) = x :=
    hi (hA (hB.mapsTo hx)) hx (hb _ (hB.mapsTo hx))
  have hAbij : BijOn A (Y.ref t) (X.ref s) := by
    refine ⟨hA,?_,?_⟩
    · intro x hx y hy he
      exact (hb x hx).symm.trans ((congrArg B he).trans (hb y hy))
    · intro x hx
      exact ⟨B x,hB.mapsTo hx,hab x hx⟩
  refine ⟨t,⟨B,hB,hf⟩,A,hAbij,?_⟩
  intro y hy
  exact (hf (hA hy)).symm.trans (congrArg Y.T.forward (hb y hy))

end RitzPk.Completion.Geometry.Prism.Tile

namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}
  {F : SurfaceFacet (P := P) Q m} {p : F.Idx} {j : Fin (2^m)}
  {b : AffineBasis (Fin (d+1)) ℝ (E d)} {X : Tile d}

def baseProjection (F : SurfaceFacet (P := P) Q m) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) : E d →ᵃ[ℝ] E d :=
  (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (F.param p b)

theorem Models.base_vertex (h : F.Models u j p b X) (k : Fin (d+1)) :
    ∃ r, F.baseProjection p b (X.basis k) = (Tile.old Q m F.i).basis r := by
  have hv (i : F.Idx) : ∃ r, F.base i = (Tile.old Q m F.i).basis r :=
    ⟨FixedChart.physicalVertexPermutation (Q.mesh m) F.i i.val,
      FixedChart.orderedReferenceBasis_apply (Q.mesh m) F.i i.val⟩
  change ∃ r, (F.param p b (X.basis k)).1 = (Tile.old Q m F.i).basis r
  rw [h.basis,param,nodal_vertex,Function.comp_apply]
  cases F.labels k with
  | none => exact hv p
  | some i => exact hv i

/-- The zero level is selected on the new reference simplex. Both
the identification of the physical intersection and agreement with the
old parametrization hold on the entire resulting face. -/
theorem Models.bottom_projection (h : F.Models u j p b X) (H : P.ShortHeight u L) :
    ∃ s, X.T.cell ∩ closure (P.proxy : Set (E d)) = X.face s ∧
      EqOn ((Tile.old Q m F.i).T.forward ∘ F.baseProjection p b) X.T.forward (X.ref s) := by
  obtain ⟨s,hs⟩ := h.bottom_face H
  refine ⟨s,hs.symm,?_⟩
  intro x hx
  have hxr := X.ref_sub s hx
  let w := F.place j (F.param p b x)
  have hw : w ∈ P.normalizedCylinder := h.in_cylinder hxr
  have he : X.T.forward x = P.normalizedFlow u w := by
    rw [h.ref_eq] at hxr
    exact h.eq hxr
  have hc : X.T.forward x ∈ X.T.cell ∩ closure (P.proxy : Set (E d)) := by
    rw [← hs]
    exact ⟨x,hx,rfl⟩
  have hb : X.T.forward x ∈ frontier (P.proxy : Set (E d)) := by
    rw [← H.normalized_seam,← H.normalized_image]
    exact ⟨⟨w,hw,he.symm⟩,hc.2⟩
  have hxy : w = (X.T.forward x,0) :=
    H.normalized_injective hw ⟨hb,le_rfl,zero_le_one⟩
      (he.symm.trans (P.normalized_zero u _ hb).symm)
  exact congrArg Prod.fst hxy

/-- Includes positive layers and all pivot orders. The chosen old cell
is always the original owner of this fine surface facet. -/
theorem Models.attached (h : F.Models u j p b X) (H : P.ShortHeight u L) :
    X.Attached Q m := by
  obtain ⟨s,hcut,hf⟩ := h.bottom_projection H
  obtain ⟨t,ht⟩ := X.link_of_projection (Tile.old Q m F.i) s (F.baseProjection p b)
    (fun k _ => h.base_vertex k) hf
  exact ⟨F.i,t,s,hcut.trans ht.1.eq,ht.symm⟩

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
