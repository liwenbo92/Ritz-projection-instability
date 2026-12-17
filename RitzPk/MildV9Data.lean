import RitzPk.OrdersV9Faces
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

variable (P : BoundaryPresentation Ω 1)
local notation "R" => P.realization.mesh

theorem mild_data (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty)
    (J : P.MixedJoins 1) (hJ : J.selected = ∅) :
    ∃ n, ∃ B : Data Ω 1 n, ∃ W : B.Joins 1, B.β '' carrier W.pieces = ∅ := by
  have get (s) (hs : s ∈ family P) : ∃ i, s = tag P i := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i,rfl⟩
  have patches (s) (hs : s ∈ family P) :
      Nonempty (Patch (value P) 1 s) := by
    obtain ⟨i,rfl⟩ := get s hs
    let a := P.realization.regularCell (P.cell i)
    let L := (back R (P.cell i)).toContinuousLinearMap
    refine ⟨⟨chart P i,L ⁻¹' a.neighborhood,a.neighborhood_open.preimage L.continuous,
      fun _ ht => a.contains (inverse P i ht).1,a.regular.comp L.contDiff.contDiffOn
      (fun _ ht => ht),fun _ ht => (agrees P i ht).symm,lower P i⟩⟩
  let p := fun s hs => (patches s hs).some
  let B : Data Ω 1 (N R) := ⟨hb,hn,P.oneSided,family P,by
    intro s hs
    obtain ⟨i,rfl⟩ := get s hs
    rw [tag,labels,Finset.card_image_of_injective _ (unique _ _),P.facet],
    value P,inj P,onto P,p⟩

  have he : B.β '' carrier ∅ = J.selected := by simp [hJ,carrier]
  refine ⟨_,B,⟨∅,Finset.empty_subset _,by simp,J.normal,?_,?_⟩,he.trans hJ⟩
  · rw [he]; exact J.normalValid
  rw [he]; exact J.normalContinuous

theorem mild {n : ℕ} {D : TopologicalSpace.Opens (E (n+1))}
    (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty) (h : HasOneSidedRegularBoundary (D : Set (E (n+1))) 1) :
    ∃ N, ∃ B : Data D 1 N, ∃ W : B.Joins 1, B.β '' carrier W.pieces = ∅ := by
  obtain ⟨A⟩ := Geometry.P18.roughGauge_exists (by omega : 0 < n+1) hb hn
    (Geometry.P18.regular_lipschitz (Ω := D) (by decide : 1 ≤ 1) h)
  obtain ⟨Y⟩ := A.level_exists
  obtain ⟨P,_,_,⟨joins,empty⟩,_⟩ := Y.regular_presentation hd (by decide : 1 ≤ 1) hb hn h
  exact mild_data P hb hn joins empty

end RitzPk.FitV9.Orders
end
