import RitzPk.EveryV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

namespace Inter
open FullMappedNodal PolynomialNodal
variable (P : Order R.mesh)

variable {f : E d → ℝ} {K : ℝ≥0}

variable [NeZero d] {X : Base Ω}

omit [NeZero d] in
theorem convex_bound (R : FixedRealization Ω) (f : E d → ℝ) (b : ℝ)
    (h : ∀ x ∈ frontier (Ω : Set (E d)), |f x| ≤ b) (x : E d) (hx : x ∈ frontier (Ω : Set (E d))) :
    |interpolant R.mesh 1 f x| ≤ b := by
  obtain ⟨i,s,⟨y,hy,rfl⟩,hb⟩ := R.boundaryFitted x hx
  have hm := FixedChart.referenceFace_subset R.mesh i s hy
  rw [interpolant_on_cell R 1 one_pos f i ((R.mesh.T i).mapsForward hm),
    FullMappedNodal.piece,Function.comp_apply,(R.mesh.T i).leftInverse hm]
  let p := referencePiece R.mesh 1 f i
  have hv (j : Fin (d+1)) (hj : j ∈ s) : |p.val (R.mesh.vertices i j)| ≤ b := by
    let u : BaryIndex d 1 := ⟨fun l => if l = j then 1 else 0,by simp [apply_ite Fin.val]⟩
    have he : latticeNode (CompatibleNodal.referenceBasis R.mesh i) u = R.mesh.vertices i j := by
      rw [latticeNode,Finset.sum_eq_single j]
      · simp [mass,u]; rfl
      · intro k _ hk
        simp [mass,u,hk]
      simp
    change |(referencePiece R.mesh 1 f i).val _| ≤ b
    rw [← he,referencePiece_node _ _ one_pos,physicalNode,he]
    exact h _ (hb (mem_image_of_mem _ (subset_convexHull ℝ _ (mem_image_of_mem _ hj))))
  have hp : p.val ∈ affineFunctions d := (totalDegree_one_eq_affine d).le p.property
  rw [mem_affineFunctions_iff] at hp
  obtain ⟨c,L,hL⟩ := hp
  let V := {z : E d | |p.val z| ≤ b}
  have hc : Convex ℝ V := by
    intro v hv' w hw a a' ha ha' ha''
    change |p.val _| ≤ b at hv' hw ⊢
    rw [← hL] at hv' hw ⊢
    simp only [map_add,map_smul,smul_eq_mul,abs_le] at hv' hw ⊢
    constructor <;> nlinarith [congrArg (fun t : ℝ => t*c) ha'',congrArg (fun t : ℝ => t*b) ha'']
  exact convexHull_min (by rintro _ ⟨j,hj,rfl⟩; exact hv j hj) hc hy

theorem first_order {j : ℕ} {Z : Height X K} (hz : Sampled P 1 j Z)
    (b : ℝ) (h : ∀ x ∈ edge X, |X.b x| ≤ b) (p : E d) (hp : p ∈ edge X) : |Z.z p| ≤ b := by
  obtain ⟨g,hg,hz,_⟩ := hz
  rw [hz,Function.comp_apply]
  apply convex_bound (stage P j).realization g b
  · rw [← image X]
    rintro _ ⟨y,hy,rfl⟩
    exact (congrArg abs (hg hy)).le.trans (h y hy)
  rw [← image X]
  exact mem_image_of_mem _ hp

end Inter
end RitzPk.FitV9.Tube.Fold
end
