import RitzPk.Completion.Public.LipschitzR65ReparamGlobal
import RitzPk.Completion.Public.LipschitzAnnularImage

/-! Transport the full fixed chart system by a general two-sided
change of time. Keep the same raw reference cells and permutations. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular.Reparam
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open RitzPk.Completion.Geometry PersistentReference
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {h : E d → ℝ → ℝ} {K : ℝ} (H : Reparam P h K) (R : FixedRealization Ω)

def moved (H : Reparam P h K) (R : FixedRealization Ω) : MappedMesh Ω where
  n := R.mesh.n
  nPos := R.mesh.nPos
  bounded := R.mesh.bounded
  T i := SuppliedFamily.physicalHomeomorphCell (R.mesh.T i) (H.home)
  vertices := R.mesh.vertices
  independent := R.mesh.independent
  refSimplex := R.mesh.refSimplex
  interiorsFit := by
    intro i
    change interior (H.home '' (R.mesh.T i).cell) ⊆ (Ω : Set (E d))
    rw [← (H.home).image_interior]
    exact (image_mono (R.mesh.interiorsFit i)).trans (H.image).subset
  interiorsNonempty := by
    intro i
    change (interior (H.home '' (R.mesh.T i).cell)).Nonempty
    rw [← (H.home).image_interior]
    exact (R.mesh.interiorsNonempty i).image _
  cover := by
    change closure (Ω : Set (E d)) = ⋃ i, H.home '' (R.mesh.T i).cell
    exact (congrArg closure (H.image)).symm.trans (by
      rw [← (H.home).image_closure,R.mesh.cover,Set.image_iUnion])
  aeDisjoint := by
    intro i j hij
    change volume ((H.home '' (R.mesh.T i).cell) ∩ (H.home '' (R.mesh.T j).cell)) = 0
    rw [← Set.image_inter (H.home).injective]
    exact Host.lipschitzOn_image_null (H.lip).lipschitzOnWith (R.mesh.aeDisjoint hij)

theorem moved_face (i : Fin R.mesh.n) (s : Finset (Fin (d+1))) :
    (moved H R).physicalFace i s = H.home '' R.mesh.physicalFace i s := by
  rw [MappedMesh.physicalFace,MappedMesh.physicalFace,Set.image_image] <;> rfl

def realization (H : Reparam P h K) (R : FixedRealization Ω) : FixedRealization Ω where
  mesh := moved H R
  faceToFace := by
    intro i j hij
    obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
    refine ⟨s,t,?_,?_⟩
    · rw [moved_face,← hs,Set.image_inter (H.home).injective] <;> rfl
    · rw [moved_face,← ht,Set.image_inter (H.home).injective] <;> rfl
  compatible := by
    intro i j hij s t hs ht
    have he : ((moved H R).T i).cell ∩ ((moved H R).T j).cell =
        H.home '' ((R.mesh.T i).cell ∩ (R.mesh.T j).cell) := by
      rw [Set.image_inter (H.home).injective] <;> rfl
    rw [moved_face,he] at hs ht
    obtain ⟨A,hA,hf⟩ := R.compatible i j hij s t
      ((H.home).injective.image_injective hs) ((H.home).injective.image_injective ht)
    exact ⟨A,hA,fun _ hx => congrArg (H.home) (hf hx)⟩
  boundaryFitted := by
    have he : H.home '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) :=
      ((H.home).image_frontier _).trans (congrArg frontier (H.image))
    intro y hy
    rw [← he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨i,s,hxi,hs⟩ := R.boundaryFitted x hx
    refine ⟨i,s,?_,?_⟩
    · rw [moved_face]
      exact mem_image_of_mem _ hxi
    · rw [moved_face,← he]
      exact image_mono hs
  chartBound i := cost P K * R.chartBound i
  chartBiLipschitz := by
    intro i
    obtain ⟨hl,hm⟩ := R.chartBiLipschitz i
    have hc := cost_pos P K
    refine ⟨mul_pos hc hl,?_⟩
    intro x hx y hy
    obtain ⟨ha,hb⟩ := hm x hx y hy
    obtain ⟨hu,hw⟩ := H.bounds ((R.mesh.T i).forward x) ((R.mesh.T i).forward y)
    constructor
    · rw [mul_comm (cost P K),← div_div]
      apply (div_le_iff₀ hc).mpr
      rw [mul_comm _ (cost P K)]
      exact ha.trans hw
    · rw [mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left hb hc.le)

def order (H : Reparam P h K) (R : FixedRealization Ω) (O : Order R.mesh) : Order (realization H R).mesh where
  rank := O.rank ∘ (H.home).symm
  permutation := O.permutation
  strictMono := by
    intro i a b hab
    change O.rank ((H.home).symm (H.home (FixedChart.physicalVertex R.mesh i (O.permutation i a)))) <
      O.rank ((H.home).symm (H.home (FixedChart.physicalVertex R.mesh i (O.permutation i b))))
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact O.strictMono i hab

theorem forward (i : Fin R.mesh.n) :
    ((H.realization R).mesh.T i).forward = H.home ∘ (R.mesh.T i).forward := rfl

theorem reference (i : Fin R.mesh.n) :
    ((H.realization R).mesh.T i).refCell = (R.mesh.T i).refCell := rfl

theorem basis (O : Order R.mesh) (i : Fin R.mesh.n) :
    orderedReferenceBasis (H.realization R).mesh (H.order R O) i =
      orderedReferenceBasis R.mesh O i := rfl

end RitzPk.Completion.Public.Annular.Reparam
