import RitzPk.Completion.Planar.ReceiverInterpolation
import RitzPk.Geometry.PhysicalSimilarity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {alpha : ℝ} {q p : Parameters}

def receiverReferenceSimilarity (q p : Parameters)
    (hq : 0 < q.epsilon) (hp : 0 < p.epsilon) (he : p.epsilon < q.epsilon) :
    ChildSimilarity 2 where
  ratio := p.epsilon/q.epsilon
  ratioPos := div_pos hp hq
  ratioLtOne := (div_lt_one hq).mpr he
  rotation := LinearIsometryEquiv.refl ℝ (E 2)
  translation := (1-p.epsilon/q.epsilon) • ofPoint (parent q.u 2)

theorem receiverReferenceSimilarity_apply (hq : 0 < q.epsilon)
    (hp : 0 < p.epsilon) (he : p.epsilon < q.epsilon) (z : E 2) :
    (receiverReferenceSimilarity q p hq hp he).apply z=
      (1-p.epsilon/q.epsilon) • ofPoint (parent q.u 2)+(p.epsilon/q.epsilon) • z := rfl

/-- Exact full-basis vertex identity for all eight physical receiver
cells. The tuple equality is only in the already frozen u,eta,zeta. -/
theorem receiverReferenceSimilarity_basis (hq : 0 < q.epsilon)
    (hp : 0 < p.epsilon) (he : p.epsilon < q.epsilon)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i : Fin 8) (a : Fin 3) :
    (receiverReferenceSimilarity q p hq hp he).apply
      (fullFilledBasis alpha q.u q.eta q.zeta q.epsilon hqsg
        (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)) a)=
    fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hpsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)) a := by
  have hv (r : Parameters) (hs : FullSigns alpha r.u r.eta r.zeta r.epsilon) :
      fullFilledBasis alpha r.u r.eta r.zeta r.epsilon hs
        (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)) a =
      pairPlane (placement alpha r.u r.eta r.epsilon
        (receiverVertices r.u r.eta r.zeta (receiverFaces i a))) := by
    obtain ⟨h0,h1,h2,h3⟩ := receiver_placement_vertices alpha r.u r.eta r.epsilon
    fin_cases i <;> fin_cases a <;> first
      | rfl
      | exact congrArg pairPlane h0.symm
      | exact congrArg pairPlane h1.symm
      | exact congrArg pairPlane h2.symm
      | exact congrArg pairPlane h3.symm
  rw [hv q hqsg, hv p hpsg, receiverReferenceSimilarity_apply,hu,heta,hzeta]
  have hbase : ofPoint (parent q.u 2) = pairPlane (parent q.u 2) := rfl
  rw [hbase, ← map_smul, ← map_smul, ← map_add]
  apply congrArg pairPlane
  apply Prod.ext <;>
    simp only [placement,centralChild,point_smul_fst,point_smul_snd,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    field_simp [hq.ne'] <;> ring

theorem receiverReferenceBasis_hull
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) (i : Fin 8) :
    convexHull ℝ (range (fullFilledBasis alpha q.u q.eta q.zeta q.epsilon hqsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))))=
        frameTriangle alpha q (receiverFrameIndex i) := by
  rw [← receiverInterpolationIndex_frame_hull hqsg]
  symm
  exact basisTopIndex_hull
    (fullFilledBasis alpha q.u q.eta q.zeta q.epsilon hqsg)
    (fullFilledBasis_inter alpha q.u q.eta q.zeta q.epsilon hqsg)
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))

/-- Each source receiver triangle, including its full closed boundary,
is exactly the similarity image of the fixed reference triangle. -/
theorem receiverReferenceSimilarity_cellImage (hq : 0 < q.epsilon)
    (hp : 0 < p.epsilon) (he : p.epsilon < q.epsilon)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 8) :
    (receiverReferenceSimilarity q p hq hp he).apply ''
      frameTriangle alpha q (receiverFrameIndex i)=
        frameTriangle alpha p (receiverFrameIndex i) := by
  let F := receiverReferenceSimilarity q p hq hp he
  let bq := fullFilledBasis alpha q.u q.eta q.zeta q.epsilon hqsg
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))
  let bp := fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hpsg
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))
  have hv : ∀ a, F.apply (bq a)=bp a :=
    receiverReferenceSimilarity_basis hq hp he hu heta hzeta hqsg hpsg i
  have hr : F.apply '' range bq=range bp := by
    ext z
    constructor
    · rintro ⟨y,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(hv a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨bq a,mem_range_self a,hv a⟩
  calc
    _ = F.apply '' convexHull ℝ (range bq) := by
      rw [receiverReferenceBasis_hull hqsg]
    _ = convexHull ℝ (F.apply '' range bq) := F.affineMap.image_convexHull _
    _ = convexHull ℝ (range bp) := congrArg (convexHull ℝ) hr
    _ = _ := receiverReferenceBasis_hull hpsg i

end RitzPk.Completion.Planar
