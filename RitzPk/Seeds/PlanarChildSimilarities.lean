import RitzPk.Seeds.PlanarOpenGeometry
import RitzPk.Geometry.PhysicalMeshJoin

/-! Euclidean similarities of the two actual child polygons. This is
not an affine distortion of the energy; the receiver rotation preserves
the genuine Euclidean norm. The cap bodies are images of the same
nonconvex two-triangle parent. Boundary matching, strict clearance and
collar construction are still separate. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev
open scoped Classical BigOperators

def receiverRotationLinear : E 2 ≃ₗ[ℝ] E 2 where
  toFun x := pairPlane ((-x 0-x 1)/Real.sqrt 2,(x 0-x 1)/Real.sqrt 2)
  invFun x := pairPlane ((-x 0+x 1)/Real.sqrt 2,(-x 0-x 1)/Real.sqrt 2)
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' a x := by ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2≠0 := by positivity
    ext j; fin_cases j <;> simp <;> field_simp [hn] <;> rw [hs] <;> ring
  right_inv x := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2≠0 := by positivity
    ext j; fin_cases j <;> simp <;> field_simp [hn] <;> rw [hs] <;> ring

@[simp] theorem receiverRotationLinear_zero (x : E 2) :
    receiverRotationLinear x 0=(-x 0-x 1)/Real.sqrt 2 := rfl
@[simp] theorem receiverRotationLinear_one (x : E 2) :
    receiverRotationLinear x 1=(x 0-x 1)/Real.sqrt 2 := rfl

def receiverRotation : E 2 ≃ₗᵢ[ℝ] E 2 where
  toLinearEquiv := receiverRotationLinear
  norm_map' x := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2≠0 := by positivity
    have h : ‖receiverRotationLinear x‖^2=‖x‖^2 := by
      rw [Ritz71.norm_sq_coords,Ritz71.norm_sq_coords,receiverRotationLinear_zero,receiverRotationLinear_one]
      field_simp [hn]
      rw [hs]; ring
    nlinarith [norm_nonneg x,norm_nonneg (receiverRotationLinear x)]

@[simp] theorem receiverRotation_zero (x : E 2) : receiverRotation x 0=(-x 0-x 1)/Real.sqrt 2 := rfl
@[simp] theorem receiverRotation_one (x : E 2) : receiverRotation x 1=(x 0-x 1)/Real.sqrt 2 := rfl

variable (α u η ζ ε : ℝ)
variable (hr : 0<ratioCentral ε ∧ 0<ratioReceiver α u η ζ ε ∧
    ratioCentral ε+ratioReceiver α u η ζ ε<1)

def centralSimilarity : ChildSimilarity 2 :=
  ⟨ratioCentral ε,hr.1,by linarith [hr.2.1,hr.2.2],LinearIsometryEquiv.refl ℝ (E 2),
    ε • pairPlane (center α u η)⟩

def receiverSimilarity : ChildSimilarity 2 :=
  ⟨ratioReceiver α u η ζ ε,hr.2.1,by linarith [hr.1,hr.2.2],receiverRotation,
    pairPlane (placement α u η ε ((1-ζ) • (11*η/4,-η/4)+ζ • receiverCentroid u η))⟩

def planarChild (i : Fin 2) : ChildSimilarity 2 :=
  if i=0 then centralSimilarity α u η ζ ε hr else receiverSimilarity α u η ζ ε hr

@[simp] theorem planarChild_zero : planarChild α u η ζ ε hr 0=centralSimilarity α u η ζ ε hr := by simp [planarChild]
@[simp] theorem planarChild_one : planarChild α u η ζ ε hr 1=receiverSimilarity α u η ζ ε hr := by simp [planarChild]

/-- The translation plus true rotation realizes exactly the literal
receiver coordinates in the inherited geometry. -/
theorem centralSimilarity_vertex (i : Fin 4) :
    (centralSimilarity α u η ζ ε hr).apply (pairPlane (parent u i))=pairPlane (centralChild α u η ε i) := by
  simp [centralSimilarity,ChildSimilarity.apply,ratioCentral,centralChild,map_add,map_smul,map_sub]
  module

theorem receiverSimilarity_vertex (i : Fin 4) :
    (receiverSimilarity α u η ζ ε hr).apply (pairPlane (parent u i))=
      pairPlane (placement α u η ε (receiverChild u η ζ i)) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2≠0 := by positivity
  ext j; fin_cases j <;>
    simp [receiverSimilarity,ChildSimilarity.apply,ratioReceiver,placement,receiverJ,receiverChild,receiverUnshrunk] <;>
    field_simp [hn] <;> rw [hs] <;> ring

/-- Map the entire two-triangle parent, not its convex hull. -/
theorem planarChild_closed_images (hsg : FullSigns α u η ζ ε) :
    ∀ i : Fin 2, (planarChild α u η ζ ε hr i).apply '' (pairPlane '' parentBody u)=
      basisUnion (childCapBasis α u η ζ ε hsg i) := by
  have hp (A : Set Point) : pairPlane '' convexHull ℝ A = convexHull ℝ (pairPlane '' A) :=
    pairPlane.toAffineMap.image_convexHull _
  have hF (F : ChildSimilarity 2) (A : Set (E 2)) :
      F.apply '' convexHull ℝ A = convexHull ℝ (F.apply '' A) :=
    F.affineMap.image_convexHull _
  have htriangle (F : ChildSimilarity 2) (a b c : Point) :
      F.apply '' (pairPlane '' triangle a b c)=
        convexHull ℝ ({F.apply (pairPlane a),F.apply (pairPlane b),F.apply (pairPlane c)} : Set (E 2)) := by
    unfold triangle
    rw [hp,hF]
    congr 1
    simp [Set.image_insert_eq,Set.image_singleton]
  rw [Fin.forall_fin_two]
  constructor
  · rw [planarChild_zero,(childCapBasis_cover α u η ζ ε hsg).1]
    simp only [parentBody,centralCapBody,Set.image_union,htriangle,centralSimilarity_vertex]
    simp [triangle,hp,Set.image_insert_eq,Set.image_singleton]
  · rw [planarChild_one,(childCapBasis_cover α u η ζ ε hsg).2]
    simp only [parentBody,placedReceiverCapBody,Set.image_union,htriangle,receiverSimilarity_vertex]
    simp [triangle,hp,Set.image_insert_eq,Set.image_singleton]

/-- The actual child images for the open parent are obtained by the
homeomorphism interior theorem, not by replacing a supplied open set. -/
theorem planarChild_open_images (hsg : FullSigns α u η ζ ε)
    (hcov : parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε)
    (i : Fin 2) :
    (planarChild α u η ζ ε hr i).apply '' (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2))=
      (basisUnionOpen (childCapBasis α u η ζ ε hsg i) : Set (E 2)) := by
  change (planarChild α u η ζ ε hr i).apply '' interior (basisUnion (fullFilledBasis α u η ζ ε hsg)) = _
  have hi (F : ChildSimilarity 2) (S : Set (E 2)) :
      F.apply '' interior S = interior (F.apply '' S) := F.homeomorph.image_interior S
  rw [filledBasis_actual_parent α u η ζ ε hsg hcov,hi,
    planarChild_closed_images α u η ζ ε hr hsg i]
  rfl

/-- Exact removal of the closed similarity children in the constructed
open parent. Still no claim of the separate strict-clearance condition. -/
theorem planarChild_frame_eq (hsg : FullSigns α u η ζ ε)
    (hcov : parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε) :
    (basisUnionOpen (frameBasis α u η ζ ε hsg) : Set (E 2)) =
      (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2)) \
        (⋃ i : Fin 2,(planarChild α u η ζ ε hr i).apply ''
          closure (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2))) := by
  rw [actualPlanarFrame_open_eq α u η ζ ε hsg]
  have hp : closure (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2)) = pairPlane '' parentBody u :=
    (basisUnion_regular _).trans (filledBasis_actual_parent α u η ζ ε hsg hcov)
  rw [hp,iUnion_fin_two,planarChild_closed_images α u η ζ ε hr hsg 0,
    planarChild_closed_images α u η ζ ε hr hsg 1]

/-- The derivative gate follows before selecting depth, from the
literal two ratios and bounded coefficients. This is not an expanding
transfer assertion. -/
theorem planarChild_derivativeGate (β : Fin 2→ℝ) (hb : ∀ i, |β i|≤1) :
    (∑ i : Fin 2,(planarChild α u η ζ ε hr i).ratio^(2-2:ℕ) * |β i| * (planarChild α u η ζ ε hr i).ratio)≤1 := by
  simp only [Nat.sub_self,pow_zero,one_mul,Fin.sum_univ_two,planarChild_zero,planarChild_one,centralSimilarity,receiverSimilarity]
  have h0 := mul_le_mul_of_nonneg_right (hb 0) hr.1.le
  have h1 := mul_le_mul_of_nonneg_right (hb 1) hr.2.1.le
  linarith [hr.2.2]

end RitzPk.PlanarGeometry
