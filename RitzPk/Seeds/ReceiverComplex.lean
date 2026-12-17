import RitzPk.Seeds.ReceiverCoverage
import RitzMain.Geometry.SimplicialComplexFromBases
import Ritz71.Core.TriangleMetricBridge

/-! Construct the actual filled ten-cell receiver complex in the physical
Euclidean plane. No global receiver-to-band joining or child-boundary
matching is asserted here. The two cap cells are retained in this complex. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

def pairPlane : Point →ₗ[ℝ] E 2 where
  toFun p := WithLp.toLp 2 ![p.1,p.2]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl

@[simp] theorem pairPlane_zeroCoord (p : Point) : pairPlane p 0 = p.1 := rfl
@[simp] theorem pairPlane_oneCoord (p : Point) : pairPlane p 1 = p.2 := rfl

theorem pairPlane_injective : Function.Injective pairPlane := by
  intro p q h
  exact Prod.ext (congrArg (fun x : E 2 => x 0) h) (congrArg (fun x : E 2 => x 1) h)

theorem pairPlane_det (a b c : Point) :
    Ritz71.planarDet (pairPlane a) (pairPlane b) (pairPlane c) = orient a b c := by
  rfl

theorem orientationCode_nonzero : ∀ a b c : Fin 8, a≠b → b≠c → a≠c → orientationCode a b c≠0 := by decide

theorem thirdLabel : ∀ a b : Fin 8, ∃ c : Fin 8, b≠c ∧ a≠c := by decide

theorem receiverVertices_injective (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    Function.Injective (receiverVertices u η ζ) := by
  intro a b h
  by_contra hab
  obtain ⟨c,hbc,hac⟩:=thirdLabel a b
  have hs:=receiver_realizes_code u η ζ hsg a b c
  have hz : orient (receiverVertices u η ζ a) (receiverVertices u η ζ b) (receiverVertices u η ζ c)=0 := by
    rw [h]; simp [orient,det]
  exact orientationCode_nonzero a b c hab hbc hac ((realizesSign_zero_iff hs).mp hz)

theorem filledFaces_code_positive : ∀ i : Fin 10,
    orientationCode (filledReceiverFaces i 0) (filledReceiverFaces i 1) (filledReceiverFaces i 2)=1 := by decide

def euclideanReceiverVertex (u η ζ : ℝ) (a : Fin 8) : E 2 := pairPlane (receiverVertices u η ζ a)

def receiverBasis (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) (i : Fin 10) :
    AffineBasis (Fin 3) ℝ (E 2) := by
  let p := euclideanReceiverVertex u η ζ ∘ filledReceiverFaces i
  have hp : 0<Ritz71.planarDet (p 0) (p 1) (p 2) := by
    simp only [p,Function.comp_apply,euclideanReceiverVertex,pairPlane_det]
    exact realizesSign_pos (receiver_realizes_code u η ζ hsg _ _ _) (filledFaces_code_positive i)
  have hi:=Ritz71.affineIndependent_of_planarDet p hp.ne'
  exact ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem receiverBasis_range (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) (i : Fin 10) :
    range (receiverBasis u η ζ hsg i) =
      pairPlane '' (receiverVertices u η ζ '' (filledLabels i : Set (Fin 8))) := by
  change range (euclideanReceiverVertex u η ζ ∘ filledReceiverFaces i) = _
  ext x
  simp [euclideanReceiverVertex, filledLabels]

theorem receiverBasis_hull (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) (i : Fin 10) :
    convexHull ℝ (range (receiverBasis u η ζ hsg i)) =
      pairPlane '' labeledHull (receiverVertices u η ζ) (filledLabels i) := by
  rw [receiverBasis_range,labeledHull]
  exact (pairPlane.toAffineMap.image_convexHull _).symm

theorem receiverBasis_inter (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) (i j : Fin 10) :
    convexHull ℝ (range (receiverBasis u η ζ hsg i)) ∩ convexHull ℝ (range (receiverBasis u η ζ hsg j)) =
      convexHull ℝ (range (receiverBasis u η ζ hsg i) ∩ range (receiverBasis u η ζ hsg j)) := by
  have hI : ∀ i j : Fin 10,
      labeledHull (receiverVertices u η ζ) (filledLabels i) ∩ labeledHull (receiverVertices u η ζ) (filledLabels j) =
        labeledHull (receiverVertices u η ζ) (filledLabels i∩filledLabels j) := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · exact receiver_hulls_inter u η ζ hsg i j h
    · subst j; simp
    · simpa only [inter_comm,Finset.inter_comm] using receiver_hulls_inter u η ζ hsg j i h
  rw [receiverBasis_hull,receiverBasis_hull,← Set.image_inter pairPlane_injective,hI i j,
    receiverBasis_range,receiverBasis_range,← Set.image_inter pairPlane_injective,
    ← Set.image_inter (receiverVertices_injective u η ζ hsg),← Finset.coe_inter]
  exact pairPlane.toAffineMap.image_convexHull _

def receiverComplex (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    _root_.Geometry.SimplicialComplex ℝ (E 2) :=
  simplicialComplexFromBases (receiverBasis u η ζ hsg) (receiverBasis_inter u η ζ hsg)

theorem receiverComplex_finite (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    (receiverComplex u η ζ hsg).faces.Finite :=
  simplicialComplexFromBases_finite_faces _ _

theorem receiverComplex_space (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    (receiverComplex u η ζ hsg).space=pairPlane '' receiverOuterBody u η ζ := by
  rw [receiverComplex,simplicialComplexFromBases_space,← receiver_filled_cover u η ζ hsg]
  rw [Set.image_iUnion]
  exact iUnion_congr (receiverBasis_hull u η ζ hsg)

/-- Genuine finite Euclidean simplicial complex for each admissible
ordered receiver parameter selection, with the source's exact carrier. -/
theorem exists_receiverComplex (u : ℝ) (hu : 0<u) (hu' : u<1/8) :
    ∃ a>0, ∀ η,0<η → η<a → ∃ b>0, ∀ ζ,0<ζ → ζ<b →
      ∃ K : _root_.Geometry.SimplicialComplex ℝ (E 2), K.faces.Finite ∧
        K.space=pairPlane '' receiverOuterBody u η ζ := by
  obtain ⟨a,ha,hA⟩:=receiver_ordered_sign_parameters u hu hu'
  refine ⟨a,ha,?_⟩
  intro η he hea
  obtain ⟨b,hb,hB⟩:=hA η he hea
  refine ⟨b,hb,?_⟩
  intro ζ hz hzb
  have hs:=(hB ζ hz hzb).2
  exact ⟨receiverComplex u η ζ hs,receiverComplex_finite u η ζ hs,receiverComplex_space u η ζ hs⟩

end RitzPk.PlanarGeometry
