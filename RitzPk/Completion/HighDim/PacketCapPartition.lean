import RitzPk.Completion.HighDim.SmallCellCuts
import RitzPk.Completion.HighDim.PacketFrameRegularity
import RitzPk.Seeds.CompressionTriangulation

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.PolyhedralNeighborhoods
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

abbrev MouthPlaneIndex (p : ℕ) := (Fin p × Bool) ⊕ Fin 3

def mouthPlane (p : ℕ) : MouthPlaneIndex p → Ambient p →L[ℝ] ℝ
  | Sum.inl jb =>
      if jb.2 then
        (ContinuousLinearMap.proj jb.1.castSucc).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ)
      else -((ContinuousLinearMap.proj jb.1.castSucc).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ))
  | Sum.inr i =>
      ![-(ContinuousLinearMap.snd ℝ (Z p) ℝ),
        ContinuousLinearMap.snd ℝ (Z p) ℝ,
        -((ContinuousLinearMap.proj (Fin.last p)).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ))] i

def mouthLevel (p : ℕ) : MouthPlaneIndex p → ℝ
  | Sum.inl _ => 2
  | Sum.inr i => ![0,1,-2] i

/-- No upper bound in the last tangential coordinate is added to the
mouth; that would incorrectly fill back the missing outer mouth face. -/
theorem openMouth_eq_strict_planes (p : ℕ) :
    openMouth p={x | ∀ i, mouthPlane p i x < mouthLevel p i} := by
  ext x
  constructor
  · intro hx i
    rcases i with ⟨j,b⟩ | i
    · cases b
      · have hj := (abs_lt.mp (hx.2.2.1 j)).1
        change -x.1 j.castSucc < 2
        linarith
      · exact (abs_lt.mp (hx.2.2.1 j)).2
    · fin_cases i
      · change -x.2 < 0
        linarith [hx.1]
      · exact hx.2.1
      · change -x.1 (Fin.last p) < -2
        linarith [hx.2.2.2]
  · intro hx
    have h0 := hx (Sum.inr 0)
    have h1 := hx (Sum.inr 1)
    have h2 := hx (Sum.inr 2)
    change -x.2 < 0 at h0
    change x.2 < 1 at h1
    change -x.1 (Fin.last p) < -2 at h2
    refine ⟨by linarith,h1,?_,by linarith⟩
    intro j
    have hl := hx (Sum.inl (j,false))
    have hu := hx (Sum.inl (j,true))
    change -x.1 j.castSucc < 2 at hl
    change x.1 j.castSucc < 2 at hu
    exact abs_lt.mpr ⟨by linarith,hu⟩

/-- Literal vertices of the actual outer envelope.  This lemma is used
only to start the clipping construction; the cap carrier below still
removes the open mouth. -/
theorem outerClosedBox_finite_vertex_hull {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=outerClosedBox p M := by
  have hwidth : ∀ j, -parentWidth p M j ≤ parentWidth p M j := by
    intro j
    have h := halfWidth_ge_four p (M : ℝ)
      (scale_small_of_large hp hlarge).2.2 j
    change 4 ≤ parentWidth p M j at h
    linarith
  refine ⟨productBoxCorners (fun j => -parentWidth p M j)
    (parentWidth p M) (-2) 2,?_⟩
  rw [convexHull_productBoxCorners _ _ _ _ hwidth (by norm_num)]
  ext x
  simp only [outerClosedBox,rootBox,Set.mem_prod,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,abs_le,add_zero]

def notchedCapCells (p M : ℕ) : Set (Set (Ambient p)) :=
  exteriorSignArrangement (outerClosedBox p M) (mouthPlane p) (mouthLevel p)

theorem notchedCapCells_finite (p M : ℕ) : (notchedCapCells p M).Finite :=
  finite_exteriorSignArrangement _ _ _

theorem notchedCapCells_nonempty (p M : ℕ) {F : Set (Ambient p)}
    (hF : F ∈ notchedCapCells p M) : F.Nonempty := hF.1

theorem notchedCapCells_finite_vertex_hull {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) {F : Set (Ambient p)}
    (hF : F ∈ notchedCapCells p M) :
    ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=F :=
  by
    obtain ⟨_, σ, _, rfl⟩ := hF
    exact hyperplaneSignCell_finite_vertex_hull (P := outerClosedBox p M)
      (outerClosedBox_finite_vertex_hull hp hlarge) (mouthPlane p) (mouthLevel p) σ

theorem notchedCapCells_inter_isExposed (p M : ℕ) {F G : Set (Ambient p)}
    (hF : F ∈ notchedCapCells p M) (hG : G ∈ notchedCapCells p M) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) :=
  finiteHyperplaneArrangement_inter_isExposed _ _ _
    (exteriorSignArrangement_subset _ _ _ hF)
    (exteriorSignArrangement_subset _ _ _ hG)

theorem sUnion_notchedCapCells {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    ⋃₀ notchedCapCells p M=closure (rootOpen p M) := by
  rw [notchedCapCells,sUnion_exteriorSignArrangement,
    ← openMouth_eq_strict_planes,closure_rootOpen_eq hp hlarge]

def compressionTentExpression (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) : Expr (Ambient p) :=
  (ambientRadiusExpr p M A a₀ r₀).tent (sCoord p)

/-- One expression's finite comparison list resolves all compression
parameters simultaneously.  In particular no h-dependent remeshing is
hidden in the affine formula. -/
theorem compression_affine_of_uniform_comparisons
    (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) (S : Set (Ambient p))
    (hsign : ∀ q ∈ (compressionTentExpression p M A a₀ r₀).tests,
      UniformComparison S q) (h : ℝ) :
    ∃ g : Ambient p →ᵃ[ℝ] Ambient p, ∀ x ∈ S,
      (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x := by
  obtain ⟨a,_ha,hpiece⟩ := exists_piece_on (compressionTentExpression p M A a₀ r₀) S hsign
  let l : Form (Ambient p) := ⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩
  let b := l.plus (a.scale (-(1-h)))
  refine ⟨compressionPiece p b,?_⟩
  intro x hx
  have he := hpiece x hx
  dsimp [compressionTentExpression] at he
  rw [Expr.tent_eval,ambientRadiusExpr_eval,sCoord_eval] at he
  rw [compressionPiece_apply]
  refine Prod.ext rfl ?_
  rw [ScaleCompression.phi,he]
  change x.2-(1-h)*a.eval x=(l.plus (a.scale (-(1-h)))).eval x
  rw [Form.plus_eval,Form.scale_eval]
  rw [show l.eval x = x.2 by change x.2 + 0 = x.2; exact add_zero _]
  ring

theorem notched_cap_compression_triangulation {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=closure (rootOpen p M) ∧ B.faces.Finite ∧
      (∀ F ∈ notchedCapCells p M, (restrictComplex B F).space=F) ∧
      (∀ s ∈ B.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
        ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
          (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
      (∀ s ∈ B.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
      (∀ s ∈ B.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) := by
  obtain ⟨B,hspace,hfinite,_hsub,hcell,hsign,hsmall⟩ :=
    source_triangulation_arbitrarily_small (notchedCapCells p M)
      (notchedCapCells_finite p M) (fun _ hF => hF.1)
      (fun _ hF => notchedCapCells_finite_vertex_hull hp hlarge hF)
      (fun _ hF _ hG => notchedCapCells_inter_isExposed p M hF hG)
      ((compressionTentExpression p M A a₀ r₀).tests ∪ extra) hε
  refine ⟨B,hspace.trans (sUnion_notchedCapCells hp hlarge),hfinite,hcell,?_,?_,hsmall⟩
  · intro s hs h
    exact compression_affine_of_uniform_comparisons p M A a₀ r₀ _
      (fun q hq => hsign s hs q (Finset.mem_union_left _ hq)) h
  · intro s hs q hq
    exact hsign s hs q (Finset.mem_union_right _ hq)

end RitzPk.PacketPacking
