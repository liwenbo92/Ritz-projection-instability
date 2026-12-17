import RitzPk.Completion.Public.LipschitzR65Cut
import RitzPk.Completion.Public.LipschitzR65ReparamMesh
import RitzPk.Completion.Public.LipschitzR65Selection
import RitzPk.Completion.Public.LipschitzR65Affine

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.Completion.Geometry FixedFlowHeight
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

def Samples (P : FixedFlowHeight Ω) (R : FixedRealization Ω) (h : E d → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : E d → ℝ, ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ t ∈ Icc a b,
    h p t = CompatibleNodal.interpolant R.mesh g (P.normalizedFlow P.height (p,t))

structure SegmentSupply (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (L : ℝ≥0) (K C : ℝ) : Prop where
  pos : 0 < C
  lip : (P.heightLip : ℝ) ≤ C
  get : ∀ {m : ℕ} (W : Cutting P Q m) (a b : ℕ) (U : ℕ → E d → ℝ),
    a < b → b ≤ 2^m →
    (∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ U a p ∧ U b p ≤ P.upper) →
    (∀ i, a ≤ i → i < b → SheetBounds P Q m L K (U i) (U (i+1))) →
    ∃ H : Band P (U a) (U b) (dyadicTime m a) (dyadicTime m b) C,
      Samples P W.R H.value (dyadicTime m a) (dyadicTime m b)

structure Joined (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (W : ∀ m : ℕ, 0 < m → Cutting P Q m)
    (m : ℕ) (hm : 0 < m) (h : E d → ℝ → ℝ) : Prop where
  body : Samples P (W m hm).R h 0 (1-heightScale m)
  layer : ∀ j : ℕ, Samples P (W (m+(j+1)) (by omega)).R h
    (1-heightScale (m+j)) (1-heightScale (m+(j+1)))
  profile : ∃ V : Profile P Q m, ∀ p r, V.time p r = h p (1-heightScale m*r)

end RitzPk.Completion.Public.Annular
