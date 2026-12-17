import RitzPk.InnerV9Closed
import RitzPk.InnerV9Taylor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Inner
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}
def box (X : Base D) {M : BoundaryFittedMesh O} (U : Steps.Tile M m) :=
  U.cell (depth X) ×ˢ Icc (-(X.B.T/2)) (X.B.T/2)
def pair (V : Stage R 1) (Z : Height X K) (w : E (n+1) × ℝ) : Space n := (w,scalar V Z w)

theorem outer (hp : Pieces V M₀ m) :
    ∃ L : ℝ, 0 < L ∧ ∀ U : Steps.Tile M₀ m,
      Convex ℝ (box X U) ∧ ∃ G : Space n → Elt n,
      (∀ t ∈ box X U, DifferentiableAt ℝ G t) ∧
      (∀ a ∈ box X U, ∀ b ∈ box X U, dist (fderiv ℝ G a) (fderiv ℝ G b) ≤ L * dist a b) ∧
      ∀ (K : ℝ≥0) (Z : Height X K), ∀ w ∈ U.cell (depth X),
        pair V Z w ∈ box X U ∧ J.prismMap Z w = G (pair V Z w) := by
  choose F H h using hp
  let G (U : Steps.Tile M₀ m) := fun t : Space n => F U t.1 + t.2 • H U t.1
  have hc (U : Steps.Tile M₀ m) : Convex ℝ (box X U) ∧ IsCompact (box X U) := by
    obtain ⟨v,_,_,_,he⟩ := U.simplex (positive X)
    unfold box; rw [he]
    exact ⟨(convex_convexHull ℝ _).prod (convex_Icc _ _),
      ((finite_range v).isCompact_convexHull ℝ).prod isCompact_Icc⟩
  have hg (U : Steps.Tile M₀ m) (t) (ht : t ∈ box X U) : ContDiffAt ℝ 2 (G U) t := by
    obtain ⟨hf,hh,_⟩ := h U t.1 ht.1
    exact (hf.comp t contDiff_fst.contDiffAt).add
      (contDiff_snd.contDiffAt.smul (hh.comp t contDiff_fst.contDiffAt))
  have hb (U) : ContDiffOn ℝ 1 (fderiv ℝ (G U)) (box X U) :=
    fun t ht => ((hg U t ht).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  choose c hl using fun U => (hb U).exists_lipschitzOnWith one_ne_zero (hc U).1 (hc U).2
  letI : Finite (Steps.Tile M₀ m) := Steps.Tile.finite
  obtain ⟨C,hC⟩ := (finite_range (fun U => (c U : ℝ))).bddAbove
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro U
  refine ⟨(hc U).1,G U,fun t ht => (hg U t ht).differentiableAt (by norm_num),?_,?_⟩
  · intro a ha b hb
    exact ((hl U).dist_le_mul a ha b hb).trans (mul_le_mul_of_nonneg_right
      ((hC (mem_range_self U)).trans (le_max_right _ _)) dist_nonneg)
  intro K Z w hw
  have hh := U.contains (positive X) hw
  have hz := Join.base_label (Y:=V) hh.1
  have ht : |w.2| ≤ X.B.T := by
    have hs : w.2 ∈ Icc (-(X.B.T/2)) 0 := hh.2
    rw [abs_le]; constructor <;> linarith only [hs.1,hs.2,X.B.time_pos]
  refine ⟨⟨hw,abs_le.mp (Z.small _ hz).1⟩,?_⟩
  change J.prismMap Z w = F U w + scalar V Z w • H U w
  rw [← (h U w hw).2.2,Join.prismMap,J.prism Z hz ht]
  simp only [frozen,coef,scalar,RoughGauge.ray,Height.v,vertical,add_smul,mul_smul]
  rw [smul_comm (X.W.χ w.2)]
  abel

end Inner
end RitzPk.FitV9.Tube.Fold
end
