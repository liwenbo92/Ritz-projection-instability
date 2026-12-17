import RitzPk.PolyV5Pole
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

variable {ι : Type}

/-- A polygon in half-plane and vertex descriptions. Each side has a point on it,
and two distinct sides have at most one common vertex. -/
structure Polygon (Ω : TopologicalSpace.Opens V) (ι : Type) where
  n : ι → V
  p : ι → V
  unit : ∀ i, ‖n i‖ = 1
  inside : ∀ x, x ∈ Ω ↔ ∀ i, 0 < lin (n i) (p i) x
  verts : Finset V
  hull : closure (Ω : Set V) = convexHull ℝ (verts : Set V)
  side : ∀ i, p i ∈ closure (Ω : Set V)
  meet : ∀ i j, i ≠ j → ∀ a ∈ verts, ∀ b ∈ verts,
    lin (n i) (p i) a = 0 → lin (n j) (p j) a = 0 →
    lin (n i) (p i) b = 0 → lin (n j) (p j) b = 0 → a = b

namespace Polygon
variable (P : Polygon Ω ι)
def gap (i : ι) := lin (P.n i) (P.p i)

theorem compact (P : Polygon Ω ι) : IsCompact (closure (Ω : Set V)) := by
  rw [P.hull]
  exact P.verts.finite_toSet.isCompact_convexHull ℝ

theorem gap_nn (i : ι) (hx : x ∈ closure (Ω : Set V)) : 0 ≤ P.gap i x :=
  closure_minimal (s:=(Ω : Set V)) (t:={y | 0 ≤ P.gap i y})
    (fun y hy => ((P.inside y).mp hy i).le)
    (isClosed_le continuous_const (lin_smooth _ _).continuous) hx

theorem active (hx : x ∈ closure (Ω : Set V)) (ho : x ∉ Ω) : ∃ i, P.gap i x = 0 := by
  rw [P.inside] at ho
  push Not at ho
  obtain ⟨i,hi⟩ := ho
  exact ⟨i,le_antisymm hi (P.gap_nn i hx)⟩

theorem gap_affine (i : ι) {a b : ℝ} (hab : a+b = 1) (u v : V) :
    P.gap i (a • u + b • v) = a*P.gap i u + b*P.gap i v := by
  simp only [gap,lin,inner_sub_right,inner_add_right,real_inner_smul_right]
  linear_combination inner ℝ (P.n i) (P.p i) * hab

theorem corner (i j : ι) :
    ∃ p : V, P.gap i p = 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closure (Ω : Set V), i ≠ j → ‖x-p‖ ≤ C * (P.gap i x + P.gap j x) := by
  by_cases he : i = j
  · exact ⟨P.p i,by simp [gap,lin],0,le_rfl,fun _ _ hij => (hij he).elim⟩
  have hp : ∃ p : V, P.gap i p = 0 ∧
      ∀ v ∈ P.verts, P.gap i v = 0 → P.gap j v = 0 → v = p := by
    by_cases h : ∃ v ∈ P.verts, P.gap i v = 0 ∧ P.gap j v = 0
    · obtain ⟨v,hv,hi,hj⟩ := h
      exact ⟨v,hi,fun u hu ui uj => P.meet i j he u hu v hv ui uj hi hj⟩
    · exact ⟨P.p i,by simp [gap,lin],fun v hv hi hj => (h ⟨v,hv,hi,hj⟩).elim⟩
  obtain ⟨p,hp,hv⟩ := hp
  obtain ⟨M,hM⟩ := (P.verts.finite_toSet.image
    (fun v => ‖v-p‖ / (P.gap i v + P.gap j v))).bddAbove
  let C := max M 0
  refine ⟨p,hp,C,le_max_right _ _,?_⟩
  have vert : (P.verts : Set V) ⊆ {v | ‖v-p‖ ≤ C * (P.gap i v + P.gap j v)} := by
    intro v h
    have hK : v ∈ closure (Ω : Set V) := P.hull.symm ▸ subset_convexHull ℝ _ h
    have hi := P.gap_nn i hK
    have hj := P.gap_nn j hK
    change ‖v-p‖ ≤ _
    rcases (add_nonneg hi hj).eq_or_lt with hz|hz
    · have ei : P.gap i v = 0 := by linarith
      have ej : P.gap j v = 0 := by linarith
      rw [ei,ej,hv v h ei ej]
      simp
    · exact (div_le_iff₀ hz).mp ((hM (mem_image_of_mem _ h)).trans (le_max_left _ _))
  have hc : Convex ℝ {v | ‖v-p‖ ≤ C * (P.gap i v + P.gap j v)} := by
    intro u hu v hv a b ha hb hab
    simp only [mem_setOf_eq] at *
    have eq : a • u + b • v - p = a • (u-p) + b • (v-p) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    rw [P.gap_affine i hab,P.gap_affine j hab,eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    linear_combination a * hu + b * hv
  intro y hy _
  rw [P.hull] at hy
  exact convexHull_min vert hc hy

end Polygon

end RitzPk.PlanarV5.Regular
