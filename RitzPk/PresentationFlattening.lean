import RitzPk.PresentationGrid
import RitzPk.PresentationBranch
import RitzPk.PresentationLabels
import RitzPk.LabelExtension
import RitzMain.Realization.HostPerturbationGeometry

/-!
# Flattening without an initial volume realization

Choose the ambient Lipschitz bound for the inverse labels before selecting
the grid. The perturbation then costs at most one half, uniformly off
the boundary as well. Pulling back the open set fixes the occupied side.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions RitzMain.Geometry

variable {q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem affine_extension (N : ℕ) : AffineExtension N := by
  obtain ⟨_,_,he⟩ := LabelExtension.extend N
  intro S f L hp hL
  obtain ⟨a,ha,_⟩ := he S f L hp hL
  exact ⟨a,ha⟩

theorem absorb {G P : E N → E d} {S : Set (E N)} {M ε : ℝ≥0}
    (hlo : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ M * dist (G x) (G y))
    (herr : LipschitzOnWith ε (G - P) S) (he : ε*M ≤ 1/2) :
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ((2 * M : ℝ≥0) : ℝ) * dist (P x) (P y) := by
  intro x hx y hy
  have hsum : dist (G x) (G y) ≤ dist ((G-P) x) ((G-P) y) + dist (P x) (P y) := by
    simpa only [Pi.sub_apply,sub_add_cancel] using
      (dist_add_add_le (G x - P x) (P x) (G y - P y) (P y))
  have h1 := (hlo x hx y hy).trans (mul_le_mul_of_nonneg_left
    (hsum.trans (add_le_add_left (herr.dist_le_mul x hx y hy) _)) (NNReal.coe_nonneg _))
  have h2 : (ε:ℝ) * M ≤ 1/2 := by exact_mod_cast he
  push_cast
  nlinarith only [h1,mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := x) (y := y))]

theorem tolerance (M V : ℝ≥0) : ∃ ε : ℝ≥0, 0 < ε ∧ ε*M ≤ 1/2 ∧ ε*V ≤ 1/2 := by
  let D := 1 + M + V
  have hD : 0 < D := by unfold D; positivity
  let ε := (1/2 : ℝ≥0)/D
  have he : ε*D = 1/2 := div_mul_cancel₀ _ hD.ne'
  have aux : ∀ z : ℝ≥0, z ≤ D → ε*z ≤ 1/2 :=
    fun _ h => (mul_le_mul_of_nonneg_left h zero_le).trans_eq he
  exact ⟨ε,by unfold ε; positivity,aux M
    ((le_add_self).trans le_self_add),aux V le_add_self⟩

namespace Data
variable (B : Data Ω q N)

include B in
theorem labels_pos (hd : 0 < d) : 0 < N := by
  obtain ⟨y,hy⟩ := bounded_open_frontier_nonempty hd Ω B.bounded B.nonempty
  rw [← B.image] at hy
  obtain ⟨x,hx,_⟩ := hy
  obtain ⟨σ,hσ,_⟩ := mem_iUnion₂.mp hx
  simpa only [Fintype.card_fin,B.size σ hσ] using (hd.trans_le
    ((B.size σ hσ).symm.le.trans (Finset.card_le_univ σ)))

include B in
theorem regular : (Ω : Set (E d)) = interior (closure (Ω : Set (E d))) := by
  symm
  apply regular_open_of_boundaryGraphs Ω.isOpen
  intro z hz
  exact ⟨(B.oneSided z hz).choose⟩

structure Flattening where
  G : E N → E d
  smooth : ContDiff ℝ 1 G
  trace : EqOn G B.β (carrier B.facets)
  P : Family N d
  L : Family d N
  Q : Family d d
  left : LeftInvOn (val L) (val P) (carrier B.facets)
  comp : val Q = val P ∘ val L
  tests : Tests d
  sign : TestsFor L Q tests
  branch : ∀ S, (∀ t ∈ tests, UniformComparison S t) →
    ∃ a : E N →ᵃ[ℝ] E d, EqOn (val P) a (val L '' S)
  F : E d ≃ₜ E d
  eq : ∀ x, F x = x + (G (val L x) - val Q x)
  lip : LipschitzWith (1 + 1/2) F
  inv : LipschitzWith 2 F.symm

theorem flatten (hd : 0 < d) (hq : 1 ≤ q) : Nonempty B.Flattening := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero N := ⟨(B.labels_pos hd).ne'⟩
  obtain ⟨G,hG,hβ⟩ := B.smooth_trace hq
  obtain ⟨M,_,hM⟩ := B.inverse_bound
  obtain ⟨C,_,hC⟩ := LabelExtension.extend_unit d
  let V := N * (C * (2*M))
  obtain ⟨ε,hε,heM,heV⟩ := tolerance M V
  obtain ⟨P,hP⟩ := vector_approx hd (affine_extension N) G hG ε hε
  have hlow : ∀ x ∈ carrier B.facets, ∀ y ∈ carrier B.facets, dist x y ≤ M * dist (G x) (G y) := by
    intro x hx y hy
    rw [hβ hx,hβ hy]
    exact hM x hx y hy
  obtain ⟨L,hL,hV,hu⟩ := inverse_labels (C := C) hC
    (absorb hlow (hP.mono (carrier_cube B.facets)) heM)
  obtain ⟨Q,hQ⟩ := family_comp L P
  obtain ⟨T,hT,hbr⟩ := branch_tests L P Q
  have hdisp : LipschitzWith (ε * V) ((G - val P) ∘ val L) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_mul,mul_assoc]
    exact (hP.dist_le_mul _ (hu x) _ (hu y)).trans
      (mul_le_mul_of_nonneg_left (hV.dist_le_mul x y) (NNReal.coe_nonneg _))
  obtain ⟨F,hF,hfw,hbw⟩ := Collar.exists_halfLipschitz_ambientHomeomorph (hdisp.weaken heV)
  refine ⟨G,hG,hβ,P,L,Q,hL,hQ,T,hT,hbr,F,?_,hfw,hbw⟩
  intro x
  rw [hQ]
  exact hF x

end Data

end RitzPk.Presentation
