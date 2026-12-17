import RitzPk.Completion.Geometry.HeightApproximationData
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem heightDistance_nonneg (K : Set (E d)) (f g : E d → ℝ) :
    0 ≤ heightDistance K f g := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact abs_nonneg _

theorem heightDistance_le_of_error {K : Set (E d)} {f g : E d → ℝ}
    {e : ℝ} (he : 0 ≤ e) (h : HeightError K f g e) :
    heightDistance K f g ≤ e := by
  apply Real.sSup_le
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · exact he

theorem heightDistance_values_bddAbove {K : Set (E d)} (hK : IsCompact K)
    {f g : E d → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    BddAbove ((fun x => |f x-g x|) '' K) :=
  hK.bddAbove_image (hf.sub hg).abs

theorem heightError_of_heightDistance {K : Set (E d)} (hK : IsCompact K)
    {f g : E d → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    HeightError K f g (heightDistance K f g) := by
  intro x hx
  exact le_csSup (heightDistance_values_bddAbove hK hf hg) ⟨x, hx, rfl⟩

theorem heightDistance_comm (K : Set (E d)) (f g : E d → ℝ) :
    heightDistance K f g = heightDistance K g f := by
  have h : (fun x => |f x-g x|) = (fun x => |g x-f x|) :=
    funext (fun x => abs_sub_comm _ _)
  unfold heightDistance
  rw [h]

theorem heightDistance_triangle {K : Set (E d)} (hK : IsCompact K)
    {f g h : E d → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hh : ContinuousOn h K) :
    heightDistance K f h ≤ heightDistance K f g + heightDistance K g h := by
  apply heightDistance_le_of_error
    (add_nonneg (heightDistance_nonneg _ _ _) (heightDistance_nonneg _ _ _))
  intro x hx
  calc
    |f x-h x| = |(f x-g x)+(g x-h x)| := by congr 1 <;> ring
    _ ≤ |f x-g x|+|g x-h x| := abs_add_le _ _
    _ ≤ heightDistance K f g+heightDistance K g h :=
      add_le_add (heightError_of_heightDistance hK hf hg x hx)
        (heightError_of_heightDistance hK hg hh x hx)

namespace SurfaceP1Hierarchy
variable (Q : SurfaceP1Hierarchy D)

theorem frontier_isCompact (hD : Bornology.IsBounded (D : Set (E d))) :
    IsCompact (frontier (D : Set (E d))) :=
  hD.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem interpolationError_nonneg (b : E d → ℝ) (m : ℕ) :
    0 ≤ Q.interpolationError b m := heightDistance_nonneg _ _ _

theorem surplus_nonneg (b : E d → ℝ) (m : ℕ) :
    0 ≤ Q.surplus b m := heightDistance_nonneg _ _ _

theorem interpolationError_controls (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) (m : ℕ) :
    HeightError (frontier (D : Set (E d))) b (Q.nodal m b)
      (Q.interpolationError b m) :=
  heightError_of_heightDistance (frontier_isCompact hD) hb (Q.affine m b).1

theorem bestError_candidates_nonempty (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) (m : ℕ) :
    {e : ℝ | 0 ≤ e ∧ ∃ v : E d → ℝ, BoundaryP1On (Q.mesh m) v ∧
      HeightError (frontier (D : Set (E d))) b v e}.Nonempty :=
  ⟨Q.interpolationError b m, Q.interpolationError_nonneg b m,
    Q.nodal m b, Q.affine m b, Q.interpolationError_controls hD b hb m⟩

theorem bestError_candidates_bddBelow (b : E d → ℝ) (m : ℕ) :
    BddBelow {e : ℝ | 0 ≤ e ∧ ∃ v : E d → ℝ, BoundaryP1On (Q.mesh m) v ∧
      HeightError (frontier (D : Set (E d))) b v e} :=
  ⟨0, fun _ h => h.1⟩

/-- Barycentric contraction and reproduction give the factor two before
taking the actual infimum. No minimizing trace is selected. The original
domain/nonempty/dimension hypotheses remain in the public source header. -/
theorem best_error_comparison (hD : Bornology.IsBounded (D : Set (E d)))
    (hne : (D : Set (E d)).Nonempty) (hd : 0 < d)
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) :
    ∀ m, 0 ≤ Q.bestError b m ∧ Q.bestError b m ≤ Q.interpolationError b m ∧
      Q.interpolationError b m ≤ 2*Q.bestError b m := by
  intro m
  have hneE := Q.bestError_candidates_nonempty hD b hb m
  have hbelow := Q.bestError_candidates_bddBelow b m
  have hnonneg : 0 ≤ Q.bestError b m :=
    le_csInf hneE (fun _ h => h.1)
  have hupper : Q.bestError b m ≤ Q.interpolationError b m :=
    csInf_le hbelow ⟨Q.interpolationError_nonneg b m, Q.nodal m b,
      Q.affine m b, Q.interpolationError_controls hD b hb m⟩
  have hhalf : Q.interpolationError b m / 2 ≤ Q.bestError b m := by
    apply le_csInf hneE
    rintro e ⟨he, v, hv, herror⟩
    have hE : Q.interpolationError b m ≤ 2*e :=
      heightDistance_le_of_error (by positivity)
        (Q.interpolation_error_of_candidate m b v hv e he herror)
    linarith
  exact ⟨hnonneg, hupper, by linarith⟩

/-- Nested full trace spaces make the literal best-error sequence
nonincreasing. This fact does not compare it with an arbitrary surplus tail. -/
theorem bestError_antitone (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) :
    Antitone (Q.bestError b) := by
  apply antitone_nat_of_succ_le
  intro m
  apply le_csInf (Q.bestError_candidates_nonempty hD b hb m)
  rintro e ⟨he, v, hv, herr⟩
  exact csInf_le (Q.bestError_candidates_bddBelow b (m+1))
    ⟨he, v, Q.nested m v hv, herr⟩

theorem interpolationError_tendsto_zero
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) :
    Tendsto (Q.interpolationError b) atTop (𝓝 0) := Q.converges b hb

theorem surplus_le_errors (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) (m : ℕ) :
    Q.surplus b m ≤ Q.interpolationError b m+Q.interpolationError b (m+1) := by
  have h := heightDistance_triangle (frontier_isCompact hD)
    (Q.affine (m+1) b).1 hb (Q.affine m b).1
  rw [heightDistance_comm _ (Q.nodal (m+1) b) b] at h
  simpa only [surplus, interpolationError, add_comm] using h

theorem interpolationError_step (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) (m : ℕ) :
    Q.interpolationError b m ≤ Q.interpolationError b (m+1)+Q.surplus b m :=
  heightDistance_triangle (frontier_isCompact hD) hb
    (Q.affine (m+1) b).1 (Q.affine m b).1

end SurfaceP1Hierarchy
end RitzPk.Completion.Geometry
