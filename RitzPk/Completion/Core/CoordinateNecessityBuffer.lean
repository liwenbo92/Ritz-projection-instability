import RitzPk.Completion.Core.CoordinateNecessityH01
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fixed smooth cutoff coordinates and a whole-cell compact buffer

The cutoff, its support, the positive width and the compact buffer are
chosen from K and the original open domain before any mesh index.
Every sufficiently fine cell meeting K lies wholly in that buffer.
Each actual smooth test equals its coordinate on the whole buffer, not
merely on K or at nodal samples.  The smooth cutoff exists by the actual
finite-dimensional smooth separation theorem; no H01 coordinate class
with nonzero boundary trace is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Classical Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem whole_cell_subset_cthickening (M : MappedMesh Ω)
    {K : Set (E d)} {δ : ℝ} (hmax : M.maxDiameter ≤ δ)
    (i : Fin M.n) (hmeet : ((M.T i).cell∩K).Nonempty) :
    (M.T i).cell ⊆ cthickening δ K := by
  obtain ⟨z,hz,hzK⟩ := hmeet
  intro x hx
  apply mem_cthickening_of_dist_le x z δ K hzK
  exact (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx hz).trans
    ((CompatibleNodal.cell_diameter_le_maximum M i).trans hmax)

theorem exists_cutoff_coordinate_buffer
    (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set (E d),
      IsCompact U ∧ U ⊆ (Ω : Set (E d)) ∧ K ⊆ U ∧
      ∃ φ : Fin d → TestFunction Ω ℝ ⊤,
        (∀ t, EqOn (φ t : E d → ℝ) (fun x => x t) U) ∧
        ∀ M : MappedMesh Ω, M.maxDiameter ≤ δ → ∀ i,
          ((M.T i).cell∩K).Nonempty → (M.T i).cell ⊆ U := by
  obtain ⟨a,ha,hinside⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨b,hb,hcompact⟩ := hK.exists_isCompact_cthickening
  let δ : ℝ := min a b/4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have h3a : 3*δ ≤ a := by
    have hm := min_le_left a b
    dsimp only [δ]
    linarith [lt_min ha hb]
  have h3b : 3*δ ≤ b := by
    have hm := min_le_right a b
    dsimp only [δ]
    linarith [lt_min ha hb]
  let U := cthickening δ K
  let V := thickening (2*δ) K
  let W := cthickening (3*δ) K
  have hW : IsCompact W := hcompact.of_isClosed_subset isClosed_cthickening
    (cthickening_mono h3b K)
  have hWΩ : W ⊆ (Ω : Set (E d)) := (cthickening_mono h3a K).trans hinside
  have hUW : U ⊆ W := cthickening_mono (by linarith) K
  have hUV : U ⊆ V := cthickening_subset_thickening' (by positivity) (by linarith) K
  have hVW : V ⊆ W := (thickening_subset_cthickening (2*δ) K).trans
    (cthickening_mono (by linarith) K)
  have hclosure : closure V ⊆ W := closure_minimal hVW isClosed_cthickening
  obtain ⟨χ,hχm,hχrange,hχsupport,hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ (E d)) (n := (⊤ : ℕ∞))
      (isOpen_thickening : IsOpen V) (isClosed_cthickening : IsClosed U) hUV
  have hχ := contMDiff_iff_contDiff.mp hχm
  have hχW : tsupport χ ⊆ W := by
    change closure (Function.support χ) ⊆ W
    rw [hχsupport]
    exact hclosure
  have hχcomp : HasCompactSupport χ := hW.of_isClosed_subset (isClosed_tsupport χ) hχW
  have hφcomp (t : Fin d) : HasCompactSupport (fun x => χ x*x t) := hχcomp.mul_right
  have hφsupport (t : Fin d) : tsupport (fun x => χ x*x t) ⊆ (Ω : Set (E d)) := by
    apply Subset.trans _ (hχW.trans hWΩ)
    apply closure_mono
    intro x hx
    by_contra hz
    apply hx
    have hz0 : χ x=0 := by simpa only [Function.mem_support,not_not] using hz
    simp only [hz0,zero_mul]
  let φ : Fin d → TestFunction Ω ℝ ⊤ := fun t =>
    ⟨fun x => χ x*x t,hχ.mul (coordinateRow t).contDiff,hφcomp t,hφsupport t⟩
  refine ⟨δ,hδ,U,hW.of_isClosed_subset isClosed_cthickening hUW,
    hUW.trans hWΩ,self_subset_cthickening K,φ,?_,?_⟩
  · intro t x hx
    change χ x*x t=x t
    rw [(hχone x).mp hx,one_mul]
  · intro M hmax i hmeet
    exact whole_cell_subset_cthickening M hmax i hmeet

end RitzPk.Completion.CoordinateNecessity
