import RitzPk.CuspThickness

/-!
# Radially symmetric power cusps

The axial coordinate is the first coordinate. The transverse vector is
orthogonal to it and retains all the remaining coordinates. In the plane
this agrees with the power horn. In higher dimensions it has round
cross-sections.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Cusp
open RitzMain.Analysis.Sobolev Set Metric Completion Completion.Public
open scoped Topology

variable {n : ℕ} {p : ℝ}

def axial (n : ℕ) (s : ℝ) : E (n+2) := PiLp.single 2 X s

theorem axial_X (n : ℕ) (s : ℝ) : axial n s X = s := by
  rw [axial,PiLp.single_apply,if_pos rfl]

theorem axial_other (s : ℝ) {j : Fin (n+2)} (hj : j ≠ X) : axial n s j = 0 := by
  rw [axial,PiLp.single_apply,if_neg hj]

theorem axial_norm (n : ℕ) (s : ℝ) : ‖axial n s‖ = |s| := by
  rw [axial,PiLp.norm_single,Real.norm_eq_abs]

def transverse (z : E (n+2)) : E (n+2) := z - axial n (z X)

theorem transverse_X (z : E (n+2)) : transverse z X = 0 := by
  rw [transverse,PiLp.sub_apply,axial_X,sub_self]

theorem transverse_other (z : E (n+2)) {j : Fin (n+2)} (hj : j ≠ X) :
    transverse z j = z j := by
  rw [transverse,PiLp.sub_apply,axial_other _ hj,sub_zero]

theorem transverse_axial (n : ℕ) (s : ℝ) : transverse (axial n s) = 0 := by
  rw [transverse,axial_X,sub_self]

theorem coord_dist (z w : E (n+2)) (j : Fin (n+2)) : |z j - w j| ≤ dist z w := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (z-w) j

theorem transverse_bound (z : E (n+2)) {j : Fin (n+2)} (hj : j ≠ X) :
    |z j| ≤ ‖transverse z‖ := by
  rw [← transverse_other z hj,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ j

theorem axial_dist (n : ℕ) (s t : ℝ) : dist (axial n s) (axial n t) = |s-t| := by
  rw [dist_eq_norm,axial,axial,← PiLp.single_sub,PiLp.norm_single,Real.norm_eq_abs]

theorem axial_continuous (n : ℕ) : Continuous (axial n) := by
  have h : LipschitzWith 1 (axial n) := LipschitzWith.of_dist_le_mul fun s t => by
    simp only [axial_dist,NNReal.coe_one,one_mul,Real.dist_eq,le_refl]
  exact h.continuous

theorem transverse_dist (z w : E (n+2)) : dist (transverse z) (transverse w) ≤ dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  rw [PiLp.sub_apply,PiLp.sub_apply]
  by_cases hj : j = X
  · subst j
    rw [transverse_X,transverse_X,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [transverse_other z hj,transverse_other w hj]

theorem transverse_continuous (n : ℕ) : Continuous (transverse (n := n)) :=
  continuous_id.sub ((axial_continuous n).comp (coord_cont X))

def radial (n : ℕ) (p : ℝ) (hp : 1 < p) : TopologicalSpace.Opens (E (n+2)) :=
  ⟨{z | 0 < z X ∧ z X < 1 ∧ ‖transverse z‖ < (z X)^p},
   (isOpen_lt continuous_const (coord_cont X)).inter
     ((isOpen_lt (coord_cont X) continuous_const).inter
      (isOpen_lt (transverse_continuous n).norm
        ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (coord_cont X))))⟩

theorem mem_radial {hp : 1 < p} {z : E (n+2)} :
    z ∈ radial n p hp ↔ 0 < z X ∧ z X < 1 ∧ ‖transverse z‖ < (z X)^p := Iff.rfl

theorem radial_subset (n : ℕ) (hp : 1 < p) :
    (radial n p hp : Set (E (n+2))) ⊆ (inward n p hp : Set _) := by
  intro z hz
  obtain ⟨hx,hx',ht⟩ := mem_radial.mp hz
  refine ⟨?_,hx,(transverse_bound z Y_ne_X).trans_lt ht⟩
  intro j
  by_cases hj : j = X
  · rw [hj,abs_of_pos hx]
    exact hx'
  · exact (transverse_bound z hj).trans_lt
      (ht.trans_le (Real.rpow_le_one hx.le hx'.le (zero_le_one.trans hp.le)))

theorem radial_bounded (n : ℕ) (hp : 1 < p) :
    Bornology.IsBounded (radial n p hp : Set (E (n+2))) :=
  (inward_bounded n p hp).subset (radial_subset n hp)

theorem axial_mem_radial (n : ℕ) (hp : 1 < p) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    axial n s ∈ radial n p hp := by
  rw [mem_radial,axial_X,transverse_axial,norm_zero]
  exact ⟨hs,hs',Real.rpow_pos_of_pos hs p⟩

theorem radial_nonempty (n : ℕ) (hp : 1 < p) : (radial n p hp : Set (E (n+2))).Nonempty :=
  ⟨_,axial_mem_radial n hp (by norm_num : (0:ℝ)<1/2) (by norm_num)⟩

theorem zero_frontier_radial (n : ℕ) (hp : 1 < p) :
    (0 : E (n+2)) ∈ frontier (radial n p hp : Set _) := by
  rw [(radial n p hp).isOpen.frontier_eq]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s,hs,h⟩ := exists_between (lt_min hε zero_lt_one)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
    exact ⟨_,axial_mem_radial n hp hs h₂,
      by rw [dist_zero_left,axial_norm,abs_of_pos hs]; exact h₁⟩
  · exact fun h => lt_irrefl 0 (mem_radial.mp h).1

theorem radial_weak {hp : 1 < p} {z : E (n+2)} (hz : z ∈ closure (radial n p hp : Set _)) :
    0 ≤ z X ∧ z X ≤ 1 ∧ ‖transverse z‖ ≤ (z X)^p := by
  have h : IsClosed {w : E (n+2) | 0 ≤ w X ∧ w X ≤ 1 ∧ ‖transverse w‖ ≤ (w X)^p} :=
    (isClosed_le continuous_const (coord_cont X)).inter
      ((isClosed_le (coord_cont X) continuous_const).inter
        (isClosed_le (transverse_continuous n).norm
          ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (coord_cont X))))
  refine closure_minimal ?_ h hz
  intro w hw
  exact ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩

theorem transverse_plane (z : E 2) : ‖transverse z‖ = |z Y| := by
  have he : transverse z = PiLp.single 2 Y (z Y) := by
    ext j
    have hj : j = X ∨ j = Y := by simp only [Fin.ext_iff,X,Y]; omega
    rcases hj with rfl|rfl
    · rw [transverse_X,PiLp.single_apply,if_neg X_ne_Y]
    · rw [transverse_other _ Y_ne_X,PiLp.single_apply,if_pos rfl]
  rw [he,PiLp.norm_single,Real.norm_eq_abs]

theorem radial_planar_eq (hp : 1 < p) : radial 0 p hp = inward 0 p hp := by
  apply le_antisymm
  · exact radial_subset 0 hp
  intro z hz
  obtain ⟨hb,hx,hy⟩ := mem_inward.mp hz
  exact ⟨hx,(le_abs_self _).trans_lt (hb X),by rwa [transverse_plane]⟩

theorem radial_no_corkscrews (n : ℕ) (hp : 1 < p) :
    ¬ UniformInteriorCorkscrews (radial n p hp) := by
  rintro ⟨c,r₀,hc,hr₀,h⟩
  apply inward_no_tipBalls n hp
  refine ⟨c,r₀,hc,hr₀,?_⟩
  intro r hr hr'
  obtain ⟨z,hz⟩ := h 0 (zero_frontier_radial n hp) r hr hr'
  exact ⟨z,hz.trans (inter_subset_inter_left _ (radial_subset n hp))⟩

theorem radial_no_metric_mesh (n : ℕ) (hp : 1 < p) :
    ¬ ∃ M : MappedMesh (radial n p hp), ∀ i, ∃ L, ClosedCellBiLipschitz (M.T i) L := by
  rintro ⟨M,h⟩
  exact radial_no_corkscrews n hp (M.interiorCorkscrews (by omega) h)

end RitzPk.Cusp
