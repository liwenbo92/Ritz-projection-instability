import RitzPk.Completion.Core.DenseSmoothTests
import RitzPk.Completion.Geometry.FixedGridApproximation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric Filter
open Geometry.FixedGrid
open scoped Classical Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Actual thresholds for one fixed smooth-test list and every original
realization. The displayed meshes are the already constructed hierarchy,
with genuine original-map restriction and full-space nesting. -/
theorem exists_allLater_dyadic_test_thresholds (hd : 0 < d)
    (R : ℕ → FixedRealization Ω) (k : ℕ) (hk : 1 ≤ k)
    (test : ℕ → TestFunction Ω ℝ ⊤) (requested : ℕ → ℕ) :
    ∃ threshold : ℕ → ℕ, (∀ i, requested i ≤ threshold i) ∧
      ∀ i r, threshold i ≤ r → ∀ j, j ≤ i →
        ∃ v : ((dyadicMesh (R i) r).pkStage k).V,
          ‖H01_test Ω (test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ) := by
  have hfinite (i : ℕ) : ∃ N : ℕ, ∀ r, N ≤ r →
      ∀ j : Fin (i+1), ∃ v : ((dyadicMesh (R i) r).pkStage k).V,
        ‖H01_test Ω (test j.val)-(show H01 Ω from v.val)‖ < 1/(i+1 : ℝ) := by
    have hpos : 0 < 1/(i+1 : ℝ) := by positivity
    have hlater : ∀ᶠ r in atTop, ∀ j : Fin (i+1),
        ∃ v : ((dyadicMesh (R i) r).pkStage k).V,
          ‖H01_test Ω (test j.val)-(show H01 Ω from v.val)‖ < 1/(i+1 : ℝ) :=
      eventually_all.mpr (fun j => dyadic_allLater_H01Approximation hd (R i) k hk
        (H01_test Ω (test j.val)) _ hpos)
    exact eventually_atTop.mp hlater
  choose N hN using hfinite
  let threshold : ℕ → ℕ := fun i => max (requested i) (N i)
  refine ⟨threshold,fun i => le_max_left _ _,?_⟩
  intro i r hr j hj
  obtain ⟨v,hv⟩ := hN i r ((le_max_right _ _).trans hr) ⟨j,by omega⟩
  exact ⟨v,hv.le⟩

/-- The literal complete smooth test list and its actual dyadic
thresholds are constructed together, for every requested lower bound. -/
theorem exists_dense_dyadic_refinement_tests (hd : 0 < d)
    (R : ℕ → FixedRealization Ω) (k : ℕ) (hk : 1 ≤ k) (requested : ℕ → ℕ) :
    ∃ test : ℕ → TestFunction Ω ℝ ⊤,
      (∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∃ j, ‖u-H01_test Ω (test j)‖ < ε) ∧
      ∃ threshold : ℕ → ℕ, (∀ i, requested i ≤ threshold i) ∧
        Nonempty (∀ i r, FixedRefinement (R i) (dyadicMesh (R i) r)) ∧
        (∀ i r s, r ≤ s →
          ((dyadicMesh (R i) r).pkStage k).V ≤ ((dyadicMesh (R i) s).pkStage k).V) ∧
        ∀ i r, threshold i ≤ r → ∀ j, j ≤ i →
          ∃ v : ((dyadicMesh (R i) r).pkStage k).V,
            ‖H01_test Ω (test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ) := by
  obtain ⟨test,hdense⟩ := exists_dense_smooth_tests Ω
  obtain ⟨q,hrequested,hq⟩ := exists_allLater_dyadic_test_thresholds hd R k hk test requested
  exact ⟨test,hdense,q,hrequested,⟨fun i r => dyadicFixedRefinement (R i) r⟩,
    fun i r s hrs => dyadic_fullSpace_mono (R i) k hrs,hq⟩

theorem allLater_of_cofinal_dyadic_obligations
    (R : ℕ → FixedRealization Ω) (k : ℕ)
    (test : ℕ → TestFunction Ω ℝ ⊤)
    (hdense : ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∃ j, ‖u-H01_test Ω (test j)‖ < ε)
    (threshold : ℕ → ℕ)
    (hfinite : ∀ i r, threshold i ≤ r → ∀ j, j ≤ i →
      ∃ v : ((dyadicMesh (R i) r).pkStage k).V,
        ‖H01_test Ω (test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ))
    (index level : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (hlevel : ∀ J, threshold (index J) ≤ level J)
    (M : ℕ → MappedMesh Ω)
    (subdivision : ∀ J, MappedSubdivision
      (fun _ => k) (dyadicMesh (R (index J)) (level J)).T (fun _ => k) (M J).T) :
    ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : ((M J).pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε := by
  intro u ε hε
  obtain ⟨j,hj⟩ := hdense u (ε/2) (half_pos hε)
  have hsmall : ∀ᶠ J in atTop, 1/(index J+1 : ℝ) < ε/2 :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp cofinal).eventually
      (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall,cofinal.eventually (eventually_ge_atTop j)] with J hJ hjJ
  obtain ⟨v,hv⟩ := hfinite (index J) (level J) (hlevel J) j hjJ
  let w : ((M J).pkStage k).V :=
    ⟨(show H01 Ω from v.val),(subdivision J).fullSpace_le Ω v.property⟩
  refine ⟨w,?_⟩
  calc
    ‖u-(show H01 Ω from w.val)‖ = ‖(u-H01_test Ω (test j))+(H01_test Ω (test j)-(show H01 Ω from v.val))‖ := by
      change ‖u-(show H01 Ω from v.val)‖ = _
      congr 1
      abel
    _ ≤ ‖u-H01_test Ω (test j)‖+‖H01_test Ω (test j)-(show H01 Ω from v.val)‖ := norm_add_le _ _
    _ < ε := by linarith

end RitzPk.Completion
