import RitzPk.ObstacleAtlas
import RitzPk.Completion.Core.BoundaryModulus
import RitzPk.Completion.Core.UniversalReferenceClock

/-! One bound for all pairs on all faces and all full cells of the same
realization. The modulus here is the actual common modulus of the project. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Filter Metric RitzMain.Analysis.Sobolev RitzMain.Geometry RitzPk.Completion
open RitzPk.Completion.Geometry P18
open scoped NNReal

theorem rho_mono (n : ℕ) : Monotone (rho n) :=
  fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (lam_pos n).le) _

theorem jet_compact {f : E 2 → E 2} (h : ∀ x, Jet sample f x)
    (S : Set (E 2)) (hs : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ m : ℕ,
      ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ ≤ C * rho m (dist x y) := by
  have hc : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr (fun x => (h x).1)
  obtain ⟨C,hC,hb⟩ := Germ.compact hs (hc.continuous_fderiv one_ne_zero).continuousOn
    (fun x _ => (h x).2)
  refine ⟨C,hC,?_⟩
  intro x hx y hy m
  change ‖iteratedFDeriv ℝ (0+1) f x - iteratedFDeriv ℝ (0+1) f y‖ ≤ _
  simp only [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    ←map_sub,LinearIsometryEquiv.norm_map]
  exact hb x hx y hy m

theorem envelope {S : Set ℝ} {M t : ℝ} (m : ℕ) (hM : 0 ≤ M)
    (h : ∀ x ∈ S, x ≤ M * rho m |t|) :
    |t| + sSup S ≤ (1+M) * rho m |t| := by
  rw [add_mul,one_mul]
  apply add_le_add (sample.rho_dom m (abs_nonneg _))
  rcases S.eq_empty_or_nonempty with he|hn
  · rw [he,Real.sSup_empty]
    exact mul_nonneg hM (sample.rho_nonneg _ (abs_nonneg _))
  exact csSup_le hn h

def volumeModel (P : BoundaryPresentation oscDomain 1) :=
  P.realization.toRegularRealization.toFixedRealization

theorem common :
    ∃ P : BoundaryPresentation oscDomain 1,
      (∃ J : P.MixedJoins 1, J.selected = ∅) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : ℝ),
      commonBoundaryModulus P t ≤ C * rho m |t| ∧
      fullVolumeModulus (volumeModel P) 1 t ≤ C * rho m |t| := by
  obtain ⟨P,hJ,he,hj⟩ := atlas
  let M := P.realization.mesh
  have hb (j : Fin M.n) := jet_compact (hj j) (M.T j).refCell
    (Host.chart_ref_compact (M.T j))
  choose C hC hc using hb
  let K := ∑ j, C j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨P,hJ,1+K,by positivity,?_⟩
  intro m t
  have aux (j : Fin M.n) (x : E 2) (hx : x ∈ (M.T j).refCell)
      (y : E 2) (hy : y ∈ (M.T j).refCell) (hd : dist x y ≤ |t|) :
      ‖iteratedFDeriv ℝ 1 (M.T j).forward x - iteratedFDeriv ℝ 1 (M.T j).forward y‖ ≤
        K * rho m |t| :=
    (hc j x hx y hy m).trans (mul_le_mul
      (Finset.single_le_sum (f:=C) (fun j _ => hC j) (Finset.mem_univ j))
      (rho_mono m hd) (sample.rho_nonneg _ dist_nonneg) hK)
  constructor
  · apply envelope m hK
    rintro _ ⟨i,x,hx,y,hy,hd,rfl⟩
    rw [he i]
    have hs := FixedChart.referenceFace_subset M (P.cell i) (P.face i)
    exact aux _ _ (hs hx) _ (hs hy) hd
  · apply envelope m hK
    rintro _ ⟨i,x,hx,y,hy,hd,rfl⟩
    exact aux i x hx y hy hd

end RitzPk.Obstacle.Sparse
