import RitzPk.Completion.Core.PolynomialCriticalClock
import RitzPk.Completion.Public.PolynomialTaylorExistence
import RitzPk.Completion.Public.PolynomialCommonVolume

/-!
# Oscillation on a convex child with a fixed dilation

The only modulus used here is the one of the given realization. A
larger child diameter costs a constant number of bisections in its
parent, so D can be fixed before the grading or the solution degree.
No Hölder, doubling or concavity condition on a separate modulus is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage.VolumeOscillation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Classical Topology BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem at_cell (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (i : Fin R.mesh.n) (x : E d) (hx : x ∈ (R.mesh.T i).refCell) :
    ContDiffAt ℝ q (R.mesh.T i).forward x :=
  (reg i).regular.contDiffAt ((reg i).neighborhood_open.mem_nhds ((reg i).contains hx))

theorem bounded_jets (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j : ℕ, j ≤ q → ∀ x ∈ (R.mesh.T i).refCell,
      ‖iteratedFDeriv ℝ j (R.mesh.T i).forward x‖ ≤ C := by
  choose B hB hb using fun i => JetEstimate.compact_bound (q := q)
    (Host.chart_ref_compact (R.mesh.T i)) (R.mesh.T i).forward (at_cell R reg i)
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro i j hj x hx
  exact (hb i j hj x hx).trans
    (Finset.single_le_sum (f := B) (fun l _ => hB l) (Finset.mem_univ i))

theorem positive (R : FixedRealization Ω) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < fullVolumeModulus R q t := by
  unfold fullVolumeModulus
  apply add_pos_of_pos_of_nonneg (abs_pos.mpr ht.ne')
  apply Real.sSup_nonneg
  rintro v ⟨i,x,hx,y,hy,_,rfl⟩
  exact norm_nonneg _

theorem pair (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (i : Fin R.mesh.n) {t : ℝ} {x y : E d}
    (hx : x ∈ (R.mesh.T i).refCell) (hy : y ∈ (R.mesh.T i).refCell)
    (hxy : dist x y ≤ t) :
    ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x -
      iteratedFDeriv ℝ q (R.mesh.T i).forward y‖ ≤ fullVolumeModulus R q t := by
  obtain ⟨C,_,hb⟩ := bounded_jets R reg
  unfold fullVolumeModulus
  refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg t))
  refine le_csSup ?_ ⟨i,x,hx,y,hy,hxy.trans (le_abs_self t),rfl⟩
  refine ⟨C+C,?_⟩
  rintro v ⟨j,a,ha,b,hb',_,rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hb j q le_rfl a ha) (hb j q le_rfl b hb'))

/-- Compare at most 2^n short subsegments. The endpoints stay in a
single closed reference cell, including when the segment is on a face. -/
theorem bisect {V : Type} [MetricSpace V] (f : E d → V)
    {K : Set (E d)} (hK : Convex ℝ K) {t W : ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ t → dist (f x) (f y) ≤ W)
    (n : ℕ) : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2^n*t → dist (f x) (f y) ≤ 2^n*W := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    intro x hx y hy hxy
    let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
    have hz : z ∈ K := hK hx hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [pow_succ] at hxy ⊢
    have hhalf : (1/2:ℝ)*dist x y ≤ 2^n*t := by linarith
    have hxz : dist x z ≤ 2^n*t := by
      have he : x-z = (1/2:ℝ) • (x-y) := by dsimp [z]; module
      rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
        ← dist_eq_norm]
      exact hhalf
    have hzy : dist z y ≤ 2^n*t := by
      have he : z-y = (1/2:ℝ) • (x-y) := by dsimp [z]; module
      rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
        ← dist_eq_norm]
      exact hhalf
    calc
      _ ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ 2^n*W + 2^n*W := add_le_add (ih x hx z hz hxz) (ih z hz y hy hzy)
      _ = _ := by ring

theorem dyadic_majorant (up : ℝ) : ∃ n : ℕ, up ≤ 2^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt up
  refine ⟨n,hn.le.trans ?_⟩
  have h : n ≤ (2:ℕ)^n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ m ih =>
      have hp : 0 < (2:ℕ)^m := by positivity
      rw [pow_succ]
      omega
  exact_mod_cast h

theorem scaled_pair (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (i : Fin R.mesh.n) (n : ℕ) {D h up : ℝ}
    (hD : 1 ≤ D) (hn : up ≤ 2^n) (hh : 0 ≤ h)
    {x y : E d} (hx : x ∈ (R.mesh.T i).refCell) (hy : y ∈ (R.mesh.T i).refCell)
    (hxy : dist x y ≤ up*h) :
    ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x -
      iteratedFDeriv ℝ q (R.mesh.T i).forward y‖ ≤ 2^n*dilated R q D h := by
  have hK : Convex ℝ (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex]
    exact convex_convexHull ℝ _
  rw [← dist_eq_norm]
  refine bisect (iteratedFDeriv ℝ q (R.mesh.T i).forward) hK (t := D*h) (W := dilated R q D h)
    ?_ n x hx y hy ?_
  · intro a ha b hb hab
    rw [dist_eq_norm]
    exact pair R reg i ha hb hab
  · exact hxy.trans (mul_le_mul hn (le_mul_of_one_le_left hh hD) hh (by positivity))

theorem dilated_tends_zero (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q) (D : ℝ) :
    Tendsto (dilated R q D) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => D*h) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).const_mul D
  exact (fullVolumeModulus_tends_zero R reg).comp ht

theorem error_tends_zero (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q) (D : ℝ) :
    Tendsto (polynomialInterpolationError q (dilated R q D)) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
  simpa only [mul_zero] using!
    (ht.pow (q-1)).mul (dilated_tends_zero R reg D)

end RitzPk.Completion.Public.PolynomialHistory.NodalImage.VolumeOscillation
