import RitzPk.Polynomial.HarmonicTransmission
import RitzPk.Polynomial.SimilarityEnergy
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped BigOperators Topology
variable {d k : ℕ}

/-- Local one-variable maximum: the second derivative cannot be positive.
The proof uses two ordinary mean-value identities on small right intervals,
with the first derivative zero at the local maximum. -/
theorem second_nonpos_at_local_max
    (f g h : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hh : Continuous h) (hm : IsLocalMax f x) : h x ≤ 0 := by
  by_contra! hpos
  have hgzero : g x = 0 := by
    have h0 : deriv f x = 0 := by
      first | exact hm.deriv_eq_zero | exact hm.deriv_eq_zero (hf x).differentiableAt
    rwa [(hf x).deriv] at h0
  have hu : IsOpen {t : ℝ | 0 < h t} := isOpen_lt continuous_const hh
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hu x hpos
  obtain ⟨s,hs,hmax⟩ := Metric.mem_nhds_iff.mp hm
  let y := x + min r s / 2
  have hxy : x < y := lt_add_of_pos_right _ (by positivity)
  have hyball : y ∈ ball x s := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)]
    dsimp [y]; linarith [min_le_right r s]
  have hder (t : ℝ) (ht : t ∈ Ioo x y) : 0 < g t := by
    have hxt : x < t := ht.1
    have hc : ContinuousOn g (Icc x t) :=
      (continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt).continuousOn
    have hd : DifferentiableOn ℝ g (Ioo x t) := fun u _ => (hg u).differentiableAt.differentiableWithinAt
    obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope g hxt hc hd
    have hcb : c ∈ ball x r := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hc'.1)]
      have hct := hc'.2.trans ht.2
      dsimp [y] at hct
      linarith [min_le_left r s]
    have hp : 0 < h c := hball hcb
    rw [(hg c).deriv,hgzero,sub_zero] at he
    have : 0 < g t / (t-x) := he ▸ hp
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hxt)).mp this
  have hc : ContinuousOn f (Icc x y) :=
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
  have hd : DifferentiableOn ℝ f (Ioo x y) := fun t _ => (hf t).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f hxy hc hd
  rw [(hf c).deriv] at he
  have hquot : 0 < (f y-f x)/(y-x) := he ▸ hder c hc'
  have hgt := (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hquot
  exact (not_lt_of_ge (hmax hyball)) (sub_pos.mp hgt)

/-- The second directional derivative at an interior local maximum is
nonpositive in every physical direction. The line is actual Euclidean. -/
theorem polynomial_second_nonpos_of_local_max {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (x v : E d) (hm : IsLocalMax p x) :
    directional v (directional v p) x ≤ 0 := by
  let L : ℝ → E d := fun t => x+t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hp₁ := directional_totalDegree_mem v hp
  have hp₂ := directional_totalDegree_mem v hp₁
  have hd (t : ℝ) : HasDerivAt (p ∘ L) (directional v p (L t)) t :=
    ((totalDegree_contDiff hp).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hd₂ (t : ℝ) : HasDerivAt (directional v p ∘ L)
      (directional v (directional v p) (L t)) t :=
    ((totalDegree_contDiff hp₁).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hc := (totalDegree_contDiff hp₂).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const) : Continuous L)
  have hm' : IsLocalMax (p ∘ L) 0 := by
    have ht : Tendsto L (𝓝 0) (𝓝 x) := by
      simpa [L] using (hL 0).continuousAt.tendsto
    filter_upwards [ht.eventually hm] with t ht'
    simpa [L,Function.comp_def] using ht'
  have h := second_nonpos_at_local_max (p ∘ L) (directional v p ∘ L)
    (directional v (directional v p) ∘ L) 0 hd hd₂ hc hm'
  simpa [L,Function.comp_def] using h

/-- Laplacian is nonpositive at a local maximum of a polynomial. -/
theorem polynomialLaplacian_nonpos_of_local_max {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (x : E d) (hm : IsLocalMax p x) :
    polynomialLaplacian p x ≤ 0 := by
  unfold polynomialLaplacian basisLaplacian
  simp only [Finset.sum_apply]
  exact Finset.sum_nonpos fun i _ => polynomial_second_nonpos_of_local_max hp x _ hm

/-- Linearity of the actual Laplacian on the whole polynomial space. -/
theorem polynomialLaplacian_add {l : ℕ} {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d l) :
    polynomialLaplacian (p+q) = polynomialLaplacian p+polynomialLaplacian q := by
  unfold polynomialLaplacian basisLaplacian
  simp_rw [directional_add _ ((totalDegree_contDiff hp).differentiable (by simp))
    ((totalDegree_contDiff hq).differentiable (by simp))]
  have hd (v : E d) : directional v (directional v p+directional v q) =
      directional v (directional v p)+directional v (directional v q) :=
    directional_add _ ((totalDegree_contDiff (directional_totalDegree_mem v hp)).differentiable (by simp))
      ((totalDegree_contDiff (directional_totalDegree_mem v hq)).differentiable (by simp))
  simp_rw [hd]
  exact Finset.sum_add_distrib

theorem polynomialLaplacian_smul (a : ℝ) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) :
    polynomialLaplacian (a • p) = a • polynomialLaplacian p := by
  unfold polynomialLaplacian basisLaplacian
  simp_rw [directional_smul _ a ((totalDegree_contDiff hp).differentiable (by simp))]
  have hd (v : E d) : directional v (a • directional v p) = a • directional v (directional v p) :=
    directional_smul _ _ ((totalDegree_contDiff (directional_totalDegree_mem v hp)).differentiable (by simp))
  simp_rw [hd]
  exact (Finset.smul_sum).symm

theorem polynomialLaplacian_const (c : ℝ) :
    polynomialLaplacian (fun _ : E d => c) = 0 := by
  have hz (v : E d) : directional v (0 : E d → ℝ) = 0 := directional_const v 0
  simp [polynomialLaplacian,basisLaplacian,directional_const,hz]

/-- The explicit quadratic avoids differentiating an abstract norm. -/
def coordinateSquare (d : ℕ) : E d → ℝ := ∑ i : Fin d, (fun x : E d => x i)^2

theorem coordinateSquare_mem (d : ℕ) : coordinateSquare d ∈ totalDegreeSpace d 2 := by
  unfold coordinateSquare
  apply Submodule.sum_mem
  intro i hi
  simpa using totalDegree_pow_mem (coordinate_mem d i) 2

theorem coordinateSquare_nonneg (d : ℕ) (x : E d) : 0 ≤ coordinateSquare d x := by
  simp only [coordinateSquare,Finset.sum_apply,Pi.pow_apply]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem polynomialLaplacian_coordinateSquare (d : ℕ) :
    polynomialLaplacian (coordinateSquare d) = fun _ => 2*(d:ℝ) := by
  classical
  have hsum (s : Finset (Fin d)) :
      polynomialLaplacian (∑ i ∈ s, (fun x : E d => x i)^2) =
        ∑ i ∈ s, polynomialLaplacian ((fun x : E d => x i)^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,polynomialLaplacian_add,ih]
      · simpa using totalDegree_pow_mem (coordinate_mem d i) 2
      · apply Submodule.sum_mem
        intro j hj
        simpa using totalDegree_pow_mem (coordinate_mem d j) 2
  have hone (i : Fin d) : polynomialLaplacian ((fun x : E d => x i)^2) = fun _ => 2 := by
    funext x
    unfold polynomialLaplacian basisLaplacian
    simp only [Finset.sum_apply]
    have hcoord := (coordinate_contDiff d i).differentiable (by simp)
    have hfirst (j : Fin d) : directional (EuclideanSpace.basisFun (Fin d) ℝ j)
        ((fun x : E d => x i)^2) = fun x => 2 * x i * (if i=j then 1 else 0) := by
      rw [pow_two,directional_mul _ hcoord hcoord,directional_coordinate]
      funext y
      simp [EuclideanSpace.basisFun_apply]
      split_ifs <;> ring
    simp_rw [hfirst]
    have hsecond (j : Fin d) : directional (EuclideanSpace.basisFun (Fin d) ℝ j)
        (fun x : E d => 2 * x i * (if i=j then 1 else 0)) x = if i=j then 2 else 0 := by
      by_cases h : i=j
      · subst j
        simp only [ite_true, ↓reduceIte, mul_one]
        change directional (EuclideanSpace.basisFun (Fin d) ℝ i) ((2 : ℝ) • (fun x : E d => x i)) x = 2
        rw [directional_smul _ _ hcoord,directional_coordinate]
        simp [EuclideanSpace.basisFun_apply]
      · simp [h,directional_const]
    simp_rw [hsecond]
    simp
  unfold coordinateSquare
  rw [hsum Finset.univ]
  simp_rw [hone]
  funext x
  simp [mul_comm]

/-- Whole-boundary uniqueness on the actual bounded open parent. The
filled-parent step never infers an H01 space from equality of closures. -/
theorem harmonic_polynomial_zero_of_frontier_bounded (hd : 0 < d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hLap : polynomialLaplacian p = 0)
    (hb : ∀ x ∈ frontier (Ω : Set (E d)), p x = 0) : p = 0 := by
  let K := closure (Ω : Set (E d))
  have hK : IsCompact K := hΩ.isCompact_closure
  have hKne : K.Nonempty := hne.mono subset_closure
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hKne
    (totalDegree_contDiff (coordinateSquare_mem d)).continuous.continuousOn
  let B : ℝ := coordinateSquare d z + 1
  have hB : 0 < B := by dsimp [B]; linarith [coordinateSquare_nonneg d z]
  have hbound : ∀ x ∈ K, coordinateSquare d x ≤ B := fun x hx =>
    (hmax hx).trans (by dsimp [B]; linarith)
  have hup (q : E d → ℝ) (hq : q ∈ totalDegreeSpace d k)
      (hL : polynomialLaplacian q = 0)
      (hbq : ∀ x ∈ frontier (Ω : Set (E d)), q x = 0) : ∀ x ∈ Ω, q x ≤ 0 := by
    intro x hx
    by_contra! hxpos
    let ε := q x/(2*B)
    have hε : 0 < ε := div_pos hxpos (by positivity)
    let f : E d → ℝ := q + ε • coordinateSquare d
    have hf : f ∈ totalDegreeSpace d (max k 2) :=
      (totalDegreeSpace d (max k 2)).add_mem (totalDegreeSpace_mono (le_max_left _ _) hq)
        ((totalDegreeSpace d (max k 2)).smul_mem _
          (totalDegreeSpace_mono (le_max_right _ _) (coordinateSquare_mem d)))
    obtain ⟨y,hy,hym⟩ := hK.exists_isMaxOn hKne (totalDegree_contDiff hf).continuous.continuousOn
    have hxy : f x ≤ f y := hym (subset_closure hx)
    have hfy : ε*B < f y := by
      have he : ε*B = q x/2 := by dsimp [ε]; field_simp [hB.ne']
      rw [he]
      change q x+ε*coordinateSquare d x ≤ f y at hxy
      linarith [mul_nonneg hε.le (coordinateSquare_nonneg d x)]
    have hyΩ : y ∈ Ω := by
      by_contra hyout
      have hyf : y ∈ frontier (Ω : Set (E d)) := by
        rw [frontier,Ω.isOpen.interior_eq]
        exact ⟨hy,hyout⟩
      have hle := mul_le_mul_of_nonneg_left (hbound y hy) hε.le
      change ε*B < q y+ε*coordinateSquare d y at hfy
      rw [hbq y hyf,zero_add] at hfy
      exact (not_lt_of_ge hle) hfy
    have hloc : IsLocalMax f y := by
      filter_upwards [Ω.isOpen.mem_nhds hyΩ] with u hu
      exact hym (subset_closure hu)
    have hn := polynomialLaplacian_nonpos_of_local_max hf y hloc
    have hLf : polynomialLaplacian f = fun _ => ε*(2*(d:ℝ)) := by
      unfold f
      rw [polynomialLaplacian_add hq ((totalDegreeSpace d 2).smul_mem _ (coordinateSquare_mem d)),
        polynomialLaplacian_smul _ (coordinateSquare_mem d),hL,zero_add,polynomialLaplacian_coordinateSquare]
      rfl
    rw [hLf] at hn
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
    exact (not_lt_of_ge hn) (mul_pos hε (by positivity))
  have hnmem : -p ∈ totalDegreeSpace d k := (totalDegreeSpace d k).neg_mem hp
  have hnLap : polynomialLaplacian (-p) = 0 := by
    have h := polynomialLaplacian_sub ((totalDegreeSpace d k).zero_mem) hp
    simpa [hLap] using h
  apply totalDegree_eq_zero_of_eqOn_open hp Ω.isOpen hne
  intro x hx
  have h1 := hup p hp hLap hb x hx
  have h2 := hup (-p) hnmem hnLap (by intro y hy; simp [hb y hy]) x hx
  change -p x ≤ 0 at h2
  linarith
end RitzPk
