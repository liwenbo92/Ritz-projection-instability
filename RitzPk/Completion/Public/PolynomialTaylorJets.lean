import RitzPk.Completion.Public.PolynomialTaylor
import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.HigherHolder
import RitzPk.Completion.Geometry.CutFacetPolynomialDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convex Taylor estimates from matching jets

Only the highest derivative is compared at two points in the initial
chart. Each integration step uses the convex set under consideration,
even when it has empty interior. No positive lower bound on its diameter
or relationship to the other children is used.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Classical BigOperators Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A pointwise algebraic condition. The polynomial at z has no specified
bounds on its coefficients or its remainders. -/
def PolynomialJets (q : ℕ) (F : E d → E d) (K : Set (E d)) : Prop :=
  ∀ z ∈ K, ∃ p : E d → E d, VectorPolynomial q p ∧
    (∀ j : ℕ, j ≤ q → iteratedFDeriv ℝ j p z = iteratedFDeriv ℝ j F z) ∧
    ∀ x ∈ K, iteratedFDeriv ℝ q p x = iteratedFDeriv ℝ q p z

namespace JetEstimate

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K S : Set (E d)} {z : E d} {L : ℝ}

/-- Enough scalar polynomial coordinates to separate vectors in the
target. Derivative values can then be tested by evaluating on one
direction and applying a separating coordinate in the old target. -/
def Separates (q : ℕ) (p : E d → V) : Prop :=
  ∀ u v : V, (∀ a : V →L[ℝ] ℝ,
    (fun x => a (p x)) ∈ totalDegreeSpace d q → a u = a v) → u = v

theorem separates_derivative (p : E d → V) (hp : Differentiable ℝ p)
    (hs : Separates (q+1) p) : Separates q (fderiv ℝ p) := by
  intro u v huv
  apply ContinuousLinearMap.ext
  intro w
  apply hs
  intro a ha
  let ev : (E d →L[ℝ] V) →L[ℝ] V :=
    { toFun := fun A => A w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.clm_apply continuous_const }
  have he : (fun x => (a.comp ev) (fderiv ℝ p x)) =
      directional w (fun x => a (p x)) := by
    funext x
    have hd : HasFDerivAt (fun y => a (p y)) (a.comp (fderiv ℝ p x)) x :=
      a.hasFDerivAt.comp x (hp x).hasFDerivAt
    rw [directional,hd.fderiv]
    rfl
  refine huv (a.comp ev) ?_
  rw [he]
  simpa only [Nat.add_sub_cancel] using directional_totalDegree_mem w ha

theorem highest_constant (p : E d → V) (hp : ContDiff ℝ ⊤ p)
    (hs : Separates q p) (x z : E d) :
    iteratedFDeriv ℝ q p x = iteratedFDeriv ℝ q p z := by
  induction q generalizing V with
  | zero =>
    have he : p x = p z := by
      apply hs
      intro a ha
      obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp ha
      exact (congrFun hc x).symm.trans ((cut_constant_eval c x z).trans (congrFun hc z))
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,he]
  | succ q ih =>
    have hd := separates_derivative p (hp.differentiable (by simp)) hs
    have he := ih (fderiv ℝ p) (hp.fderiv_right le_top) hd
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,he]

def gap (j : ℕ) (p F : E d → V) (x : E d) : ℝ :=
  ‖iteratedFDeriv ℝ j p x - iteratedFDeriv ℝ j F x‖

theorem gap_zero (p F : E d → V) (x : E d) : gap 0 p F x = ‖p x - F x‖ := by
  simp only [gap, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map]

theorem gap_succ (j : ℕ) (p F : E d → V) (x : E d) :
    gap (j+1) p F x = gap j (fderiv ℝ p) (fderiv ℝ F) x := by
  simp only [gap, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
  exact (continuousMultilinearCurryRightEquiv' ℝ j (E d) V).symm.isometry.dist_eq _ _

theorem gap_one (p F : E d → V) (x : E d) :
    gap 1 p F x = ‖fderiv ℝ p x - fderiv ℝ F x‖ := by
  exact (gap_succ 0 p F x).trans (gap_zero _ _ _)

/-- The first derivative of a difference controls the complete secant.
The derivatives are the ambient ones, including at boundary points. -/
theorem secant (hs : Convex ℝ S) (p F : E d → V)
    (hp : ∀ x ∈ S, DifferentiableAt ℝ p x)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hb : ∀ x ∈ S, gap 1 p F x ≤ L) :
    ∀ x ∈ S, ∀ y ∈ S, dist (p x-F x) (p y-F y) ≤ L * dist x y := by
  have hd (x : E d) (hx : x ∈ S) :
      HasFDerivWithinAt (fun y => p y-F y) (fderiv ℝ p x - fderiv ℝ F x) S x :=
    ((hp x hx).hasFDerivAt.sub (hf x hx).hasFDerivAt).hasFDerivWithinAt
  have hc (x : E d) (hx : x ∈ S) : ‖fderiv ℝ p x - fderiv ℝ F x‖ ≤ L :=
    (gap_one p F x).symm.trans_le (hb x hx)
  intro x hx y hy
  simpa only [dist_eq_norm] using
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hc hy hx

/-- Descend through the right-currying isometries. At each step the
zero-order gap at z vanishes. The other endpoint may be any x in S. -/
theorem descend (hs : Convex ℝ S) (hb : Bornology.IsBounded S) (hz : z ∈ S)
    (hL : 0 ≤ L) (p F : E d → V)
    (hp : ∀ x ∈ S, ContDiffAt ℝ q p x) (hf : ∀ x ∈ S, ContDiffAt ℝ q F x)
    (hm : ∀ j : ℕ, j ≤ q → gap j p F z = 0)
    (ht : ∀ x ∈ S, gap q p F x ≤ L * diam S) :
    ∀ j : ℕ, j ≤ q → ∀ x ∈ S, gap j p F x ≤ L * diam S ^ (q + 1 - j) := by
  induction q generalizing V with
  | zero =>
    intro j hj x hx
    have he : j = 0 := by omega
    subst j
    simpa using ht x hx
  | succ q ih =>
    have hp' (x : E d) (hx : x ∈ S) : ContDiffAt ℝ q (fderiv ℝ p) x :=
      HigherHolder.derivative (hp x hx)
    have hf' (x : E d) (hx : x ∈ S) : ContDiffAt ℝ q (fderiv ℝ F) x :=
      HigherHolder.derivative (hf x hx)
    have hm' (j : ℕ) (hj : j ≤ q) : gap j (fderiv ℝ p) (fderiv ℝ F) z = 0 :=
      (gap_succ j p F z).symm.trans (hm (j+1) (Nat.succ_le_succ hj))
    have ht' (x : E d) (hx : x ∈ S) : gap q (fderiv ℝ p) (fderiv ℝ F) x ≤ L * diam S :=
      (gap_succ q p F x).symm.trans_le (ht x hx)
    have hd := ih (fderiv ℝ p) (fderiv ℝ F) hp' hf' hm' ht'
    intro j hj x hx
    cases j with
    | zero =>
      have h₁ (y : E d) (hy : y ∈ S) : gap 1 p F y ≤ L * diam S ^ (q+1) :=
        (gap_succ 0 p F y).trans_le (by simpa only [Nat.sub_zero] using hd 0 (Nat.zero_le _) y hy)
      have hsec := secant hs p F (fun y hy => (HigherHolder.diff (hp y hy)).self_of_nhds)
        (fun y hy => (HigherHolder.diff (hf y hy)).self_of_nhds) h₁ x hx z hz
      have hz' : p z - F z = 0 :=
        norm_eq_zero.mp ((gap_zero p F z).symm.trans (hm 0 (Nat.zero_le _)))
      rw [hz', dist_zero_right] at hsec
      rw [gap_zero, Nat.sub_zero, pow_succ, ← mul_assoc]
      exact hsec.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hx hz)
        (mul_nonneg hL (pow_nonneg diam_nonneg _)))
    | succ j =>
      rw [gap_succ, Nat.succ_sub_succ_eq_sub]
      exact hd j (Nat.le_of_succ_le_succ hj) x hx

/-- Compactness is used on the original cells, never on a set of
chosen polynomials. The constant includes order zero. -/
theorem compact_bound (hK : IsCompact K) (F : E d → V)
    (hf : ∀ x ∈ K, ContDiffAt ℝ q F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ q → ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ C := by
  induction q generalizing V with
  | zero =>
    have hc : ContinuousOn F K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro j hj x hx
    have he : j = 0 := by omega
    subst j
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
      using (hB x hx).trans (le_max_right 0 B)
  | succ q ih =>
    obtain ⟨C,hC,hd⟩ := ih (fderiv ℝ F) (fun x hx => HigherHolder.derivative (hf x hx))
    have hc : ContinuousOn F K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
    intro j hj x hx
    cases j with
    | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
        using (hB x hx).trans (le_max_right C B)
    | succ j =>
      simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
        LinearIsometryEquiv.norm_map] using
          (hd j (Nat.le_of_succ_le_succ hj) x hx).trans (le_max_left C B)

end JetEstimate

open JetEstimate

/-- The top derivative of a total-degree vector polynomial is constant
on the whole space. This includes the constant-polynomial case. -/
theorem VectorPolynomial.top_constant {p : E d → E d} (hp : VectorPolynomial q p)
    (x z : E d) : iteratedFDeriv ℝ q p x = iteratedFDeriv ℝ q p z := by
  refine highest_constant (q := q) p hp.smooth ?_ x z
  intro u v h
  ext t
  exact h (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t) (hp t)

theorem polynomialJets_of_match {p : E d → E d} {S : Set (E d)}
    (h : ∀ z ∈ S, ∃ f : E d → E d, VectorPolynomial q f ∧
      ∀ j : ℕ, j ≤ q → iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j p z) :
    PolynomialJets q p S := by
  intro z hz
  obtain ⟨f,hf,he⟩ := h z hz
  exact ⟨f,hf,he,fun x _ => hf.top_constant x z⟩

/-- One original chart. The highest derivative of p is constant,
so the only top-order error to estimate is that of F between z and x. -/
theorem model_of_matching_jets {F : E d → E d} {K S : Set (E d)} {A C L : ℝ}
    (hq : 1 ≤ q) (hc : ∀ x ∈ K, ContDiffAt ℝ q F x)
    (hL : 0 ≤ L) (hl : ∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ q F x - iteratedFDeriv ℝ q F y‖ ≤ L * dist x y)
    (hj : PolynomialJets q F K)
    (hC : 0 ≤ C) (hb : ∀ j : ℕ, j ≤ q → ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ C)
    (ha : L + C ≤ A) (hk : Bornology.IsBounded K)
    (hs : S ⊆ K) (hv : Convex ℝ S) (hne : S.Nonempty) (hd : diam S ≤ 1) :
    ModelOn F S q A (diam S) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨p,hp,hm,ht⟩ := hj z (hs hz)
  have hpc : ContDiff ℝ q p := hp.smooth.of_le le_top
  have hbS := hk.subset hs
  have htop (x : E d) (hx : x ∈ S) : gap q p F x ≤ L * diam S := by
    rw [gap,ht x (hs hx),hm q le_rfl]
    exact (hl z (hs hz) x (hs hx)).trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem hbS hz hx) hL)
  have hmatch (j : ℕ) (hjq : j ≤ q) : gap j p F z = 0 := by
    rw [gap,hm j hjq,sub_self,norm_zero]
  have he := descend (q := q) hv hbS hz hL p F (fun _ _ => hpc.contDiffAt)
    (fun x hx => hc x (hs hx)) hmatch htop
  have hLA : L ≤ A := (le_add_of_nonneg_right hC).trans ha
  refine ⟨p,hp,?_,?_,?_⟩
  · intro x hx
    have hw := he 0 (Nat.zero_le _) x hx
    rw [gap_zero,Nat.sub_zero] at hw
    rw [dist_comm,dist_eq_norm]
    exact hw.trans (mul_le_mul_of_nonneg_right hLA (pow_nonneg diam_nonneg _))
  · have h₁ : (1 : WithTop ℕ∞) ≤ (q : WithTop ℕ∞) := by exact_mod_cast hq
    refine secant hv p F (fun x _ => (hpc.of_le h₁).differentiable one_ne_zero x)
      (fun x hx => ((hc x (hs hx)).of_le h₁).differentiableAt one_ne_zero) ?_
    intro x hx
    have hw := he 1 hq x hx
    rw [Nat.add_sub_cancel] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right hLA (pow_nonneg diam_nonneg _))
  · intro j _ hjq x hx
    have hgap : gap j p F x ≤ L :=
      (he j hjq x hx).trans (mul_le_of_le_one_right hL (pow_le_one₀ diam_nonneg hd))
    calc
      _ = ‖(iteratedFDeriv ℝ j p x - iteratedFDeriv ℝ j F x) + iteratedFDeriv ℝ j F x‖ :=
        by rw [sub_add_cancel]
      _ ≤ gap j p F x + ‖iteratedFDeriv ℝ j F x‖ := norm_add_le _ _
      _ ≤ L + C := add_le_add hgap (hb j hjq x (hs hx))
      _ ≤ A := ha

/-- A single budget works for all convex children of every original
chart. The cutoff is 1 in original reference coordinates. -/
theorem taylorCharts_of_jets {R : FixedRealization Ω} (hq : 1 ≤ q)
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ q (R.mesh.T i).forward x)
    (hl : ∀ i, TopDerivativeHolder q 1 (R.mesh.T i).forward (R.mesh.T i).refCell)
    (hj : ∀ i, PolynomialJets q (R.mesh.T i).forward (R.mesh.T i).refCell) :
    TaylorCharts R q := by
  unfold TopDerivativeHolder at hl
  choose L hL htop using hl
  choose C hC hb using fun i => compact_bound (q := q) (Host.chart_ref_compact (R.mesh.T i))
    (R.mesh.T i).forward (hc i)
  let B (i : Fin R.mesh.n) := L i + C i
  have hB (i : Fin R.mesh.n) : 0 ≤ B i := add_nonneg (hL i) (hC i)
  let A := 1 + ∑ i, B i
  have ha : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => hB i))
  refine ⟨A,1,ha,zero_lt_one,?_⟩
  intro i S hs hv hne hd
  have hi : B i ≤ A :=
    (Finset.single_le_sum (f := B) (fun t _ => hB t) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine model_of_matching_jets hq (hc i) (hL i) ?_ (hj i) (hC i) (hb i) hi
    (R.mesh.T i).boundedRef hs hv hne hd
  intro x hx y hy
  simpa only [Real.rpow_one] using htop i x hx y hy

/-- At order one the tangent affine map suffices. This construction
does not require any differentiability to represent a *given* jet. -/
theorem polynomialJets_one (F : E d → E d) (K : Set (E d)) : PolynomialJets 1 F K := by
  apply polynomialJets_of_match
  intro z _
  let D := fderiv ℝ F z
  let b := F z - D z
  let p : E d → E d := fun x => b + D x
  have he : p z = F z := sub_add_cancel _ _
  have hd : fderiv ℝ p z = D := (D.hasFDerivAt.const_add b).fderiv
  refine ⟨p,?_,?_⟩
  · intro t
    exact affine_mem_totalDegree_one (b t)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t).comp D)
  · intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl|rfl
    · simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,he]
    · have hz : gap 1 p F z = 0 := by
        rw [gap_one,hd]
        change ‖D-D‖ = 0
        rw [sub_self,norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem taylorCharts_one {R : FixedRealization Ω}
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 1 (R.mesh.T i).forward x)
    (hl : ∀ i, TopDerivativeHolder 1 1 (R.mesh.T i).forward (R.mesh.T i).refCell) :
    TaylorCharts R 1 :=
  taylorCharts_of_jets (R := R) le_rfl (by simpa using hc) hl (fun _ => polynomialJets_one _ _)

/-- A polynomial on the reference cell need not have a smooth ambient
representative in the supplied mesh. Recover the vector polynomial
from the coordinate witnesses and use its derivatives for the model. -/
theorem taylorCharts_of_polynomialOn {R : FixedRealization Ω}
    (hp : R.mesh.PolynomialGeometryOn q) : TaylorCharts R q := by
  unfold MappedMesh.PolynomialGeometryOn at hp
  choose f hf he using hp
  let p (i : Fin R.mesh.n) (x : E d) : E d :=
    WithLp.toLp 2 (fun t : Fin d => f i t x)
  have hpoly (i : Fin R.mesh.n) : VectorPolynomial q (p i) := fun t => hf i t
  have heq (i : Fin R.mesh.n) (x : E d) (hx : x ∈ (R.mesh.T i).refCell) :
      (R.mesh.T i).forward x = p i x := by
    ext t
    exact he i t hx
  choose C hC hb using fun i => compact_bound (q := q) (Host.chart_ref_compact (R.mesh.T i))
    (p i) (fun _ _ => ((hpoly i).smooth.of_le le_top).contDiffAt)
  let A := 1 + ∑ i, C i
  have ha : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => hC i))
  refine ⟨A,1,ha,zero_lt_one,?_⟩
  intro i S hs _ _ _
  have hi : C i ≤ A :=
    (Finset.single_le_sum (f := C) (fun t _ => hC t) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨p i,hpoly i,?_,?_,fun j _ hj x hx => (hb i j hj x (hs hx)).trans hi⟩
  · intro x hx
    rw [heq i x (hs hx),dist_self]
    exact mul_nonneg ha.le (pow_nonneg diam_nonneg _)
  · intro x hx y hy
    rw [heq i x (hs hx),heq i y (hs hy),sub_self,sub_self,dist_self]
    exact mul_nonneg (mul_nonneg ha.le (pow_nonneg diam_nonneg _)) dist_nonneg

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
