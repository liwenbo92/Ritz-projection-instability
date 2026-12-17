import RitzPk.Completion.Public.PolynomialTaylorJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Coordinate polynomials with prescribed Taylor jets

Work in the tower of spaces of bounded linear maps. A homogeneous
term of order n+1 is the contraction of the order n term of the
derivative with the increment, divided by n+1. Differentiating this
formula needs symmetry only in the last two slots. Local symmetry of
the second derivative, preserved by all later contractions, suffices.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzPk.Completion.Geometry
open Set Filter
open scoped Classical BigOperators Topology

variable {d q : ℕ}

namespace TaylorConstruction

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {x : E d} {f : E d → V}

abbrev Layer (d : ℕ) :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y], (E d → Y) → E d → E d → Y

def initial (d : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : E d → Y) (z _y : E d) : Y := g z

def contract (k : ℕ) (prev : Layer d) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : E d → Y) (z y : E d) : Y :=
  ((k : ℝ)+1)⁻¹ • prev (E d →L[ℝ] Y) (fderiv ℝ g) z y (y-z)

/-- Recurse on the order before choosing the target space. -/
def tower (d n : ℕ) : Layer d :=
  Nat.rec (motive := fun _ => Layer d) (initial d) (contract (d := d)) n

def term (n : ℕ) (g : E d → V) (z y : E d) : V :=
  tower d n V g z y

theorem term_zero (g : E d → V) (z y : E d) : term 0 g z y = g z := rfl

theorem term_succ (n : ℕ) (g : E d → V) (z y : E d) :
    term (n+1) g z y =
      ((n : ℝ)+1)⁻¹ • term n (fderiv ℝ g) z y (y-z) := rfl

def ev (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v : E d) :
    (E d →L[ℝ] V) →L[ℝ] V where
  toFun A := A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.clm_apply continuous_const

/-- Any linear identity of germs survives the iterated contractions.
The differentiability used here is finite and local at the center. -/
theorem post {n : ℕ} (hf : ContDiffAt ℝ n f x) (y : E d)
    (A B : V →L[ℝ] W) (h : A ∘ f =ᶠ[𝓝 x] B ∘ f) :
    A (term n f x y) = B (term n f x y) := by
  induction n generalizing V with
  | zero => exact h.self_of_nhds
  | succ n ih =>
    rw [term_succ,map_smul,map_smul]
    apply congrArg (fun v : W => ((n : ℝ)+1)⁻¹ • v)
    refine ih (HigherHolder.derivative hf)
      (A.comp (ev V (y-x))) (B.comp (ev V (y-x))) ?_
    have hd : fderiv ℝ (A ∘ f) =ᶠ[𝓝 x] fderiv ℝ (B ∘ f) := h.fderiv
    filter_upwards [hd,HigherHolder.diff hf] with z hz hz'
    rw [(A.hasFDerivAt.comp z hz'.hasFDerivAt).fderiv,
        (B.hasFDerivAt.comp z hz'.hasFDerivAt).fderiv] at hz
    exact congrArg (fun L : E d →L[ℝ] W => L (y-x)) hz

theorem swap_term {n : ℕ} (hf : ContDiffAt ℝ (↑(n+2 : ℕ)) f x) (y v w : E d) :
    term n (fderiv ℝ (fderiv ℝ f)) x y v w =
      term n (fderiv ℝ (fderiv ℝ f)) x y w v := by
  refine post (HigherHolder.derivative (n := n)
    (HigherHolder.derivative (n := n+1) hf)) y
    ((ev V w).comp (ev (E d →L[ℝ] V) v))
    ((ev V v).comp (ev (E d →L[ℝ] V) w)) ?_
  have hc : ContDiffAt ℝ 2 f x := hf.of_le (by exact_mod_cast show 2 ≤ n+2 by omega)
  filter_upwards [hc.eventually (fun heq => ENat.ofNat_ne_top 2 (WithTop.coe_injective heq))]
    with z hz
  exact (hz.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v w

/-- On differentiation the contribution of the differentiated
coefficient is n+1 copies of the undifferentiated coefficient. -/
theorem term_derivative {n : ℕ} (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (y : E d) :
    HasFDerivAt (term (n+1) f x) (term n (fderiv ℝ f) x y) y := by
  induction n generalizing V with
  | zero =>
    have he : term 1 f x = fun z => fderiv ℝ f x (z-x) := by
      funext z
      rw [term_succ 0,term_zero,Nat.cast_zero,zero_add,inv_one,one_smul]
    rw [he,term_zero]
    exact (fderiv ℝ f x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  | succ n ih =>
    let k := (n : ℝ)+1
    have hk : 0 < k := by unfold k; positivity
    let H := term n (fderiv ℝ (fderiv ℝ f)) x y
    let p := term (n+1) (fderiv ℝ f) x y
    have hd := ((ih (HigherHolder.derivative hf)).clm_apply
      ((hasFDerivAt_id y).sub_const x)).const_smul ((k+1)⁻¹)
    have he : term (n+2) f x = fun z => (k+1)⁻¹ • term (n+1) (fderiv ℝ f) x z (z-x) := by
      funext z
      rw [term_succ (n+1),Nat.cast_succ]
    have hD : (k+1)⁻¹ • (p.comp (ContinuousLinearMap.id ℝ (E d)) + H.flip (y-x)) = p := by
      apply ContinuousLinearMap.ext
      intro v
      change (k+1)⁻¹ • (p v + H v (y-x)) = p v
      have hp : k • p v = H (y-x) v := by
        change k • ((k⁻¹ • H (y-x)) v) = H (y-x) v
        rw [smul_apply,smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
      have hs : H v (y-x) = H (y-x) v := swap_term (n := n) hf y v (y-x)
      have hm : p v + k • p v = (k+1) • p v := by
        rw [add_smul k (1 : ℝ) (p v),one_smul,add_comm]
      rw [hs,← hp,hm,smul_smul,inv_mul_cancel₀ (show k+1 ≠ 0 by positivity),one_smul]
    rw [he]
    change HasFDerivAt _ p y
    rw [← hD]
    exact hd

def model (g : E d → V) (z : E d) : ℕ → E d → V
  | 0 => fun _ => g z
  | n+1 => fun y => model g z n y + term (n+1) g z y

theorem model_center (g : E d → V) (z : E d) (n : ℕ) :
    model g z n z = g z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [model,ih,term_succ,sub_self,map_zero,smul_zero,add_zero]

theorem model_derivative {n : ℕ} (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (y : E d) :
    HasFDerivAt (model f x (n+1)) (model (fderiv ℝ f) x n y) y := by
  induction n with
  | zero =>
    have hc : HasFDerivAt (fun _ : E d => f x) (0 : E d →L[ℝ] V) y :=
      hasFDerivAt_const (f x) y
    simpa only [zero_add] using! hc.add (term_derivative hf y)
  | succ n ih =>
    have hc : ContDiffAt ℝ (↑(n+1 : ℕ)) f x :=
      hf.of_le (by exact_mod_cast Nat.le_succ (n+1))
    exact (ih hc).add (term_derivative hf y)

theorem model_fderiv {n : ℕ} (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    fderiv ℝ (model f x (n+1)) = model (fderiv ℝ f) x n :=
  funext fun y => (model_derivative hf y).fderiv

theorem model_jet {n : ℕ} (hf : ContDiffAt ℝ n f x) (j : ℕ) (hj : j ≤ n) :
    iteratedFDeriv ℝ j (model f x n) x = iteratedFDeriv ℝ j f x := by
  induction n generalizing V j with
  | zero =>
    have he : j = 0 := by omega
    subst j
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,model_center]
  | succ n ih =>
    cases j with
    | zero => simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,model_center]
    | succ j =>
      have he := ih (HigherHolder.derivative hf) j (Nat.le_of_succ_le_succ hj)
      simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,model_fderiv hf,he]

theorem model_constant {n : ℕ} (hf : ContDiffAt ℝ n f x) (y : E d) :
    iteratedFDeriv ℝ n (model f x n) y = iteratedFDeriv ℝ n (model f x n) x := by
  induction n generalizing V with
  | zero => simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,model]
  | succ n ih =>
    have he := ih (HigherHolder.derivative hf)
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,model_fderiv hf,he]

/-- The contraction adds exactly one affine factor after expansion in
the coordinate basis. No choice of coordinates on the target is needed. -/
theorem term_mem (n : ℕ) (g : E d → V) (z : E d) (L : V →L[ℝ] ℝ) :
    (fun y => L (term n g z y)) ∈ totalDegreeSpace d n := by
  induction n generalizing V with
  | zero => exact const_mem d 0 (L (g z))
  | succ n ih =>
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hb (y : E d) : y-z = ∑ i : Fin d, (y i - z i) • b i := by
      simpa only [b,EuclideanSpace.basisFun_repr,PiLp.sub_apply] using (b.sum_repr (y-z)).symm
    have he : (fun y => L (term (n+1) g z y)) =
        ((n : ℝ)+1)⁻¹ • ∑ i : Fin d,
          (fun y => L (term n (fderiv ℝ g) z y (b i))) * (fun y : E d => y i - z i) := by
      funext y
      rw [term_succ,hb y]
      simp only [map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,Pi.mul_apply,
        smul_eq_mul,mul_comm]
    rw [he]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact totalDegree_mul_mem (ih (fderiv ℝ g) (L.comp (ev V (b i))))
      ((totalDegreeSpace d 1).sub_mem (coordinate_mem d i) (const_mem d 1 (z i)))

theorem model_mem (n : ℕ) (g : E d → V) (z : E d) (L : V →L[ℝ] ℝ) :
    (fun y => L (model g z n y)) ∈ totalDegreeSpace d n := by
  induction n with
  | zero => exact const_mem d 0 (L (g z))
  | succ n ih =>
    have he : (fun y => L (model g z (n+1) y)) =
        (fun y => L (model g z n y)) + (fun y => L (term (n+1) g z y)) := by
      funext y
      simp only [model,map_add,Pi.add_apply]
    rw [he]
    exact (totalDegreeSpace d (n+1)).add_mem (totalDegreeSpace_mono (Nat.le_succ n) ih)
      (term_mem (n+1) g z L)

theorem model_polynomial (n : ℕ) (g : E d → E d) (z : E d) :
    VectorPolynomial n (model g z n) := by
  intro i
  let L : E d →L[ℝ] ℝ :=
    { toFun := fun u => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := PiLp.continuous_apply 2 _ i }
  exact model_mem n g z L

end TaylorConstruction

open TaylorConstruction in
theorem PolynomialJets.of_contDiffAt {F : E d → E d} {K : Set (E d)}
    (hc : ∀ x ∈ K, ContDiffAt ℝ q F x) : PolynomialJets q F K := by
  intro z hz
  exact ⟨model F z q,model_polynomial q F z,model_jet (hc z hz),
    fun y _ => model_constant (hc z hz) y⟩

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
