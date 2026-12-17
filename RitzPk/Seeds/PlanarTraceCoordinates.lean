import RitzPk.Seeds.PlanarState
import RitzPk.Polynomial.SemanticExamples

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev

/-- Four oriented edge polynomials, in the order F,U,V,B. -/
structure PlanarFullTrace (k : ℕ) (α : ℝ) where
  (F U V B : totalDegreeSpace 1 k)
  anchor : lineValue F α = 0
  r_match : lineValue U 0 = lineValue F 0
  a_match : lineValue U 1 = lineValue V 1
  v_match : lineValue B 0 = lineValue F 1
  p_match : lineValue B 1 = lineValue V 0

def lineConstant (k : ℕ) (a : ℝ) : totalDegreeSpace 1 k := ⟨fun _ => a,const_mem 1 k a⟩

@[simp] theorem lineValue_constant (k : ℕ) (a t : ℝ) : lineValue (lineConstant k a) t = a := rfl

/-- Literal affine interpolant between two endpoint values. -/
def lineEndpointAffine {k : ℕ} (hk : 0 < k) (a b : ℝ) : totalDegreeSpace 1 k :=
  ⟨fun x => a+(b-a)*x 0, totalDegreeSpace_mono hk
    (affine_mem_totalDegree_one a ((b-a) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0))⟩

@[simp] theorem lineEndpointAffine_zero {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    lineValue (lineEndpointAffine hk a b) 0 = a := by simp [lineValue,linePoint,lineEndpointAffine]
@[simp] theorem lineEndpointAffine_one {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    lineValue (lineEndpointAffine hk a b) 1 = b := by
  change a+(b-a)*1 = b; ring

/-- Recover q=U−V, c=U−F(0), and the whole remaining short-edge
polynomial. In particular no interior coordinate of B is discarded. -/
def PlanarFullTrace.toState {k : ℕ} {α : ℝ} (hk : 0 < k) (t : PlanarFullTrace k α) : PlanarState k α := by
  let q := t.U-t.V
  let c := t.U-lineConstant k (lineValue t.F 0)
  let H := t.B-lineEndpointAffine hk (lineValue t.F 1) (lineValue t.F 0-lineValue q 0)
  refine (⟨t.F,t.anchor⟩,⟨q,?_⟩,⟨c,?_⟩,⟨H,?_⟩)
  · change lineValue t.U 1-lineValue t.V 1 = 0; linarith [t.a_match]
  · change lineValue t.U 0-lineValue t.F 0 = 0; linarith [t.r_match]
  · constructor
    · change lineValue t.B 0-lineValue (lineEndpointAffine hk (lineValue t.F 1) (lineValue t.F 0-lineValue q 0)) 0 = 0
      rw [lineEndpointAffine_zero,t.v_match,sub_self]
    · change lineValue t.B 1-lineValue (lineEndpointAffine hk (lineValue t.F 1) (lineValue t.F 0-lineValue q 0)) 1 = 0
      rw [lineEndpointAffine_one,t.p_match]
      change lineValue t.V 0-(lineValue t.F 0-(lineValue t.U 0-lineValue t.V 0)) = 0
      linarith [t.r_match]

def planarTraceOfState {k : ℕ} {α : ℝ} (hk : 0 < k) (z : PlanarState k α) : PlanarFullTrace k α := by
  let F := z.1.val
  let q := z.2.1.val
  let c := z.2.2.1.val
  let H := z.2.2.2.val
  let U := c+lineConstant k (lineValue F 0)
  let V := U-q
  let B := lineEndpointAffine hk (lineValue F 1) (lineValue F 0-lineValue q 0)+H
  have hf : lineValue F α = 0 := z.1.property
  have hq : lineValue q 1 = 0 := z.2.1.property
  have hc : lineValue c 0 = 0 := z.2.2.1.property
  have hH : lineValue H 0 = 0 ∧ lineValue H 1 = 0 := z.2.2.2.property
  refine ⟨F,U,V,B,hf,?_,?_,?_,?_⟩
  · change lineValue c 0+lineValue F 0 = _; rw [hc,zero_add]
  · change lineValue U 1 = lineValue U 1-lineValue q 1; rw [hq,sub_zero]
  · change lineValue (lineEndpointAffine hk (lineValue F 1) (lineValue F 0-lineValue q 0)) 0+lineValue H 0 = _
    rw [lineEndpointAffine_zero,hH.1,add_zero]
  · change lineValue (lineEndpointAffine hk (lineValue F 1) (lineValue F 0-lineValue q 0)) 1+lineValue H 1 = lineValue c 0+lineValue F 0-lineValue q 0
    rw [lineEndpointAffine_one,hH.2,hc,zero_add,add_zero]

theorem planarTraceOfState_toState {k : ℕ} {α : ℝ} (hk : 0 < k) (t : PlanarFullTrace k α) :
    planarTraceOfState hk (t.toState hk) = t := by
  cases t
  simp only [PlanarFullTrace.toState,planarTraceOfState]
  congr <;> abel

theorem planarState_toTrace_toState {k : ℕ} {α : ℝ} (hk : 0 < k) (z : PlanarState k α) :
    (planarTraceOfState hk z).toState hk = z := by
  rcases z with ⟨F,q,c,H⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Subtype.ext; change c.val+lineConstant k (lineValue F.val 0)-(c.val+lineConstant k (lineValue F.val 0)-q.val) = q.val; abel
    · apply Prod.ext
      · apply Subtype.ext; change c.val+lineConstant k (lineValue F.val 0)-lineConstant k (lineValue F.val 0) = c.val; abel
      · apply Subtype.ext
        have he : c.val+lineConstant k (lineValue F.val 0)-(c.val+lineConstant k (lineValue F.val 0)-q.val) = q.val := by abel
        simp only [PlanarFullTrace.toState,planarTraceOfState,he]
        abel

def planarTraceEquiv {k : ℕ} {α : ℝ} (hk : 0 < k) : PlanarFullTrace k α ≃ PlanarState k α where
  toFun := PlanarFullTrace.toState hk
  invFun := planarTraceOfState hk
  left_inv := planarTraceOfState_toState hk
  right_inv := planarState_toTrace_toState hk

/-- Pointwise algebra underlying the exact strip norm. The later
weighted-Jacobi norm calculation uses this equality and the leading
coefficient, not an assumed independent short-edge minimization. -/
theorem strip_diagonal_square (t a b q p : ℝ)
    (hq : q=(1-t)*a+t*b) (hp : p=b-a) :
    (1-t)*a^2+t*b^2=q^2+t*(1-t)*p^2 := by rw [hq,hp]; ring

theorem strip_diagonal_reconstruct (t q p : ℝ) :
    (1-t)*(q-t*p)+t*(q+(1-t)*p)=q ∧ (q+(1-t)*p)-(q-t*p)=p := by constructor <;> ring

end RitzPk
