import RitzPk.Seeds.PlanarTraceCoordinates
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev
open scoped BigOperators

@[simp] theorem lineValue_zero (k : ℕ) (t : ℝ) :
    lineValue (0 : totalDegreeSpace 1 k) t = 0 := rfl

@[simp] theorem lineValue_add {k : ℕ} (p q : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (p+q) t = lineValue p t+lineValue q t := rfl

@[simp] theorem lineValue_sub {k : ℕ} (p q : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (p-q) t = lineValue p t-lineValue q t := rfl

@[simp] theorem lineValue_smul {k : ℕ} (r : ℝ) (p : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (r • p) t = r*lineValue p t := rfl

@[simp] theorem lineConstant_add (k : ℕ) (a b : ℝ) :
    lineConstant k (a+b) = lineConstant k a+lineConstant k b := rfl

@[simp] theorem lineConstant_mul (k : ℕ) (r a : ℝ) :
    lineConstant k (r*a) = r • lineConstant k a := rfl

theorem lineEndpointAffine_add {k : ℕ} (hk : 0 < k) (a b c e : ℝ) :
    lineEndpointAffine hk (a+c) (b+e) =
      lineEndpointAffine hk a b+lineEndpointAffine hk c e := by
  apply Subtype.ext
  funext x
  change (a+c)+((b+e)-(a+c))*x 0 =
    (a+(b-a)*x 0)+(c+(e-c)*x 0)
  ring

theorem lineEndpointAffine_smul {k : ℕ} (hk : 0 < k) (r a b : ℝ) :
    lineEndpointAffine hk (r*a) (r*b) = r • lineEndpointAffine hk a b := by
  apply Subtype.ext
  funext x
  change r*a+(r*b-r*a)*x 0 = r*(a+(b-a)*x 0)
  ring

abbrev PlanarEdgeTuple (k : ℕ) :=
  totalDegreeSpace 1 k × totalDegreeSpace 1 k ×
    totalDegreeSpace 1 k × totalDegreeSpace 1 k

/-- The five literal linear compatibility constraints on F,U,V,B. -/
def planarCompatibleTuples (k : ℕ) (α : ℝ) : Submodule ℝ (PlanarEdgeTuple k) where
  carrier := {p | lineValue p.1 α = 0 ∧
    lineValue p.2.1 0 = lineValue p.1 0 ∧
    lineValue p.2.1 1 = lineValue p.2.2.1 1 ∧
    lineValue p.2.2.2 0 = lineValue p.1 1 ∧
    lineValue p.2.2.2 1 = lineValue p.2.2.1 0}
  zero_mem' := by simp
  add_mem' hp hq := by
    rcases hp with ⟨hpF,hpU,hpA,hpB,hpP⟩
    rcases hq with ⟨hqF,hqU,hqA,hqB,hqP⟩
    change lineValue (_+_) α = 0 ∧
      lineValue (_+_) 0 = lineValue (_+_) 0 ∧
      lineValue (_+_) 1 = lineValue (_+_) 1 ∧
      lineValue (_+_) 0 = lineValue (_+_) 1 ∧
      lineValue (_+_) 1 = lineValue (_+_) 0
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp only [lineValue_add,hpF,hqF,hpU,hqU,hpA,hqA,hpB,hqB,hpP,hqP,add_zero]
  smul_mem' r p hp := by
    rcases hp with ⟨hpF,hpU,hpA,hpB,hpP⟩
    change lineValue (r • _) α = 0 ∧
      lineValue (r • _) 0 = lineValue (r • _) 0 ∧
      lineValue (r • _) 1 = lineValue (r • _) 1 ∧
      lineValue (r • _) 0 = lineValue (r • _) 1 ∧
      lineValue (r • _) 1 = lineValue (r • _) 0
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp only [lineValue_smul,hpF,hpU,hpA,hpB,hpP,mul_zero]

def planarTraceTupleEquiv (k : ℕ) (α : ℝ) :
    PlanarFullTrace k α ≃ planarCompatibleTuples k α where
  toFun t := ⟨(t.F,t.U,t.V,t.B),t.anchor,t.r_match,t.a_match,t.v_match,t.p_match⟩
  invFun p := ⟨p.val.1,p.val.2.1,p.val.2.2.1,p.val.2.2.2,
    p.property.1,p.property.2.1,p.property.2.2.1,
    p.property.2.2.2.1,p.property.2.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by
    apply Subtype.ext
    rfl

instance planarFullTraceAddCommGroup (k : ℕ) (α : ℝ) :
    AddCommGroup (PlanarFullTrace k α) := (planarTraceTupleEquiv k α).addCommGroup

instance planarFullTraceModule (k : ℕ) (α : ℝ) :
    Module ℝ (PlanarFullTrace k α) := (planarTraceTupleEquiv k α).addEquiv.module ℝ

def planarTraceTupleLinearEquiv (k : ℕ) (α : ℝ) :
    PlanarFullTrace k α ≃ₗ[ℝ] planarCompatibleTuples k α :=
  (planarTraceTupleEquiv k α).addEquiv.linearEquiv ℝ

@[simp] theorem PlanarFullTrace.add_F {k : ℕ} {α : ℝ} (t s : PlanarFullTrace k α) :
    (t+s).F = t.F+s.F := rfl
@[simp] theorem PlanarFullTrace.add_U {k : ℕ} {α : ℝ} (t s : PlanarFullTrace k α) :
    (t+s).U = t.U+s.U := rfl
@[simp] theorem PlanarFullTrace.add_V {k : ℕ} {α : ℝ} (t s : PlanarFullTrace k α) :
    (t+s).V = t.V+s.V := rfl
@[simp] theorem PlanarFullTrace.add_B {k : ℕ} {α : ℝ} (t s : PlanarFullTrace k α) :
    (t+s).B = t.B+s.B := rfl
@[simp] theorem PlanarFullTrace.smul_F {k : ℕ} {α : ℝ} (r : ℝ) (t : PlanarFullTrace k α) :
    (r • t).F = r • t.F := rfl
@[simp] theorem PlanarFullTrace.smul_U {k : ℕ} {α : ℝ} (r : ℝ) (t : PlanarFullTrace k α) :
    (r • t).U = r • t.U := rfl
@[simp] theorem PlanarFullTrace.smul_V {k : ℕ} {α : ℝ} (r : ℝ) (t : PlanarFullTrace k α) :
    (r • t).V = r • t.V := rfl
@[simp] theorem PlanarFullTrace.smul_B {k : ℕ} {α : ℝ} (r : ℝ) (t : PlanarFullTrace k α) :
    (r • t).B = r • t.B := rfl

theorem PlanarFullTrace.toState_add {k : ℕ} {α : ℝ} (hk : 0 < k)
    (t s : PlanarFullTrace k α) : (t+s).toState hk = t.toState hk+s.toState hk := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Prod.ext
    · apply Subtype.ext
      change (t.U+s.U)-(t.V+s.V) = (t.U-t.V)+(s.U-s.V)
      abel
    · apply Prod.ext
      · apply Subtype.ext
        change (t.U+s.U)-lineConstant k (lineValue (t.F+s.F) 0) =
          (t.U-lineConstant k (lineValue t.F 0))+(s.U-lineConstant k (lineValue s.F 0))
        rw [lineValue_add,lineConstant_add]
        abel
      · apply Subtype.ext
        change (t.B+s.B)-lineEndpointAffine hk (lineValue (t.F+s.F) 1)
          (lineValue (t.F+s.F) 0-lineValue ((t.U+s.U)-(t.V+s.V)) 0) =
          (t.B-lineEndpointAffine hk (lineValue t.F 1)
            (lineValue t.F 0-lineValue (t.U-t.V) 0))+
          (s.B-lineEndpointAffine hk (lineValue s.F 1)
            (lineValue s.F 0-lineValue (s.U-s.V) 0))
        have hb : lineValue (t.F+s.F) 0-lineValue ((t.U+s.U)-(t.V+s.V)) 0 =
            (lineValue t.F 0-lineValue (t.U-t.V) 0)+
            (lineValue s.F 0-lineValue (s.U-s.V) 0) := by
          simp only [lineValue_add,lineValue_sub]
          ring
        rw [hb,lineValue_add,lineEndpointAffine_add]
        abel

theorem PlanarFullTrace.toState_smul {k : ℕ} {α : ℝ} (hk : 0 < k)
    (r : ℝ) (t : PlanarFullTrace k α) : (r • t).toState hk = r • t.toState hk := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Prod.ext
    · apply Subtype.ext
      change r • t.U-r • t.V = r • (t.U-t.V)
      rw [smul_sub]
    · apply Prod.ext
      · apply Subtype.ext
        change r • t.U-lineConstant k (lineValue (r • t.F) 0) =
          r • (t.U-lineConstant k (lineValue t.F 0))
        rw [lineValue_smul,lineConstant_mul,smul_sub]
      · apply Subtype.ext
        change r • t.B-lineEndpointAffine hk (lineValue (r • t.F) 1)
          (lineValue (r • t.F) 0-lineValue (r • t.U-r • t.V) 0) =
          r • (t.B-lineEndpointAffine hk (lineValue t.F 1)
            (lineValue t.F 0-lineValue (t.U-t.V) 0))
        have hb : lineValue (r • t.F) 0-lineValue (r • t.U-r • t.V) 0 =
            r*(lineValue t.F 0-lineValue (t.U-t.V) 0) := by
          simp only [lineValue_smul,lineValue_sub]
          ring
        rw [hb,lineValue_smul,lineEndpointAffine_smul,smul_sub]

/-- The complete coordinate equivalence with the inherited exact inverse.
Its linearity refers to the componentwise four-edge structure above. -/
def planarTraceLinearEquiv {k : ℕ} {α : ℝ} (hk : 0 < k) :
    PlanarFullTrace k α ≃ₗ[ℝ] PlanarState k α where
  toEquiv := planarTraceEquiv hk
  map_add' := PlanarFullTrace.toState_add hk
  map_smul' := PlanarFullTrace.toState_smul hk

@[simp] theorem planarTraceLinearEquiv_apply {k : ℕ} {α : ℝ}
    (hk : 0 < k) (t : PlanarFullTrace k α) :
    planarTraceLinearEquiv hk t = t.toState hk := rfl

@[simp] theorem planarTraceLinearEquiv_symm_apply {k : ℕ} {α : ℝ}
    (hk : 0 < k) (z : PlanarState k α) :
    (planarTraceLinearEquiv hk).symm z = planarTraceOfState hk z := rfl

/-- Every one-variable exponent is exactly one integer between 0 and k. -/
def lineExponentEquiv (k : ℕ) : Exponent 1 k ≃ Fin (k+1) where
  toFun a := a.val 0
  invFun j := ⟨fun _ : Fin 1 => j,by simpa using Nat.le_of_lt_succ j.isLt⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv j := rfl

theorem linePolynomial_finrank (k : ℕ) :
    Module.finrank ℝ (totalDegreeSpace 1 k) = k+1 := by
  rw [← (polynomialEvalEquiv 1 k).finrank_eq]
  simpa [Coefficients,Module.finrank_pi] using Fintype.card_congr (lineExponentEquiv k)

/-- An elementary split with a produced right inverse.  Kept private so
the public planar API records its actual constant and affine sections. -/
private def planarSectionSplit {V X : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X] (R : V →ₗ[ℝ] X) (s : X →ₗ[ℝ] V)
    (hs : ∀ x, R (s x) = x) : V ≃ₗ[ℝ] X × LinearMap.ker R where
  toFun v := (R v,⟨v-s (R v),by rw [LinearMap.mem_ker,map_sub,hs,sub_self]⟩)
  invFun p := s p.1+(p.2 : V)
  left_inv v := by dsimp; abel
  right_inv p := by
    have hp : R (p.2 : V) = 0 := p.2.property
    apply Prod.ext
    · change R (s p.1+(p.2 : V)) = p.1
      rw [map_add,hs,hp,add_zero]
    · apply Subtype.ext
      change (s p.1+(p.2 : V))-s (R (s p.1+(p.2 : V))) = (p.2 : V)
      rw [map_add,hs,hp,add_zero]
      abel
  map_add' u v := by
    apply Prod.ext
    · exact map_add R u v
    · apply Subtype.ext
      change (u+v)-s (R (u+v)) = (u-s (R u))+(v-s (R v))
      simp only [map_add]
      abel
  map_smul' r v := by
    apply Prod.ext
    · exact map_smul R r v
    · apply Subtype.ext
      change r • v-s (R (r • v)) = r • (v-s (R v))
      simp only [map_smul,smul_sub]

def lineConstantLinear (k : ℕ) : ℝ →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun := lineConstant k
  map_add' := lineConstant_add k
  map_smul' := lineConstant_mul k

/-- Exact splitting into the value at t and the anchored whole polynomial. -/
def lineAnchorSplitEquiv (k : ℕ) (t : ℝ) :
    totalDegreeSpace 1 k ≃ₗ[ℝ] ℝ × lineAnchor k t :=
  planarSectionSplit (lineEval k t) (lineConstantLinear k) (fun _ => rfl)

def lineEndpointEval (k : ℕ) : totalDegreeSpace 1 k →ₗ[ℝ] ℝ × ℝ :=
  (lineEval k 0).prod (lineEval k 1)

def lineEndpointSection {k : ℕ} (hk : 0 < k) :
    (ℝ × ℝ) →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun p := lineEndpointAffine hk p.1 p.2
  map_add' p q := lineEndpointAffine_add hk p.1 p.2 q.1 q.2
  map_smul' r p := lineEndpointAffine_smul hk r p.1 p.2

theorem lineEndpointSection_trace {k : ℕ} (hk : 0 < k) (p : ℝ × ℝ) :
    lineEndpointEval k (lineEndpointSection hk p) = p := by
  apply Prod.ext
  · exact lineEndpointAffine_zero hk p.1 p.2
  · exact lineEndpointAffine_one hk p.1 p.2

theorem lineEndpointEval_kernel (k : ℕ) :
    LinearMap.ker (lineEndpointEval k) =
      endpointZeroBlock k (linePoint 0) (linePoint 1) := by
  ext p
  change (lineValue p 0,lineValue p 1) = (0,0) ↔
    p.val (linePoint 0) = 0 ∧ p.val (linePoint 1) = 0
  simp only [Prod.mk.injEq,lineValue]

def lineEndpointSplitEquiv {k : ℕ} (hk : 0 < k) :
    totalDegreeSpace 1 k ≃ₗ[ℝ]
      (ℝ × ℝ) × endpointZeroBlock k (linePoint 0) (linePoint 1) := by
  rw [← lineEndpointEval_kernel k]
  exact planarSectionSplit (lineEndpointEval k) (lineEndpointSection hk)
    (lineEndpointSection_trace hk)

private theorem planar_finrank_prod (U V : Type*) [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (U × V) = Module.finrank ℝ U + Module.finrank ℝ V :=
  Module.finrank_prod

theorem lineAnchor_finrank (k : ℕ) (t : ℝ) :
    Module.finrank ℝ (lineAnchor k t) = k := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  have h := (lineAnchorSplitEquiv k t).finrank_eq
  rw [linePolynomial_finrank,planar_finrank_prod ℝ (lineAnchor k t),Module.finrank_self] at h
  omega

theorem planarEndpointBlock_finrank {k : ℕ} (hk : 0 < k) :
    Module.finrank ℝ (endpointZeroBlock k (linePoint 0) (linePoint 1)) = k-1 := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  have h := (lineEndpointSplitEquiv hk).finrank_eq
  rw [linePolynomial_finrank,planar_finrank_prod (ℝ × ℝ) (endpointZeroBlock k (linePoint 0) (linePoint 1)),
    planar_finrank_prod ℝ ℝ,Module.finrank_self] at h
  omega

instance planarStateFiniteDimensional (k : ℕ) (α : ℝ) :
    FiniteDimensional ℝ (PlanarState k α) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  unfold PlanarState lineAnchor
  infer_instance

instance planarFullTraceFiniteDimensional (k : ℕ) (α : ℝ) :
    FiniteDimensional ℝ (PlanarFullTrace k α) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  letI : FiniteDimensional ℝ (PlanarEdgeTuple k) := by
    unfold PlanarEdgeTuple
    infer_instance
  exact Module.Finite.equiv (planarTraceTupleLinearEquiv k α).symm

theorem planarState_finrank {k : ℕ} (hk : 0 < k) (α : ℝ) :
    Module.finrank ℝ (PlanarState k α) = 4*k-1 := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  unfold PlanarState
  rw [planar_finrank_prod (lineAnchor k α) (lineAnchor k 1 × lineAnchor k 0 × endpointZeroBlock k (linePoint 0) (linePoint 1)),
    planar_finrank_prod (lineAnchor k 1) (lineAnchor k 0 × endpointZeroBlock k (linePoint 0) (linePoint 1)),
    planar_finrank_prod (lineAnchor k 0) (endpointZeroBlock k (linePoint 0) (linePoint 1)),lineAnchor_finrank,
    lineAnchor_finrank,lineAnchor_finrank,
    planarEndpointBlock_finrank hk]
  omega

theorem planarFullTrace_finrank {k : ℕ} (hk : 0 < k) (α : ℝ) :
    Module.finrank ℝ (PlanarFullTrace k α) = 4*k-1 := by
  rw [(planarTraceLinearEquiv (α := α) hk).finrank_eq]
  exact planarState_finrank hk α

theorem linePoint_zero_ne_one : linePoint 0 ≠ linePoint 1 := by
  intro h
  have hh := congrArg (fun x : E 1 => x 0) h
  norm_num [linePoint] at hh

theorem planarEndpointBlock_one_eq_bot :
    endpointZeroBlock 1 (linePoint 0) (linePoint 1) = ⊥ :=
  endpointZeroBlock_one_eq_bot _ _ linePoint_zero_ne_one

/-- At degree one H vanishes as an actual polynomial, not only at the endpoints. -/
theorem planarState_H_one (α : ℝ) (z : PlanarState 1 α) :
    z.2.2.2.val = 0 := by
  exact ((Submodule.mem_bot ℝ).mp) ((le_of_eq planarEndpointBlock_one_eq_bot) z.2.2.2.property)

theorem planarFullTrace_one_shortEdge (α : ℝ) (t : PlanarFullTrace 1 α) :
    t.B = lineEndpointAffine (by decide : 0 < 1) (lineValue t.F 1)
      (lineValue t.F 0-lineValue (t.U-t.V) 0) := by
  have h := planarState_H_one α (t.toState (by decide))
  change t.B-lineEndpointAffine (by decide : 0 < 1) (lineValue t.F 1)
    (lineValue t.F 0-lineValue (t.U-t.V) 0) = 0 at h
  exact sub_eq_zero.mp h

@[simp] theorem planarFullTrace_one_finrank (α : ℝ) :
    Module.finrank ℝ (PlanarFullTrace 1 α) = 3 := by
  simpa using planarFullTrace_finrank (by decide : 0 < 1) α

end RitzPk
