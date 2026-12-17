import RitzPk.Response.StationaryTree
import RitzPk.Response.RelativeConvergence

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [Fintype ι]
namespace ResponseFrame
variable (F : ResponseFrame H X ι)

/-- Componentwise affine variations keep *every* node and terminal trace. -/
def treeVariation (t : ℝ) : {n : ℕ} → TreeField H X ι n → TreeField H X ι n → TreeField H X ι n
  | 0, .terminal x, .terminal y => .terminal (x+t • y)
  | n+1, .frame u U, .frame v V => .frame (u+t • v) (fun i => treeVariation t (U i) (V i))

def treeDifference : {n : ℕ} → TreeField H X ι n → TreeField H X ι n → TreeField H X ι n
  | 0, .terminal x, .terminal y => .terminal (x-y)
  | n+1, .frame u U, .frame v V => .frame (u-v) (fun i => treeDifference (U i) (V i))

def treePair (C : RealAction X) : {n : ℕ} → TreeField H X ι n → TreeField H X ι n → ℝ
  | 0, .terminal x, .terminal y => C x y
  | n+1, .frame u U, .frame v V => F.bare u v + ∑ i, F.weight i * treePair C (U i) (V i)

@[simp] theorem treeRoot_variation (t : ℝ) {n : ℕ} (u v : TreeField H X ι n) :
    F.treeRoot (treeVariation t u v) = F.treeRoot u + t • F.treeRoot v := by
  cases u <;> cases v <;> simp [treeVariation,treeRoot,map_add,map_smul]

@[simp] theorem treeRoot_difference {n : ℕ} (u v : TreeField H X ι n) :
    F.treeRoot (treeDifference u v) = F.treeRoot u-F.treeRoot v := by
  cases u <;> cases v <;> simp [treeDifference,treeRoot,map_sub]

theorem treeLegal_variation (t : ℝ) {n : ℕ} (u v : TreeField H X ι n)
    (hu : F.treeLegal u) (hv : F.treeLegal v) : F.treeLegal (treeVariation t u v) := by
  induction u with
  | terminal x => cases v; trivial
  | @frame n a U ih =>
    cases v with
    | frame b V =>
      intro i
      refine ⟨ih i (V i) (hu i).1 (hv i).1,?_⟩
      rw [F.treeRoot_variation,(hu i).2,(hv i).2,map_add,map_smul]

theorem treeLegal_difference {n : ℕ} (u v : TreeField H X ι n)
    (hu : F.treeLegal u) (hv : F.treeLegal v) : F.treeLegal (treeDifference u v) := by
  induction u with
  | terminal x => cases v; trivial
  | @frame n a U ih =>
    cases v with
    | frame b V =>
      intro i
      refine ⟨ih i (V i) (hu i).1 (hv i).1,?_⟩
      rw [F.treeRoot_difference,(hu i).2,(hv i).2,map_sub]

theorem treePair_self (C : RealAction X) {n : ℕ} (u : TreeField H X ι n) :
    F.treePair C u u = F.treeEnergy C u := by
  induction u with
  | terminal x => rfl
  | frame a U ih => simp only [treePair,treeEnergy,ih]

theorem treeEnergy_nonneg (C : RealAction X) (hC : actionPSD C) {n : ℕ} (u : TreeField H X ι n) :
    0 ≤ F.treeEnergy C u := by
  induction u with
  | terminal x => exact hC x
  | frame a U ih =>
    exact add_nonneg (actionPositive_psd _ F.barePos a)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (F.weightNonneg i) (ih i)))

theorem treePair_variation_right (C : RealAction X) (t : ℝ) {n : ℕ} (u v w : TreeField H X ι n) :
    F.treePair C u (treeVariation t v w) = F.treePair C u v+t*F.treePair C u w := by
  induction u with
  | terminal x => cases v; cases w; simp [treePair,treeVariation,map_add,map_smul,smul_eq_mul]
  | @frame n a U ih =>
    cases v with
    | frame b V =>
      cases w with
      | frame c W =>
        simp only [treePair,treeVariation,map_add,map_smul,smul_eq_mul,ih]
        simp_rw [mul_add,← mul_assoc, mul_comm _ t, mul_assoc]
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        ring

theorem treePair_difference_right (C : RealAction X) {n : ℕ} (u v w : TreeField H X ι n) :
    F.treePair C u (treeDifference v w) = F.treePair C u v-F.treePair C u w := by
  induction u with
  | terminal x => cases v; cases w; simp [treePair,treeDifference,map_sub]
  | @frame n a U ih =>
    cases v with
    | frame b V =>
      cases w with
      | frame c W =>
        simp only [treePair,treeDifference,map_sub,ih,mul_sub,Finset.sum_sub_distrib]
        ring

theorem treePair_symm (C : RealAction X) (hC : actionSymmetric C) {n : ℕ} (u v : TreeField H X ι n) :
    F.treePair C u v = F.treePair C v u := by
  induction u with
  | terminal x => cases v with | terminal y => exact hC x y
  | @frame n a U ih =>
    cases v with
    | frame b V => simp only [treePair,F.bareSymm a b,ih]

theorem treeEnergy_variation (C : RealAction X) (hC : actionSymmetric C) (t : ℝ) {n : ℕ}
    (u v : TreeField H X ι n) :
    F.treeEnergy C (treeVariation t u v) = F.treeEnergy C u+2*t*F.treePair C u v+t^2*F.treeEnergy C v := by
  rw [← F.treePair_self, F.treePair_variation_right, F.treePair_symm C hC (treeVariation t u v) u,
    F.treePair_symm C hC (treeVariation t u v) v, F.treePair_variation_right,F.treePair_variation_right,
    F.treePair_symm C hC v u,F.treePair_self,F.treePair_self]
  ring

/-- Euler equation for the whole finite tree, by both signs of a genuine
root-zero variation, without assuming stationarity of a chosen span. -/
theorem treeMinimizer_stationary (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (n : ℕ) (x : X) (w : TreeField H X ι n) (hw : F.treeLegal w) (hz : F.treeRoot w = 0) :
    F.treePair C (F.treeMinimizer C hC n x) w = 0 := by
  let u := F.treeMinimizer C hC n x
  apply variation_linear_zero (F.treeEnergy_nonneg C hC w)
  intro t
  have hr : F.treeRoot (treeVariation t u w) = x := by
    rw [F.treeRoot_variation,F.treeMinimizer_root,hz,smul_zero,add_zero]
  have h := F.treeMinimizer_minimizes C hC hs n x (treeVariation t u w)
    (F.treeLegal_variation t u w (F.treeMinimizer_legal C hC n x) hw) hr
  change F.treeEnergy C u ≤ _ at h
  rw [F.treeEnergy_variation C hs] at h
  linarith

theorem treeMinimizer_pythagoras (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (n : ℕ) (x : X) (v : TreeField H X ι n) (hv : F.treeLegal v) (hr : F.treeRoot v = x) :
    F.treeEnergy C v - F.treeEnergy C (F.treeMinimizer C hC n x) =
      F.treeEnergy C (treeDifference v (F.treeMinimizer C hC n x)) := by
  let u := F.treeMinimizer C hC n x
  have hzero : F.treeRoot (treeDifference v u) = 0 := by rw [F.treeRoot_difference,hr,F.treeMinimizer_root,sub_self]
  have h := F.treeMinimizer_stationary C hC hs n x _ (F.treeLegal_difference v u hv (F.treeMinimizer_legal C hC n x)) hzero
  change F.treePair C u (treeDifference v u) = 0 at h
  rw [F.treePair_difference_right,F.treePair_self] at h
  have hd : F.treeEnergy C (treeDifference v u) = F.treeEnergy C v-2*F.treePair C u v+F.treeEnergy C u := by
    rw [← F.treePair_self,F.treePair_difference_right,F.treePair_symm C hs (treeDifference v u) v,
      F.treePair_symm C hs (treeDifference v u) u,F.treePair_difference_right,F.treePair_difference_right,
      F.treePair_symm C hs v u,F.treePair_self,F.treePair_self]
    ring
  change F.treeEnergy C v-F.treeEnergy C u = _
  linarith

/-- Complete root pairing at every depth. Proof uses induction on the
entire probe, then the finite frame's actual Euler equation. -/
theorem treeMinimizer_pairing (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    {n : ℕ} (x : X) (v : TreeField H X ι n) (hv : F.treeLegal v) :
    F.treePair C (F.treeMinimizer C hC n x) v =
      (F.responseIter C hC n).val x (F.treeRoot v) := by
  induction v generalizing x with
  | terminal y => rfl
  | @frame n a V ih =>
    let A := F.responseIter C hC n
    change F.bare (F.lift A.val A.property x) a +
      (∑ i, F.weight i * F.treePair C (F.treeMinimizer C hC n (F.child i (F.lift A.val A.property x))) (V i)) =
        F.response A.val A.property x (F.root a)
    have hh (i : ι) := ih i (F.child i (F.lift A.val A.property x)) (hv i).1
    have hh' (i : ι) : F.treePair C (F.treeMinimizer C hC n (F.child i (F.lift A.val A.property x))) (V i) =
        A.val (F.child i (F.lift A.val A.property x)) (F.child i a) := by
      rw [hh i,(hv i).2]
    simp_rw [hh']
    rw [← F.loaded_apply]
    exact response_pairing (F.loaded A.val) F.root (F.lift A.val A.property)
      (F.lift_trace _ _) (fun y w hw => finiteFibreLift_stationary _ _ _ _ y w hw) x a

theorem stationaryTree_difference_bound (S : F.FixedResponse) (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ x, C x x ≤ c*S.S x x) (n : ℕ) (x : X) :
    F.treeEnergy C (treeDifference (F.stationaryTree S n x) (F.treeMinimizer C hC n x)) ≤ c*θ^n*S.S x x := by
  rw [← F.treeMinimizer_pythagoras C hC hs n x _ (F.stationaryTree_legal S n x) (F.stationaryTree_root S n x)]
  exact F.stationaryTree_energy_gap S θ c hθ hθ1 hc hfloor C hC hs hdom n x

end ResponseFrame
end RitzPk
