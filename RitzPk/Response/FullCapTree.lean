import RitzPk.Response.TreePairing

noncomputable section
set_option autoImplicit false

namespace RitzPk
open scoped BigOperators

universe u v

/-- One full value for every ordered leaf, with no frame variables.
The lift lets the leaf and child types live in independent universes. -/
def TreeLeaves (V : Type u) (ι : Type v) : ℕ → Type (max u v)
  | 0 => ULift.{v} V
  | n+1 => ι → TreeLeaves V ι n

variable {H X V ι : Type*}
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X]
  [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- Mixed, rather than only quadratic, trace/kernel splitting for an
actual linear stationary lift. Finite cap minimization produces L. -/
theorem action_trace_kernel_split (a : RealAction V) (ha : actionSymmetric a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0) (u v : V) :
    a u v = pullAction a L (R u) (R v) +
      a (u-L (R u)) (v-L (R v)) := by
  have huv := response_pairing a R L hR hL (R u) v
  have hvu := response_pairing a R L hR hL (R v) u
  have hvu' : a u (L (R v)) = a (L (R u)) (L (R v)) := by
    calc
      a u (L (R v)) = a (L (R v)) u := ha _ _
      _ = a (L (R v)) (L (R u)) := hvu
      _ = a (L (R u)) (L (R v)) := ha _ _
  change a (L (R u)) v = a (L (R u)) (L (R v)) at huv
  simp only [pullAction_apply,map_sub,LinearMap.sub_apply,huv,hvu']
  ring

namespace ResponseFrame
variable (F : ResponseFrame H X ι)

/-- Read all frame fields, but only the complete trace of each cap. -/
def fullTreeRead (R : V →ₗ[ℝ] X) :
    {n : ℕ} → TreeField H V ι n → TreeField H X ι n
  | 0, .terminal v => .terminal (R v)
  | n+1, .frame u children => .frame u (fun i => fullTreeRead R (children i))

/-- Lift every terminal trace by the same genuine cap lift. -/
def fullTreeLift (L : X →ₗ[ℝ] V) :
    {n : ℕ} → TreeField H X ι n → TreeField H V ι n
  | 0, .terminal x => .terminal (L x)
  | n+1, .frame u children => .frame u (fun i => fullTreeLift L (children i))

def fullTreeRoot (R : V →ₗ[ℝ] X) {n : ℕ} (u : TreeField H V ι n) : X :=
  F.treeRoot (fullTreeRead R u)

/-- All matching conditions concern full quotient traces; no condition
sets an arbitrary cap-kernel component to zero. -/
def fullTreeLegal (R : V →ₗ[ℝ] X) {n : ℕ} (u : TreeField H V ι n) : Prop :=
  F.treeLegal (fullTreeRead R u)

theorem fullTreeRead_lift (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n) :
    fullTreeRead R (fullTreeLift L u) = u := by
  induction u with
  | terminal x => simp [fullTreeRead,fullTreeLift,hR]
  | frame u children ih => simp [fullTreeRead,fullTreeLift,ih]

@[simp] theorem fullTreeRoot_lift (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n) :
    F.fullTreeRoot R (fullTreeLift L u) = F.treeRoot u := by
  rw [fullTreeRoot,fullTreeRead_lift R L hR]

theorem fullTreeLegal_lift (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n)
    (hu : F.treeLegal u) : F.fullTreeLegal R (fullTreeLift L u) := by
  simpa [fullTreeLegal,fullTreeRead_lift R L hR] using hu

/-- The full terminal residual is retained in the actual trace kernel. -/
def fullTreeResidual (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) :
    {n : ℕ} → TreeField H V ι n → TreeLeaves (LinearMap.ker R) ι n
  | 0, .terminal v => ULift.up ⟨v-L (R v),by simp [LinearMap.mem_ker,map_sub,hR]⟩
  | n+1, .frame _ children => fun i => fullTreeResidual R L hR (children i)

/-- Restore every arbitrary leaf residual, leaving all full frame fields
untouched. Raw physical constants are restored by GaugeCoordinates and
RawTraceRestore when this gauge-level representation is assembled. -/
def fullTreeRestore (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V) :
    {n : ℕ} → TreeField H X ι n → TreeLeaves (LinearMap.ker R) ι n → TreeField H V ι n
  | 0, .terminal x, b => .terminal (L x + ((ULift.down b).val : V))
  | n+1, .frame u children, b => .frame u (fun i => fullTreeRestore R L (children i) (b i))

theorem fullTreeRead_restore (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n)
    (b : TreeLeaves (LinearMap.ker R) ι n) :
    fullTreeRead R (fullTreeRestore R L u b) = u := by
  induction u with
  | terminal x =>
    change TreeField.terminal (R (L x + ((ULift.down b).val : V))) = TreeField.terminal x
    rw [map_add,hR,(show R (ULift.down b).val = 0 from (ULift.down b).property),add_zero]
  | frame u children ih =>
    change TreeField.frame u (fun i => fullTreeRead R (fullTreeRestore R L (children i) (b i))) = _
    congr 1
    funext i
    exact ih i (b i)

theorem fullTreeRestore_read_residual (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H V ι n) :
    fullTreeRestore R L (fullTreeRead R u) (fullTreeResidual R L hR u) = u := by
  induction u with
  | terminal v =>
    change TreeField.terminal (L (R v)+(v-L (R v))) = TreeField.terminal v
    congr 1
    abel
  | frame u children ih =>
    change TreeField.frame u (fun i => fullTreeRestore R L (fullTreeRead R (children i))
      (fullTreeResidual R L hR (children i))) = _
    congr 1
    funext i
    exact ih i

theorem fullTreeResidual_restore (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n)
    (b : TreeLeaves (LinearMap.ker R) ι n) :
    fullTreeResidual R L hR (fullTreeRestore R L u b) = b := by
  induction u with
  | terminal x =>
    apply ULift.ext
    apply Subtype.ext
    change L x + ((ULift.down b).val : V) - L (R (L x + ((ULift.down b).val : V))) = ((ULift.down b).val : V)
    rw [map_add,hR,(show R (ULift.down b).val = 0 from (ULift.down b).property),add_zero]
    abel
  | frame u children ih =>
    funext i
    exact ih i (b i)

/-- Honest full-space bijection: condensed tree AND every cap kernel.
The projection to the first factor alone is generally noninjective. -/
def fullTreeSplitEquiv (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) (n : ℕ) :
    TreeField H V ι n ≃ TreeField H X ι n × TreeLeaves (LinearMap.ker R) ι n where
  toFun u := (fullTreeRead R u,fullTreeResidual R L hR u)
  invFun p := fullTreeRestore R L p.1 p.2
  left_inv := fullTreeRestore_read_residual R L hR
  right_inv := by
    rintro ⟨u,b⟩
    exact Prod.ext (fullTreeRead_restore R L hR u b) (fullTreeResidual_restore R L hR u b)

/-- The legal matching condition is unaffected by arbitrary cap kernels. -/
theorem fullTreeLegal_restore_iff (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x) {n : ℕ} (u : TreeField H X ι n)
    (b : TreeLeaves (LinearMap.ker R) ι n) :
    F.fullTreeLegal R (fullTreeRestore R L u b) ↔ F.treeLegal u := by
  simp only [fullTreeLegal,fullTreeRead_restore R L hR]

/-- Actual cap energy at depth zero, full frame energy at every node. -/
def fullTreePair (a : RealAction V) :
    {n : ℕ} → TreeField H V ι n → TreeField H V ι n → ℝ
  | 0, .terminal u, .terminal v => a u v
  | n+1, .frame u U, .frame v V =>
      F.bare u v + ∑ i, F.weight i * fullTreePair a (U i) (V i)

/-- Weighted energy of all leaf kernel fields, with no frame term. -/
def leafKernelPair (a : RealAction V) (R : V →ₗ[ℝ] X) :
    {n : ℕ} → TreeLeaves (LinearMap.ker R) ι n → TreeLeaves (LinearMap.ker R) ι n → ℝ
  | 0, u, v => a (ULift.down u).val (ULift.down v).val
  | n+1, u, v => ∑ i, F.weight i * leafKernelPair a R (u i) (v i)

theorem leafKernelPair_nonneg (a : RealAction V) (ha : actionPSD a) (R : V →ₗ[ℝ] X)
    (n : ℕ) (b : TreeLeaves (LinearMap.ker R) ι n) :
    0 ≤ F.leafKernelPair a R b b := by
  induction n with
  | zero => exact ha ((ULift.down b).val : V)
  | succ n ih =>
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (F.weightNonneg i) (ih (b i)))

/-- The missing full-field identity: every cap-kernel energy is present.
It becomes physical only after the actual assembly/integral bridge. -/
theorem fullTreePair_split (a : RealAction V) (ha : actionSymmetric a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0)
    {n : ℕ} (u v : TreeField H V ι n) :
    F.fullTreePair a u v = F.treePair (pullAction a L) (fullTreeRead R u) (fullTreeRead R v) +
      F.leafKernelPair a R (fullTreeResidual R L hR u) (fullTreeResidual R L hR v) := by
  induction u with
  | terminal u =>
    cases v with
    | terminal v => exact action_trace_kernel_split a ha R L hR hL u v
  | @frame n u U ih =>
    cases v with
    | frame v V =>
      simp only [fullTreePair,fullTreeRead,fullTreeResidual,leafKernelPair,treePair,
        ih,mul_add,Finset.sum_add_distrib]
      ring

theorem fullTreePair_lift (a : RealAction V) (L : X →ₗ[ℝ] V)
    {n : ℕ} (u v : TreeField H X ι n) :
    F.fullTreePair a (fullTreeLift L u) (fullTreeLift L v) = F.treePair (pullAction a L) u v := by
  induction u with
  | terminal x => cases v; rfl
  | frame u U ih =>
    cases v with
    | frame v V => simp only [fullTreeLift,fullTreePair,treePair,ih]

/-- Every full cap probe is legal in this pairing. Its kernel disappears
because the selected first field is a genuine stationary cap lift. -/
theorem fullTreePair_lift_left (a : RealAction V)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0)
    {n : ℕ} (u : TreeField H X ι n) (v : TreeField H V ι n) :
    F.fullTreePair a (fullTreeLift L u) v = F.treePair (pullAction a L) u (fullTreeRead R v) := by
  induction u with
  | terminal x =>
    cases v with
    | terminal v => exact response_pairing a R L hR hL x v
  | frame u U ih =>
    cases v with
    | frame v V => simp only [fullTreeLift,fullTreeRead,fullTreePair,treePair,ih]

theorem fullTreeEnergy_ge_condensed (a : RealAction V) (ha : actionSymmetric a) (hp : actionPSD a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0)
    {n : ℕ} (v : TreeField H V ι n) :
    F.treeEnergy (pullAction a L) (fullTreeRead R v) ≤ F.fullTreePair a v v := by
  rw [F.fullTreePair_split a ha R L hR hL,F.treePair_self]
  exact le_add_of_nonneg_right (F.leafKernelPair_nonneg a hp R n _)

/-- Complete cap-minimizing field over every trace-tree node. -/
def fullTreeMinimizer (a : RealAction V) (hp : actionPSD a) (L : X →ₗ[ℝ] V)
    (n : ℕ) (x : X) : TreeField H V ι n :=
  fullTreeLift L (F.treeMinimizer (pullAction a L) (pullAction_psd a hp L) n x)

theorem fullTreeMinimizer_legal (a : RealAction V) (hp : actionPSD a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V) (hR : ∀ x, R (L x) = x)
    (n : ℕ) (x : X) : F.fullTreeLegal R (F.fullTreeMinimizer a hp L n x) :=
  F.fullTreeLegal_lift R L hR _ (F.treeMinimizer_legal _ _ n x)

theorem fullTreeMinimizer_root (a : RealAction V) (hp : actionPSD a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V) (hR : ∀ x, R (L x) = x)
    (n : ℕ) (x : X) : F.fullTreeRoot R (F.fullTreeMinimizer a hp L n x) = x := by
  rw [fullTreeMinimizer,F.fullTreeRoot_lift R L hR,F.treeMinimizer_root]

theorem fullTreeMinimizer_energy (a : RealAction V) (hp : actionPSD a)
    (L : X →ₗ[ℝ] V) (n : ℕ) (x : X) :
    F.fullTreePair a (F.fullTreeMinimizer a hp L n x) (F.fullTreeMinimizer a hp L n x) =
      (F.responseIter (pullAction a L) (pullAction_psd a hp L) n).val x x := by
  rw [fullTreeMinimizer,F.fullTreePair_lift,F.treePair_self,F.treeMinimizer_energy]

/-- Uniform OWN core energy, distinct from the stationary/finite-field
difference estimate. The depth-zero cap is deliberately excluded. -/
theorem fullTreeMinimizer_energy_upper (a : RealAction V)
    (ha : actionSymmetric a) (hp : actionPSD a) (L : X →ₗ[ℝ] V)
    (n : ℕ) (hn : 0 < n) (x : X) :
    F.fullTreePair a (F.fullTreeMinimizer a hp L n x)
      (F.fullTreeMinimizer a hp L n x) ≤ F.upper x x := by
  rw [F.fullTreeMinimizer_energy]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (F.response_bounds _
    (F.responseIter_symm _ _ (pullAction_symm a ha L) m) _).2 x

/-- Add the exact fixed-collar quadratic energy without dropping it. -/
theorem fullTreeMinimizer_with_collar_energy_upper
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : RealAction V) (ha : actionSymmetric a) (hp : actionPSD a)
    (L : X →ₗ[ℝ] V) (collar : RealAction W) (extend : X →ₗ[ℝ] W)
    (n : ℕ) (hn : 0 < n) (x : X) :
    F.fullTreePair a (F.fullTreeMinimizer a hp L n x)
        (F.fullTreeMinimizer a hp L n x)+collar (extend x) (extend x) ≤
      F.upper x x+pullAction collar extend x x :=
  add_le_add_left (F.fullTreeMinimizer_energy_upper a ha hp L n hn x) _

/-- Minimization is over every legal cap field, including all kernels. -/
theorem fullTreeMinimizer_minimizes (a : RealAction V) (ha : actionSymmetric a) (hp : actionPSD a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0)
    (n : ℕ) (x : X) (v : TreeField H V ι n)
    (hv : F.fullTreeLegal R v) (hr : F.fullTreeRoot R v = x) :
    F.fullTreePair a (F.fullTreeMinimizer a hp L n x) (F.fullTreeMinimizer a hp L n x) ≤
      F.fullTreePair a v v := by
  rw [F.fullTreeMinimizer_energy,← hr]
  exact (F.treeEnergy_ge_response (pullAction a L) (pullAction_psd a hp L)
    (pullAction_symm a ha L) (fullTreeRead R v) hv).trans
      (F.fullTreeEnergy_ge_condensed a ha hp R L hR hL v)

/-- Full response pairing, with no cap-minimizing restriction on v. -/
theorem fullTreeMinimizer_pairing (a : RealAction V) (ha : actionSymmetric a) (hp : actionPSD a)
    (R : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] V)
    (hR : ∀ x, R (L x) = x)
    (hL : ∀ x w, R w = 0 → a (L x) w = 0)
    {n : ℕ} (x : X) (v : TreeField H V ι n) (hv : F.fullTreeLegal R v) :
    F.fullTreePair a (F.fullTreeMinimizer a hp L n x) v =
      (F.responseIter (pullAction a L) (pullAction_psd a hp L) n).val x (F.fullTreeRoot R v) := by
  rw [fullTreeMinimizer,F.fullTreePair_lift_left a R L hR hL]
  exact F.treeMinimizer_pairing _ _ (pullAction_symm a ha L) x _ hv

theorem fullTreeLift_difference (L : X →ₗ[ℝ] V) {n : ℕ} (u v : TreeField H X ι n) :
    treeDifference (fullTreeLift L u) (fullTreeLift L v) = fullTreeLift L (treeDifference u v) := by
  induction u with
  | terminal x => cases v; simp [treeDifference,fullTreeLift,map_sub]
  | frame u U ih =>
    cases v with
    | frame v V => simp only [treeDifference,fullTreeLift,ih]

/-- Both comparison fields use the same real cap lift. Their complete
difference energy is exactly the condensed tree difference energy. -/
theorem fullTreeLift_difference_energy (a : RealAction V) (L : X →ₗ[ℝ] V)
    {n : ℕ} (u v : TreeField H X ι n) :
    F.fullTreePair a (treeDifference (fullTreeLift L u) (fullTreeLift L v))
      (treeDifference (fullTreeLift L u) (fullTreeLift L v)) =
    F.treeEnergy (pullAction a L) (treeDifference u v) := by
  simp only [fullTreeLift_difference,F.fullTreePair_lift,F.treePair_self]

/-- Explicit obstruction to treating the condensed read as injective. -/
theorem fullTreeRead_terminal_kernel (R : V →ₗ[ℝ] X) (b : LinearMap.ker R) :
    fullTreeRead (H := H) (ι := ι) R (.terminal (b : V)) =
      fullTreeRead R (.terminal (0 : V)) := by
  simp only [fullTreeRead,show R (b : V) = 0 from b.property,map_zero]

end ResponseFrame
end RitzPk
