import RitzPk.Response.FullCapTree
import RitzPk.Response.ActionComparison
import RitzPk.Response.WordEnumeration

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Caps
open Filter
open scoped BigOperators Topology

variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι]

abbrev LeafVector (X ι : Type*) (n : ℕ) := Word ι n → X

/-- Literal ordered leaf read. First traverse w(0), then its tail. -/
def leafRead : {n : ℕ} → TreeField H X ι n → LeafVector X ι n
  | 0, .terminal x => fun _ => x
  | n+1, .frame _ children => fun w =>
      leafRead (children (w 0)) (fun j => w j.succ)

theorem leafRead_variation (t : ℝ) {n : ℕ} (u v : TreeField H X ι n) :
    leafRead (ResponseFrame.treeVariation t u v) = leafRead u+t • leafRead v := by
  induction u with
  | terminal x => cases v; rfl
  | frame a U ih =>
      cases v with
      | frame b V =>
          funext w
          exact congrFun (ih (w 0) (V (w 0))) (fun j => w j.succ)

theorem leafRead_difference {n : ℕ} (u v : TreeField H X ι n) :
    leafRead (ResponseFrame.treeDifference u v) = leafRead u-leafRead v := by
  induction u with
  | terminal x => cases v; rfl
  | frame a U ih =>
      cases v with
      | frame b V =>
          funext w
          exact congrFun (ih (w 0) (V (w 0))) (fun j => w j.succ)

variable (F : ResponseFrame H X ι)

/-- The stationary product storage, with the physical word weights. -/
def leafForm (S : RealAction X) (n : ℕ) : RealAction (LeafVector X ι n) :=
  ∑ w : Word ι n, wordWeight F.weight w • pullAction S (LinearMap.proj w)

theorem leafForm_apply (S : RealAction X) (n : ℕ) (u v : LeafVector X ι n) :
    leafForm F S n u v = ∑ w : Word ι n, wordWeight F.weight w*S (u w) (v w) := by
  simp [leafForm,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem leafForm_symm (S : RealAction X) (hS : actionSymmetric S) (n : ℕ) :
    actionSymmetric (leafForm F S n) := by
  intro u v
  rw [leafForm_apply,leafForm_apply]
  exact Finset.sum_congr rfl (fun w _ => congrArg (fun z => wordWeight F.weight w*z) (hS (u w) (v w)))

theorem leafForm_psd (S : RealAction X) (hS : actionPSD S) (n : ℕ) :
    actionPSD (leafForm F S n) := by
  intro u
  rw [leafForm_apply]
  exact Finset.sum_nonneg (fun w _ => mul_nonneg
    (Finset.prod_nonneg (fun j _ => F.weightNonneg (w j))) (hS (u w)))

theorem leafForm_succ (S : RealAction X) (n : ℕ) (u v : LeafVector X ι (n+1)) :
    leafForm F S (n+1) u v = ∑ i, F.weight i*
      leafForm F S n (fun w => u (Fin.cons i w)) (fun w => v (Fin.cons i w)) := by
  classical
  let e : Word ι (n+1) ≃ ι × Word ι n := (Fin.consEquiv (fun _ : Fin (n+1) => ι)).symm
  rw [leafForm_apply]
  calc
    _ = ∑ p : ι × Word ι n,
        F.weight p.1*(wordWeight F.weight p.2*S (u (Fin.cons p.1 p.2)) (v (Fin.cons p.1 p.2))) := by
      apply Fintype.sum_equiv e
      intro w
      change wordWeight F.weight w*S (u w) (v w) =
        F.weight (w 0)*(wordWeight F.weight (fun j => w j.succ)*
          S (u (Fin.cons (w 0) (fun j => w j.succ)))
            (v (Fin.cons (w 0) (fun j => w j.succ))))
      have hw : Fin.cons (w 0) (fun j => w j.succ)=w := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      rw [wordWeight_cons,hw]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [leafForm_apply,Finset.mul_sum]

/-- Complete terminal substitution, including mixed pairings. -/
theorem treePair_terminal (S : RealAction X) {n : ℕ} (u v : TreeField H X ι n) :
    F.treePair S u v = F.treePair 0 u v+leafForm F S n (leafRead u) (leafRead v) := by
  induction u with
  | terminal x =>
      cases v with
      | terminal y => simp [leafForm_apply,leafRead,wordWeight,ResponseFrame.treePair]
  | @frame n a U ih =>
      cases v with
      | frame b V =>
          rw [leafForm_succ]
          simp only [ResponseFrame.treePair,ih,leafRead,Fin.cons_zero,Fin.cons_succ,
            mul_add,Finset.sum_add_distrib]
          ring

theorem leafForm_read_self (S : RealAction X) {n : ℕ} (u : TreeField H X ι n) :
    leafForm F S n (leafRead u) (leafRead u) = F.treeLeafEnergy S u := by
  induction u with
  | terminal x => simp [leafForm_apply,leafRead,wordWeight,ResponseFrame.treeLeafEnergy]
  | @frame n a U ih =>
      rw [leafForm_succ]
      simp only [leafRead,Fin.cons_zero,Fin.cons_succ,ih,ResponseFrame.treeLeafEnergy]

def coupledPair {n : ℕ} (C : RealAction (LeafVector X ι n))
    (u v : TreeField H X ι n) : ℝ :=
  F.treePair 0 u v+C (leafRead u) (leafRead v)

def coupledEnergy {n : ℕ} (C : RealAction (LeafVector X ι n))
    (u : TreeField H X ι n) : ℝ := coupledPair F C u u

theorem coupledPair_symm {n : ℕ} (C : RealAction (LeafVector X ι n))
    (hC : actionSymmetric C) (u v : TreeField H X ι n) :
    coupledPair F C u v = coupledPair F C v u := by
  rw [coupledPair,coupledPair,F.treePair_symm 0 ResponseFrame.zeroSymm,hC]

theorem coupledPair_variation {n : ℕ} (C : RealAction (LeafVector X ι n))
    (t : ℝ) (u v w : TreeField H X ι n) :
    coupledPair F C u (ResponseFrame.treeVariation t v w) =
      coupledPair F C u v+t*coupledPair F C u w := by
  simp only [coupledPair,F.treePair_variation_right,leafRead_variation,map_add,map_smul,
    smul_eq_mul]
  ring

theorem coupledPair_difference {n : ℕ} (C : RealAction (LeafVector X ι n))
    (u v w : TreeField H X ι n) :
    coupledPair F C u (ResponseFrame.treeDifference v w) =
      coupledPair F C u v-coupledPair F C u w := by
  simp only [coupledPair,F.treePair_difference_right,leafRead_difference,map_sub]
  ring

theorem coupledEnergy_nonneg {n : ℕ} (C : RealAction (LeafVector X ι n))
    (hC : actionPSD C) (u : TreeField H X ι n) : 0 ≤ coupledEnergy F C u := by
  unfold coupledEnergy coupledPair
  rw [F.treePair_self]
  exact add_nonneg (F.treeEnergy_nonneg 0 ResponseFrame.zeroPSD u) (hC _)

theorem coupledEnergy_variation {n : ℕ} (C : RealAction (LeafVector X ι n))
    (hC : actionSymmetric C) (t : ℝ) (u v : TreeField H X ι n) :
    coupledEnergy F C (ResponseFrame.treeVariation t u v) =
      coupledEnergy F C u+2*t*coupledPair F C u v+t^2*coupledEnergy F C v := by
  unfold coupledEnergy
  rw [coupledPair_variation,coupledPair_symm F C hC (ResponseFrame.treeVariation t u v) u,
    coupledPair_symm F C hC (ResponseFrame.treeVariation t u v) v,
    coupledPair_variation,coupledPair_variation,coupledPair_symm F C hC v u]
  ring

/-- Every compatible recursive field is an admissible competitor. This
does not claim an arbitrary abstract C has a physical realizing cap. -/
def Minimizes {n : ℕ} (C : RealAction (LeafVector X ι n)) (x : X)
    (v : TreeField H X ι n) : Prop :=
  F.treeLegal v ∧ F.treeRoot v=x ∧ ∀ w, F.treeLegal w → F.treeRoot w=x →
    coupledEnergy F C v ≤ coupledEnergy F C w

theorem minimizer_stationary {n : ℕ} (C : RealAction (LeafVector X ι n))
    (hCs : actionSymmetric C) (hCp : actionPSD C) (x : X) (v : TreeField H X ι n)
    (hv : Minimizes F C x v) (w : TreeField H X ι n)
    (hw : F.treeLegal w) (hz : F.treeRoot w=0) : coupledPair F C v w=0 := by
  apply variation_linear_zero (coupledEnergy_nonneg F C hCp w)
  intro t
  have hr : F.treeRoot (ResponseFrame.treeVariation t v w)=x := by
    rw [F.treeRoot_variation,hv.2.1,hz,smul_zero,add_zero]
  have h := hv.2.2 _ (F.treeLegal_variation t v w hv.1 hw) hr
  rw [coupledEnergy_variation F C hCs] at h
  linarith

theorem minimizer_pythagoras {n : ℕ} (C : RealAction (LeafVector X ι n))
    (hCs : actionSymmetric C) (hCp : actionPSD C) (x : X) (v u : TreeField H X ι n)
    (hv : Minimizes F C x v) (hu : F.treeLegal u) (hr : F.treeRoot u=x) :
    coupledEnergy F C (ResponseFrame.treeDifference u v)=
      coupledEnergy F C u-coupledEnergy F C v := by
  have hz : F.treeRoot (ResponseFrame.treeDifference u v)=0 := by
    rw [F.treeRoot_difference,hr,hv.2.1,sub_self]
  have ho := minimizer_stationary F C hCs hCp x v hv
    (ResponseFrame.treeDifference u v) (F.treeLegal_difference u v hu hv.1) hz
  rw [coupledPair_difference] at ho
  have he : coupledEnergy F C (ResponseFrame.treeDifference u v)=
      coupledEnergy F C u-2*coupledPair F C v u+coupledEnergy F C v := by
    unfold coupledEnergy
    rw [coupledPair_difference,coupledPair_symm F C hCs (ResponseFrame.treeDifference u v) u,
      coupledPair_symm F C hCs (ResponseFrame.treeDifference u v) v,
      coupledPair_difference,coupledPair_difference,coupledPair_symm F C hCs u v]
    ring
  change coupledPair F C v u-coupledEnergy F C v=0 at ho
  linarith

theorem stationaryTree_eq_minimizer (S : F.FixedResponse) (n : ℕ) (x : X) :
    F.stationaryTree S n x=F.treeMinimizer S.S S.psd n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      dsimp only [ResponseFrame.stationaryTree,ResponseFrame.treeMinimizer]
      have hA : F.responseIter S.S S.psd n = ⟨S.S,S.psd⟩ := Subtype.ext (F.responseIter_fixed S n)
      have hl := congrArg (fun B : {B : RealAction X // actionPSD B} => F.lift B.val B.property) hA
      change F.lift (F.responseIter S.S S.psd n).val _ = F.lift S.S S.psd at hl
      erw [hl]
      simp only [ih,ResponseFrame.transfer,LinearMap.comp_apply]

/-- Exact weighted residual against every legal full frame probe.
No response estimate, singular inverse or field estimate is a premise. -/
theorem stationary_residual (S : F.FixedResponse) {n : ℕ}
    (C : RealAction (LeafVector X ι n)) (x : X) (v : TreeField H X ι n)
    (hv : F.treeLegal v) :
    coupledPair F C (F.stationaryTree S n x) v = S.S x (F.treeRoot v)+
      (C-leafForm F S.S n) (leafRead (F.stationaryTree S n x)) (leafRead v) := by
  have hs : F.treePair S.S (F.stationaryTree S n x) v=S.S x (F.treeRoot v) := by
    rw [stationaryTree_eq_minimizer,F.treeMinimizer_pairing S.S S.psd S.symm x v hv,
      F.responseIter_fixed S n]
  rw [treePair_terminal F S.S] at hs
  simp only [coupledPair,LinearMap.sub_apply]
  linarith

theorem stationary_loaded_upper (S : F.FixedResponse) (theta c : ℝ)
    (htheta : 0 ≤ theta) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x) {n : ℕ}
    (C : RealAction (LeafVector X ι n))
    (hdom : ∀ y, C y y ≤ c*leafForm F S.S n y y) (x : X) :
    coupledEnergy F C (F.stationaryTree S n x) ≤
      (1+(c-1)*theta^n)*S.S x x := by
  have he := stationary_residual F S C x (F.stationaryTree S n x)
    (F.stationaryTree_legal S n x)
  rw [F.stationaryTree_root] at he
  have hleaf := F.stationaryTree_leaf_decay S theta htheta hfloor n x
  rw [← leafForm_read_self F S.S] at hleaf
  have hmul := mul_le_mul_of_nonneg_left hleaf (sub_nonneg.mpr hc)
  have hC := hdom (leafRead (F.stationaryTree S n x))
  change coupledEnergy F C (F.stationaryTree S n x) =
    S.S x x+(C (leafRead (F.stationaryTree S n x)) (leafRead (F.stationaryTree S n x))-
      leafForm F S.S n (leafRead (F.stationaryTree S n x)) (leafRead (F.stationaryTree S n x))) at he
  nlinarith

/-- The zero-load lower bracket applies to EVERY legal field, even when
the nonnegative terminal load couples different leaves. -/
theorem coupled_lower (S : F.FixedResponse) (theta : ℝ)
    (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x) {n : ℕ}
    (C : RealAction (LeafVector X ι n)) (hC : actionPSD C)
    (x : X) (v : TreeField H X ι n) (hv : F.treeLegal v) (hr : F.treeRoot v=x) :
    (1-theta^n)*S.S x x ≤ coupledEnergy F C v := by
  have hlow := (F.responseIter_bracket S theta 1 htheta htheta1 (by norm_num) hfloor
    0 ResponseFrame.zeroPSD ResponseFrame.zeroSymm
    (fun y => by simpa using S.psd y) n x).1
  have hmin := F.treeEnergy_ge_response 0 ResponseFrame.zeroPSD ResponseFrame.zeroSymm v hv
  rw [hr] at hmin
  apply (hlow.trans hmin).trans
  change F.treeEnergy 0 v ≤ F.treePair 0 v v+C (leafRead v) (leafRead v)
  rw [F.treePair_self]
  exact le_add_of_nonneg_right (hC _)

/-- Whole-form domination gives the full response bracket and the energy
of the SAME actual minimizing field difference. The proof never replaces
the coupled load by separately chosen diagonal leaves. -/
theorem coupled_comparison (S : F.FixedResponse) (theta c : ℝ)
    (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x) {n : ℕ}
    (C : RealAction (LeafVector X ι n)) (hCs : actionSymmetric C) (hCp : actionPSD C)
    (hdom : ∀ y, C y y ≤ c*leafForm F S.S n y y)
    (x : X) (v : TreeField H X ι n) (hv : Minimizes F C x v) :
    (1-theta^n)*S.S x x ≤ coupledEnergy F C v ∧
    coupledEnergy F C v ≤ (1+(c-1)*theta^n)*S.S x x ∧
    coupledEnergy F C (ResponseFrame.treeDifference (F.stationaryTree S n x) v) ≤
      c*theta^n*S.S x x := by
  have hlow := coupled_lower F S theta htheta htheta1 hfloor C hCp x v hv.1 hv.2.1
  have hupper := stationary_loaded_upper F S theta c htheta hc hfloor C hdom x
  have hmin := hv.2.2 _ (F.stationaryTree_legal S n x) (F.stationaryTree_root S n x)
  have hpy := minimizer_pythagoras F C hCs hCp x v (F.stationaryTree S n x) hv
    (F.stationaryTree_legal S n x) (F.stationaryTree_root S n x)
  exact ⟨hlow,hmin.trans hupper,by rw [hpy]; nlinarith⟩

/-- Coupled terminal forms can vary with depth, but their WHOLE-form
domination constant is fixed first. Convergence concerns actual attained
minimum values, not a virtual response substituted for those minima. -/
theorem coupled_response_tendsto (S : F.FixedResponse) (c : ℝ) (hc : 1 ≤ c)
    (C : ∀ n, RealAction (LeafVector X ι n))
    (hCs : ∀ n, actionSymmetric (C n)) (hCp : ∀ n, actionPSD (C n))
    (hdom : ∀ n y, C n y y ≤ c*leafForm F S.S n y y)
    (x : X) (v : ∀ n, TreeField H X ι n) (hv : ∀ n, Minimizes F (C n) x (v n)) :
    Tendsto (fun n => coupledEnergy F (C n) (v n)) atTop (𝓝 (S.S x x)) := by
  obtain ⟨theta,htheta,htheta1,hfloor⟩ := F.fixedFloor_exists S
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one htheta.le htheta1
  have hl : Tendsto (fun n => (1-theta^n)*S.S x x) atTop (𝓝 (S.S x x)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hp).mul_const (S.S x x)
  have hu : Tendsto (fun n => (1+(c-1)*theta^n)*S.S x x) atTop (𝓝 (S.S x x)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (hp.const_mul (c-1))).mul_const (S.S x x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (coupled_comparison F S theta c htheta.le htheta1.le hc hfloor
      (C n) (hCs n) (hCp n) (hdom n) x (v n) (hv n)).1)
    (fun n => (coupled_comparison F S theta c htheta.le htheta1.le hc hfloor
      (C n) (hCs n) (hCp n) (hdom n) x (v n) (hv n)).2.1)

theorem coupled_response_error (S : F.FixedResponse) (theta c : ℝ)
    (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x) {n : ℕ}
    (C : RealAction (LeafVector X ι n)) (hCs : actionSymmetric C) (hCp : actionPSD C)
    (hdom : ∀ y, C y y ≤ c*leafForm F S.S n y y)
    (x : X) (v : TreeField H X ι n) (hv : Minimizes F C x v) :
    |coupledEnergy F C v-S.S x x| ≤ max 1 (c-1)*theta^n*S.S x x := by
  obtain ⟨hl,hu,he⟩ := coupled_comparison F S theta c htheta htheta1 hc hfloor C hCs hCp hdom x v hv
  have hp : 0 ≤ theta^n*S.S x x := mul_nonneg (pow_nonneg htheta n) (S.psd x)
  have hleft := mul_le_mul_of_nonneg_right (le_max_left 1 (c-1)) hp
  have hright := mul_le_mul_of_nonneg_right (le_max_right 1 (c-1)) hp
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Product caps are a specialization of the literal coupled form. -/
theorem coupled_product (C : RealAction X) {n : ℕ} (u v : TreeField H X ι n) :
    coupledPair F (leafForm F C n) u v=F.treePair C u v :=
  (treePair_terminal F C u v).symm

theorem product_minimizes (C : RealAction X) (hCs : actionSymmetric C) (hCp : actionPSD C)
    (n : ℕ) (x : X) : Minimizes F (leafForm F C n) x (F.treeMinimizer C hCp n x) := by
  refine ⟨F.treeMinimizer_legal C hCp n x,F.treeMinimizer_root C hCp n x,?_⟩
  intro w hw hr
  simp only [coupledEnergy,coupled_product,F.treePair_self]
  exact F.treeMinimizer_minimizes C hCp hCs n x w hw hr

/-- A singular product cap has ordinary response convergence without
ever being inverted. The positive stationary quotient is unchanged. -/
theorem responseIter_tendsto (S : F.FixedResponse) (C : RealAction X)
    (hCs : actionSymmetric C) (hCp : actionPSD C) (x : X) :
    Tendsto (fun n => (F.responseIter C hCp n).val x x) atTop (𝓝 (S.S x x)) := by
  obtain ⟨c,hc,hdom⟩ := F.fixed_capDomination_exists S C
  apply (coupled_response_tendsto F S c hc (fun n => leafForm F C n)
    (fun n => leafForm_symm F C hCs n) (fun n => leafForm_psd F C hCp n)
    (fun n y => by
      simp only [leafForm_apply,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      have hw0 : 0 ≤ wordWeight F.weight w := Finset.prod_nonneg (fun j _ => F.weightNonneg (w j))
      have h := mul_le_mul_of_nonneg_left (hdom (y w)) hw0
      simpa only [mul_assoc,mul_left_comm] using h)
    x (fun n => F.treeMinimizer C hCp n x)
    (fun n => product_minimizes F C hCs hCp n x)).congr
  intro n
  simp only [coupledEnergy,coupled_product,F.treePair_self,F.treeMinimizer_energy]

/-- Uniqueness among all nonnegative fixed responses follows from the
actual product-cap iteration and polarization. -/
theorem fixedResponse_unique (S T : F.FixedResponse) : S.S=T.S := by
  have hdiag (x : X) : T.S x x=S.S x x := by
    have h := responseIter_tendsto F S T.S T.symm T.psd x
    simp only [F.responseIter_fixed T] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  ext x y
  have hxy := hdiag (x+y)
  simp only [map_add,LinearMap.add_apply] at hxy
  rw [T.symm y x,S.symm y x,hdiag x,hdiag y] at hxy
  linarith

section FullCap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Whole-form domination forces every forgotten constant direction,
and all its cross-couplings, into the nullspace. A connected physical cap
that charges relative leaf constants therefore cannot satisfy this gate.
This is an algebraic descent fact, not a geometric realization theorem. -/
theorem dominated_annihilates_trace_kernel [FiniteDimensional ℝ V]
    (C : RealAction V) (hCs : actionSymmetric C) (hCp : actionPSD C)
    (S : RealAction X) (Q : V →ₗ[ℝ] X) (c : ℝ)
    (hdom : ∀ y, C y y ≤ c*S (Q y) (Q y))
    (y : V) (hy : Q y=0) (z : V) : C y z=0 := by
  have hbound := hdom y
  simp only [hy,map_zero,LinearMap.zero_apply,mul_zero] at hbound
  have hzero : C y y=0 := le_antisymm hbound (hCp y)
  have hcs := action_cauchy_sq C hCs hCp y z
  rw [hzero,zero_mul] at hcs
  nlinarith [sq_nonneg (C y z)]

/-- One complete coupled terminal field. Its full trace is the whole
leaf quotient vector, so its kernel contains EVERY internal cap mode.
The physical caller must identify this trace/section with its actual
constant-invariant boundary response and restore complete raw traces;
this algebraic record does not construct that physical identification. -/
structure RealizingCap (n : ℕ) where
  energy : RealAction V
  symmetric : actionSymmetric energy
  nonnegative : actionPSD energy
  trace : V →ₗ[ℝ] LeafVector X ι n
  lift : LeafVector X ι n →ₗ[ℝ] V
  trace_lift : ∀ x, trace (lift x)=x
  stationary : ∀ x b, trace b=0 → energy (lift x) b=0

namespace RealizingCap
variable {n : ℕ} (K : RealizingCap (X := X) (ι := ι) (V := V) n)

def response : RealAction (LeafVector X ι n) := pullAction K.energy K.lift

def completePair (F : ResponseFrame H X ι) (u v : TreeField H X ι n) (a b : V) : ℝ :=
  F.treePair 0 u v+K.energy a b

/-- Exact full-field decomposition; arbitrary terminal kernels are
retained as a separate nonnegative energy term. -/
theorem completePair_split (F : ResponseFrame H X ι) (u v : TreeField H X ι n) (a b : V)
    (ha : K.trace a=leafRead u) (hb : K.trace b=leafRead v) :
    K.completePair F u v a b=coupledPair F K.response u v+
      K.energy (a-K.lift (leafRead u)) (b-K.lift (leafRead v)) := by
  have h := action_trace_kernel_split K.energy K.symmetric K.trace K.lift
    K.trace_lift K.stationary a b
  rw [ha,hb] at h
  unfold completePair coupledPair response
  linarith

theorem completeEnergy_ge (F : ResponseFrame H X ι) (u : TreeField H X ι n) (a : V)
    (ha : K.trace a=leafRead u) :
    coupledEnergy F K.response u ≤ K.completePair F u u a a := by
  rw [K.completePair_split F u u a a ha ha]
  exact le_add_of_nonneg_right (K.nonnegative _)

theorem liftEnergy (F : ResponseFrame H X ι) (u : TreeField H X ι n) :
    K.completePair F u u (K.lift (leafRead u)) (K.lift (leafRead u))=
      coupledEnergy F K.response u := rfl

/-- An attained condensed minimum produces a minimum on every full
compatible field, including arbitrary cap bubbles and kernel modes. -/
theorem lift_minimizes (F : ResponseFrame H X ι) (x : X) (v : TreeField H X ι n)
    (hv : Minimizes F K.response x v) (u : TreeField H X ι n) (a : V)
    (hu : F.treeLegal u) (hr : F.treeRoot u=x) (ha : K.trace a=leafRead u) :
    K.completePair F v v (K.lift (leafRead v)) (K.lift (leafRead v)) ≤
      K.completePair F u u a a := by
  rw [K.liftEnergy]
  exact (hv.2.2 u hu hr).trans (K.completeEnergy_ge F u a ha)

/-- The compared fields use the SAME genuine coupled cap lift. This is
the full cap energy of their actual difference, not a trace-only norm. -/
theorem differenceEnergy (F : ResponseFrame H X ι) (u v : TreeField H X ι n) :
    K.completePair F (ResponseFrame.treeDifference u v) (ResponseFrame.treeDifference u v)
      (K.lift (leafRead u)-K.lift (leafRead v))
      (K.lift (leafRead u)-K.lift (leafRead v)) =
      coupledEnergy F K.response (ResponseFrame.treeDifference u v) := by
  simp only [completePair,coupledEnergy,coupledPair,response,pullAction_apply,
    leafRead_difference,map_sub,LinearMap.sub_apply]

end RealizingCap
end FullCap
end RitzPk.Completion.Caps
