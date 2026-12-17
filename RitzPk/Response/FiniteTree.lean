import RitzPk.Response.ResponseLimit

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [Fintype ι]

/-- Depth zero is a terminal trace. Each positive depth retains one full
frame field and one field for every child. -/
inductive TreeField (H X ι : Type*) : ℕ → Type _
  | terminal (x : X) : TreeField H X ι 0
  | frame {n : ℕ} (u : H) (children : ι → TreeField H X ι n) : TreeField H X ι (n+1)

namespace ResponseFrame
variable (F : ResponseFrame H X ι)

def treeRoot : {n : ℕ} → TreeField H X ι n → X
  | _, .terminal x => x
  | _, .frame u _ => F.root u

def treeLegal : {n : ℕ} → TreeField H X ι n → Prop
  | _, .terminal _ => True
  | _, .frame u children => ∀ i, treeLegal (children i) ∧ F.treeRoot (children i) = F.child i u

def treeEnergy (C : RealAction X) : {n : ℕ} → TreeField H X ι n → ℝ
  | _, .terminal x => C x x
  | _, .frame u children => F.bare u u + ∑ i, F.weight i * treeEnergy C (children i)

def responseIter (C : RealAction X) (hC : actionPSD C) : ℕ → {A : RealAction X // actionPSD A}
  | 0 => ⟨C,hC⟩
  | n+1 => let A := responseIter C hC n; ⟨F.response A.val A.property,F.response_psd A.val A.property⟩

theorem responseIter_symm (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C) (n : ℕ) :
    actionSymmetric (F.responseIter C hC n).val := by
  induction n with
  | zero => exact hs
  | succ n ih => exact F.response_symm _ ih _

def treeMinimizer (C : RealAction X) (hC : actionPSD C) : (n : ℕ) → X → TreeField H X ι n
  | 0, x => .terminal x
  | n+1, x =>
    let A := F.responseIter C hC n
    let u := F.lift A.val A.property x
    .frame u (fun i => treeMinimizer C hC n (F.child i u))

theorem treeMinimizer_root (C : RealAction X) (hC : actionPSD C) (n : ℕ) (x : X) :
    F.treeRoot (F.treeMinimizer C hC n x) = x := by
  cases n with
  | zero => rfl
  | succ n => exact F.lift_trace _ _ x

theorem treeMinimizer_legal (C : RealAction X) (hC : actionPSD C) (n : ℕ) (x : X) :
    F.treeLegal (F.treeMinimizer C hC n x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    intro i
    exact ⟨ih _, F.treeMinimizer_root C hC n _⟩

theorem treeMinimizer_energy (C : RealAction X) (hC : actionPSD C) (n : ℕ) (x : X) :
    F.treeEnergy C (F.treeMinimizer C hC n x) = (F.responseIter C hC n).val x x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    dsimp only [treeMinimizer,treeEnergy,responseIter]
    rw [response, pullAction_apply, F.loaded_apply]
    simp_rw [ih]

/-- Full legal probe/competitor class: all frames and descendants satisfying
root/child equality. There is no restriction to a chosen minimizing span. -/
theorem treeEnergy_ge_response (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    {n : ℕ} (v : TreeField H X ι n) (hv : F.treeLegal v) :
    (F.responseIter C hC n).val (F.treeRoot v) (F.treeRoot v) ≤ F.treeEnergy C v := by
  induction v with
  | terminal x => exact le_rfl
  | @frame n u children ih =>
    let A := F.responseIter C hC n
    have hmin := (F.lift_minimizes A.val (F.responseIter_symm C hC hs n) A.property (F.root u)).2 u rfl
    change F.response A.val A.property (F.root u) (F.root u) ≤ _
    apply hmin.trans
    rw [F.loaded_apply]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (F.weightNonneg i)
    have hh := ih i (hv i).1
    rw [(hv i).2] at hh
    exact hh

theorem treeMinimizer_minimizes (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (n : ℕ) (x : X) (v : TreeField H X ι n) (hv : F.treeLegal v) (hr : F.treeRoot v = x) :
    F.treeEnergy C (F.treeMinimizer C hC n x) ≤ F.treeEnergy C v := by
  rw [F.treeMinimizer_energy,← hr]
  exact F.treeEnergy_ge_response C hC hs v hv

theorem responseIter_fixed (S : F.FixedResponse) (n : ℕ) :
    (F.responseIter S.S S.psd n).val = S.S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hA : F.responseIter S.S S.psd n = ⟨S.S, S.psd⟩ := Subtype.ext ih
    exact (congrArg (fun A : {A : RealAction X // actionPSD A} =>
      F.response A.val A.property) hA).trans S.fixed

/-- Terminal storage of a complete tree (the full product of leaf traces). -/
def treeLeafEnergy (C : RealAction X) : {n : ℕ} → TreeField H X ι n → ℝ
  | _, .terminal x => C x x
  | _, .frame _ children => ∑ i, F.weight i * treeLeafEnergy C (children i)

theorem treeEnergy_terminal_change (S C : RealAction X) {n : ℕ} (v : TreeField H X ι n) :
    F.treeEnergy C v = F.treeEnergy S v + F.treeLeafEnergy (C-S) v := by
  induction v with
  | terminal x => simp [treeEnergy,treeLeafEnergy]
  | @frame n u children ih =>
    simp only [treeEnergy,treeLeafEnergy,ih,mul_add,Finset.sum_add_distrib]
    ring

theorem treeLeafEnergy_mono {S C : RealAction X} (hle : actionLE S C) {n : ℕ} (v : TreeField H X ι n) :
    F.treeLeafEnergy S v ≤ F.treeLeafEnergy C v := by
  induction v with
  | terminal x => exact hle x
  | @frame n u children ih =>
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (ih i) (F.weightNonneg i)

theorem treeLeafEnergy_smul (C : RealAction X) (r : ℝ) {n : ℕ} (v : TreeField H X ι n) :
    F.treeLeafEnergy (r • C) v = r * F.treeLeafEnergy C v := by
  induction v with
  | terminal x => simp [treeLeafEnergy,LinearMap.smul_apply,smul_eq_mul]
  | @frame n u children ih =>
    simp only [treeLeafEnergy,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- H (3.5): two-sided comparison for any terminal PSD seed. -/
theorem responseIter_bracket (S : F.FixedResponse) (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 1 ≤ c) (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ x, C x x ≤ c*S.S x x) (n : ℕ) (x : X) :
    (1-θ^n)*S.S x x ≤ (F.responseIter C hC n).val x x ∧
    (F.responseIter C hC n).val x x ≤ (1+(c-1)*θ^n)*S.S x x := by
  induction n generalizing x with
  | zero => simpa [responseIter] using And.intro (hC x) (hdom x)
  | succ n ih =>
    let a := 1-θ^n
    let b := 1+(c-1)*θ^n
    have hpow : 0 ≤ θ^n := pow_nonneg hθ _
    have hpow1 : θ^n ≤ 1 := pow_le_one₀ hθ hθ1
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hb : 1 ≤ b := by dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) hpow]
    let A := F.responseIter C hC n
    have hl : actionLE (a • S.S) A.val := by intro y; simpa [a,LinearMap.smul_apply,smul_eq_mul] using (ih y).1
    have hu : actionLE A.val (b • S.S) := by intro y; simpa [b,LinearMap.smul_apply,smul_eq_mul] using (ih y).2
    have hml := F.response_mono (actionSymmetric_smul _ S.symm a) (F.responseIter_symm C hC hs n)
      (actionPSD_smul _ S.psd a ha) A.property hl x
    have hmu := F.response_mono (F.responseIter_symm C hC hs n) (actionSymmetric_smul _ S.symm b)
      A.property (actionPSD_smul _ S.psd b (by linarith)) hu x
    have hh₁ := (F.fixed_response_lower S θ a ha ha1 hfloor x).trans hml
    have hh₂ := hmu.trans (F.fixed_response_upper S θ b hb hfloor x)
    dsimp only [responseIter]
    constructor
    · rw [show 1-θ^(n+1) = 1-θ*(1-a) by dsimp [a]; rw [pow_succ]; ring]
      exact hh₁
    · rw [show 1+(c-1)*θ^(n+1) = 1+θ*(b-1) by dsimp [b]; rw [pow_succ]; ring]
      exact hh₂

theorem loaded_field_error_of_bracket {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (B : RealAction Y) (hs : actionSymmetric B) (R : Y →ₗ[ℝ] X)
    (x : X) (u v : Y) (hu : R u = x) (hv : R v = x)
    (hstat : ∀ e, R e = 0 → B v e = 0) (s θ c : ℝ) (n : ℕ)
    (hupper : B u u ≤ (1+(c-1)*θ^n)*s) (hlower : (1-θ^n)*s ≤ B v v) :
    B (u-v) (u-v) ≤ c*θ^n*s := by
  have ho := hstat (u-v) (by rw [map_sub,hu,hv,sub_self])
  have hpy := action_pythagoras B hs v u ho
  nlinarith
end ResponseFrame
end RitzPk
