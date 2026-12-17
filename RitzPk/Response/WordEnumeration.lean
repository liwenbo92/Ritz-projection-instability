import RitzPk.Response.OrderedTree

/-! Explicit finite word enumeration used by copied physical profiles.
The first child is traversed first. Words are not bags or multisets.
The word weight and coefficient are products in this order; the trace
state uses the corresponding ordered composition. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]

abbrev Word (ι : Type*) (n : ℕ) := Fin n → ι

def wordState (T : ι → Module.End ℝ X) : (n : ℕ) → Word ι n → X → X
  | 0, _, x => x
  | n+1, w, x => wordState T n (fun j => w j.succ) (T (w 0) x)

def wordWeight (r : ι → ℝ) {n : ℕ} (w : Word ι n) : ℝ := ∏ j, r (w j)

theorem wordWeight_cons (r : ι → ℝ) {n : ℕ} (w : Word ι (n+1)) :
    wordWeight r w = r (w 0)*wordWeight r (fun j : Fin n => w j.succ) := by
  exact Fin.prod_univ_succ _

/-- Summing over all concrete ordered words matches the recursive sum
already proved equal to M^n. The Fin-cons equivalence preserves the
multiplicity of all words. -/
theorem orderedWord_explicit (T : ι → Module.End ℝ X) (r : ι → ℝ) (n : ℕ) (x : X) :
    (∑ w : Word ι n, wordWeight r w • wordState T n w x) = orderedWordAction T r n x := by
  classical
  induction n generalizing x with
  | zero => simp [wordWeight,wordState,orderedWordAction]
  | succ n ih =>
    let e : Word ι (n+1) ≃ ι × Word ι n := (Fin.consEquiv (fun _ : Fin (n+1) => ι)).symm
    calc
      _ = ∑ p : ι × Word ι n, (r p.1 * wordWeight r p.2) • wordState T n p.2 (T p.1 x) := by
        apply Fintype.sum_equiv e
        intro w
        rw [wordWeight_cons]
        rfl
      _ = ∑ i, r i • (∑ w : Word ι n, wordWeight r w • wordState T n w (T i x)) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.smul_sum,mul_smul]
      _ = _ := by simp only [ih,orderedWordAction]

theorem wordWeight_mul (r β : ι → ℝ) {n : ℕ} (w : Word ι n) :
    wordWeight (fun i => r i*β i) w = wordWeight r w*wordWeight β w := by
  simp [wordWeight,Finset.prod_mul_distrib]

theorem wordWeight_abs_le_one (β : ι → ℝ) (h : ∀ i, |β i| ≤ 1) {n : ℕ} (w : Word ι n) :
    |wordWeight β w| ≤ 1 := by
  rw [wordWeight,Finset.abs_prod]
  calc
    _ ≤ ∏ _j : Fin n, (1:ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => h (w j))
    _ = _ := by simp

theorem wordWeight_unit (β : ι → ℝ) (i : ι) (h : |β i| = 1) (n : ℕ) :
    |wordWeight β (fun _ : Fin n => i)| = 1 := by
  simp [wordWeight,h]

/-- Exact weighted source-energy sum for every generation. -/
theorem explicitWord_energy (r β : ι → ℝ) (n : ℕ) :
    (∑ w : Word ι n, wordWeight r w*(wordWeight β w)^2) = (∑ i, r i*(β i)^2)^n := by
  classical
  induction n with
  | zero => simp [wordWeight]
  | succ n ih =>
    let e : Word ι (n+1) ≃ ι × Word ι n := (Fin.consEquiv (fun _ : Fin (n+1) => ι)).symm
    calc
      _ = ∑ p : ι × Word ι n, (r p.1*(β p.1)^2)*(wordWeight r p.2*(wordWeight β p.2)^2) := by
        apply Fintype.sum_equiv e
        intro w
        rw [wordWeight_cons,wordWeight_cons]
        change _ = (r (w 0)*(β (w 0))^2) *
          (wordWeight r (fun j : Fin n => w j.succ)*(wordWeight β (fun j : Fin n => w j.succ))^2)
        ring
      _ = (∑ i, r i*(β i)^2)*(∑ w : Word ι n, wordWeight r w*(wordWeight β w)^2) := by
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = _ := by rw [ih,pow_succ]; ring
end RitzPk
