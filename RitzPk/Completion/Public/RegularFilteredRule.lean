import RitzPk.Completion.Public.RegularFilteredBounds

/-! Run every derivative estimate on the same sequence of maps.
The output cost is chosen before the raw mesh. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry PersistentFixed
open RegularPhysical RegularPhysical.Moving PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open scoped Classical BigOperators

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ B : ℝ}

def AllOrders (m : ℕ) (S : Set (E d)) (B : ℝ) (u : E d → E d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ m → AtOrder r S B u

variable (P : ClosedFaces Ω m)

theorem simultaneous (hd : 0 < d) (hk : 0 < κ) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 2 ≤ r → r ≤ m → BoundStep P κ B C r := by
  have h (j : Fin (m-1)) : ∃ C : ℝ, 0 < C ∧ BoundStep P κ B C (j.val+1+1) :=
    bound_step P hd hk hb (Nat.succ_pos j.val) (by omega)
  choose C hC hu using h
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨1 + ∑ i, C i,add_pos_of_pos_of_nonneg zero_lt_one hsum,?_⟩
  intro r hr hrm
  let j : Fin (m-1) := ⟨r-2,by omega⟩
  have hh : j.val+1+1 = r := by change r-2+1+1 = r; omega
  have hc := hu j
  rw [hh] at hc
  intro T hs a i e u v h1 h2 he hv
  have hx := hc T hs a i e u v h1 h2 he hv
  exact ⟨hx.1,fun x h => (hx.2 x h).trans
    ((Finset.single_le_sum (fun l _ => (hC l).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one))⟩

theorem order_budget (hd : 0 < d) (hk : 0 < κ) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
      ∀ n r, 2 ≤ r → r ≤ m → BoundStep P κ (b n) (b (n+1)) r := by
  have h (a : {t : ℝ // 0 < t}) := simultaneous P hd hk a.property
  choose nextB hn hs using h
  let b : ℕ → {t : ℝ // 0 < t} :=
    Nat.rec (motive := fun _ => {t : ℝ // 0 < t}) ⟨1,zero_lt_one⟩
      (fun _ a => ⟨nextB a,hn a⟩)
  exact ⟨fun n => (b n).val,fun n => (b n).property,fun n => hs (b n)⟩

theorem order_rule (hd : 0 < d)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1) :
    ∃ B : ℝ → ℝ, (∀ κ, 0 < B κ) ∧
      Rule P (fun κ S f => AllOrders m S (B κ) f) := by
  have h (a : {t : ℝ // 0 < t}) := order_budget P hd a.property
  choose b hb hstep using h
  let B (κ : ℝ) := if hκ : 0 < κ then b ⟨κ,hκ⟩ P.count else 1
  have hB (κ : ℝ) : 0 < B κ := by
    unfold B
    split
    · exact hb _ _
    · exact zero_lt_one
  refine ⟨B,hB,LocalStep.rule (n := m) ?_ hd reg⟩
  constructor
  · intro κ S T f hST hf r hr hm
    have ht := hf r hr hm
    exact ⟨fun x hx => ht.1 x (hST hx), fun x hx => ht.2 x (hST hx)⟩
  · intro κ hk T hs
    let a : {t : ℝ // 0 < t} := ⟨κ,hk⟩
    let Q := fun (n : ℕ) (i : Fin T.mesh.n) (f : E d → E d) =>
      Regular P T i f ∧ AllOrders m (T.mesh.T i).refCell (b a n) f
    refine ⟨Q,fun _ _ _ h => h.1,?_,?_,?_⟩
    · intro i
      refine ⟨regular_base P T i,?_⟩
      intro r hr hm
      refine ⟨fun x hx => ((regular_base P T i).1 x hx).of_le (by exact_mod_cast hm),?_⟩
      intro x _
      rw [affine_higher_zero _ hr,norm_zero]
      exact (hb a 0).le
    · intro n j i e f hf _ he
      obtain ⟨g,hg,hg'⟩ := regular_advance P T m j i e f hf.1 he
      refine ⟨g,⟨hg,?_⟩,hg'⟩
      intro r hr hm
      exact hstep a n r hr hm T hs j i e f g (hf.2 r hr hm) hg he hg'
    · intro i g hg
      change AllOrders m (T.mesh.T i).refCell (B κ) g
      rw [show B κ = b a P.count from dif_pos hk]
      exact hg.2

/-- Derivative bounds of every finite order on a single run for the
chosen regularity. Each child is measured on its actual reference set. -/
theorem raw_stages (hd : 2 ≤ d) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b κ H : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ 0 < H ∧ ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Y : Stages P.realization m F a b,
          (∀ j, RefShape (Y.mesh j) κ) ∧
          (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) (bound P.realization)) ∧
          ∀ j i r, 2 ≤ r → r ≤ m → ∀ x ∈ ((Y.mesh j).T i).refCell,
            ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).forward x‖ ≤ H := by
  obtain ⟨C,hC,rule⟩ := order_rule P (by omega) reg
  obtain ⟨a,b,κ,ha,hb,hκ,D,run⟩ := stages_of_rule hd hm reg rule k hk
  refine ⟨a,b,κ,C κ,ha,hb,hκ,hC κ,D,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,Y,hs,hbi,h⟩ := run ell hell Λ ν hΛ hν
  exact ⟨F,Y,hs,hbi,fun j i r hr hrm => (h j i r hr hrm).2⟩

end RitzPk.Completion.Public.FilteredLift
