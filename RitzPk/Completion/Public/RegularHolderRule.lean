import RitzPk.Completion.Public.RegularHolderTrace
import RitzPk.Completion.Public.RegularFilteredFamilies

/-! Run the top seminorm and all sup norm budgets in lockstep. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry PersistentFixed
open RegularPhysical RegularPhysical.Moving PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open scoped Classical BigOperators

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ α H : ℝ}

theorem volume_variation (S : RegularRealization Ω m)
    (hreg : ∀ i, TopDerivativeHolder m α (S.mesh.T i).forward (S.mesh.T i).refCell) :
    ∃ B : ℝ, 0 ≤ B ∧ FaceVariation (ClosedFaces.fromVolume S) α B := by
  let P := ClosedFaces.fromVolume S
  unfold TopDerivativeHolder at hreg
  choose C hC hdiff using hreg
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro t
  let i := P.cell t
  have hs := CompatibleNodal.referenceFace_subset S.mesh i (P.face t)
  change Variation m (S.mesh.referenceFace i (P.face t)) α _ (S.mesh.T i).forward
  constructor
  · intro x hx
    let u := S.regularCell i
    exact u.regular.contDiffAt (u.neighborhood_open.mem_nhds (u.contains (hs hx)))
  · intro x hx y hy
    exact (hdiff i x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ i))
      (Real.rpow_nonneg dist_nonneg _))

variable (P : ClosedFaces Ω m)

theorem variation_budget (hd : 0 < d) (hk : 0 < κ) (hm : 0 < m)
    (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H) (hf : FaceVariation P α H) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
      ∀ n, VariationStep P κ α (b n) (b (n+1)) := by
  have h (a : {t : ℝ // 0 < t}) := variation_step P hd hk a.property hm ha ha' hH hf
  choose nextB hn hs using h
  let b : ℕ → {t : ℝ // 0 < t} :=
    Nat.rec (motive := fun _ => {t : ℝ // 0 < t}) ⟨1,zero_lt_one⟩
      (fun _ a => ⟨nextB a,hn a⟩)
  exact ⟨fun n => (b n).val,fun n => (b n).property,fun n => hs (b n)⟩

set_option maxHeartbeats 1700000 in
theorem holder_rule (hd : 0 < d) (hm : 2 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H) (hf : FaceVariation P α H) :
    ∃ B W : ℝ → ℝ, (∀ κ, 0 < B κ) ∧ (∀ κ, 0 < W κ) ∧
      Rule P (fun κ S f => AllOrders m S (B κ) f ∧ Variation m S α (W κ) f) := by
  have h (a : {t : ℝ // 0 < t}) := order_budget P hd a.property
  have h' (a : {t : ℝ // 0 < t}) :=
    variation_budget P hd a.property (by omega) ha ha' hH hf
  choose b hb hstep using h
  choose w hw hwstep using h'
  let B (κ : ℝ) := if hκ : 0 < κ then b ⟨κ,hκ⟩ P.count else 1
  let W (κ : ℝ) := if hκ : 0 < κ then w ⟨κ,hκ⟩ P.count else 1
  have hB (κ : ℝ) : 0 < B κ := by
    unfold B
    split
    · exact hb _ _
    · exact zero_lt_one
  have hW (κ : ℝ) : 0 < W κ := by
    unfold W
    split
    · exact hw _ _
    · exact zero_lt_one
  refine ⟨B,W,hB,hW,LocalStep.rule (n := m) ?_ hd reg⟩
  constructor
  · intro κ S T f hST hf
    refine ⟨?_,fun x hx => hf.2.reg x (hST hx),
      fun x hx y hy => hf.2.bound x (hST hx) y (hST hy)⟩
    intro r hr hrm
    have ht := hf.1 r hr hrm
    exact ⟨fun x hx => ht.1 x (hST hx),fun x hx => ht.2 x (hST hx)⟩
  · intro κ hk T hs
    let a : {t : ℝ // 0 < t} := ⟨κ,hk⟩
    let Q := fun (n : ℕ) (i : Fin T.mesh.n) (f : E d → E d) =>
      Regular P T i f ∧ AllOrders m (T.mesh.T i).refCell (b a n) f ∧
        Variation m (T.mesh.T i).refCell α (w a n) f
    refine ⟨Q,fun _ _ _ h => h.1,?_,?_,?_⟩
    · intro i
      refine ⟨regular_base P T i,?_,(regular_base P T i).1,?_⟩
      · intro r hr hrm
        refine ⟨fun x hx => ((regular_base P T i).1 x hx).of_le (by exact_mod_cast hrm),?_⟩
        intro x _
        rw [affine_higher_zero _ hr,norm_zero]
        exact (hb a 0).le
      · intro x _ y _
        rw [affine_higher_zero _ hm,affine_higher_zero _ hm,sub_self,norm_zero]
        exact mul_nonneg (hw a 0).le (Real.rpow_nonneg dist_nonneg _)
    · intro n j i e f hq _ he
      obtain ⟨g,hg,hg'⟩ := regular_advance P T m j i e f hq.1 he
      exact ⟨g,⟨hg,(fun r hr hrm => hstep a n r hr hrm T hs j i e f g
        (hq.2.1 r hr hrm) hg he hg'),hwstep a n T hs j i e f g hq.2.2 hg he hg'⟩,hg'⟩
    · intro i g hg
      change AllOrders m (T.mesh.T i).refCell (B κ) g ∧
        Variation m (T.mesh.T i).refCell α (W κ) g
      rw [show B κ = b a P.count from dif_pos hk,show W κ = w a P.count from dif_pos hk]
      exact hg.2

end RitzPk.Completion.Public.FilteredLift
