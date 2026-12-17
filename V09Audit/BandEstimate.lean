import V09Audit.BandFormula
import V09Audit.Cells

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace RitzPk.BandPerturb
open Set
variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace P]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def Bounds (Q : ℝ → RealAction (X × Y)) (S : RealAction X)
    (T : Y →ₗ[ℝ] X) (U : (X × Y) →ₗ[ℝ] X) (δ C : ℝ) (x : X) (v : Y) : Prop :=
  Minimum (Q 0) x v ∧ (∀ z, Minimum (Q 0) x z → z = v) ∧
  ∀ t ∈ Icc 0 δ, ∃ y : Y, Minimum (Q t) x y ∧ (∀ z, Minimum (Q t) x z → z = y) ∧
    ‖y-v‖ ≤ C*t*‖x‖ ∧
    |(S x x + t * Q t (x,y) (x,y)) - (S x x + t * Q 0 (x,v) (x,v))| ≤ C*t^2*‖x‖^2 ∧
    ‖(x+t • T y) - (x+t • T v)‖ ≤ C*t^2*‖x‖ ∧
    ‖t • U (x,y) - t • U (x,v)‖ ≤ C*t^2*‖x‖

theorem estimate {K : Set P} (hK : IsCompact K)
    (A : RealAction (X × Y)) (T : Y →ₗ[ℝ] X)
    (ha : actionSymmetric A) (hpos : ∀ y : Y, y ≠ 0 → 0 < A (0,y) (0,y))
    (S : P → RealAction X) (hs : ∀ s ∈ K, actionSymmetric (S s))
    (hc : ∀ x, ContinuousOn (fun s => S s x x) K)
    (R : P → RealAction (X × Y)) (U : P → (X × Y) →ₗ[ℝ] X)
    (hr : ∀ s ∈ K, actionSymmetric (R s))
    {M : ℝ} (hm : 0 < M)
    (hu : ∀ s ∈ K, ∀ z, ‖U s z‖ ≤ M*‖z‖ ∧ 0 ≤ R s z z ∧ R s z z ≤ M*‖z‖^2)
    (d : Fin 10 → ℝ) (B D : Fin 10 → RealAction (X × Y))
    (hb : ∀ i, actionSymmetric (B i)) (hd : ∀ i, actionSymmetric (D i)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ (∀ t ∈ Icc 0 δ, ∀ i, 0 < 1+t*d i) ∧
      ∀ s ∈ K, ∀ x : X, ∃ v : Y,
        Bounds (fun t => objective A T (S s) (R s) (cells d B D t) t) (S s) T (U s) δ C x v := by
  let Q := fun s t => objective A T (S s) (R s) (cells d B D t) t
  let L := T.comp (LinearMap.snd ℝ X Y)
  obtain ⟨r,N,h₁,h₂,h₃⟩ := cells_bound d B D
  obtain ⟨H,hH,hS⟩ := compact_bound hK (fun s => pullAction (S s) L)
    (fun s h => pullAction_symm _ (hs s h) L) (fun z => hc (L z))
  have sym : ∀ s ∈ K, ∀ t ∈ Icc 0 r, actionSymmetric (Q s t) :=
    fun s h t _ => objective_symm T ha (hs s h) (hr s h) (cells_symm d B D hb hd t) t
  have pos : ∀ s ∈ K, ∀ y : Y, y ≠ 0 → 0 < Q s 0 (0,y) (0,y) := by
    intro s h y hy
    simpa [Q,objective_diag A T _ (hs s h),cells_zero] using hpos y hy
  have cont (z : X × Y) : ContinuousOn (fun s => Q s 0 z z) K := by
    simp only [Q,objective,LinearMap.add_apply,LinearMap.sub_apply,pullAction_apply,
      zero_smul,add_zero]
    exact (((continuousOn_const.add (hc _)).sub (hc _)).sub (hc _)).add continuousOn_const
  have diff : ∀ s ∈ K, ∀ t ∈ Icc 0 r, ∀ z, |Q s t z z - Q s 0 z z| ≤
      (N+H+M)*t*‖z‖^2 := by
    intro s h t ht z
    have ht' := ht.1
    have hR := hu s h z
    have hL : |S s (T z.2) (T z.2)| ≤ H*‖z‖^2 := by
      rw [sq,← mul_assoc]; exact hS s h z z
    unfold Q
    rw [objective_diag A T _ (hs s h),objective_diag A T _ (hs s h),cells_zero,
      LinearMap.zero_apply,LinearMap.zero_apply,add_zero,zero_mul,add_zero,
      add_assoc,add_sub_cancel_left]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ht']
    apply (add_le_add ((h₃ t ht).2 z) (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add hL ((abs_of_nonneg hR.2.1).le.trans hR.2.2))) ht')).trans
    exact le_of_eq (by ring)
  obtain ⟨δ,C,hδ,hC,hδr,h⟩ := uniform_unique hK Q h₁ sym pos cont (by positivity) diff
  let J := M + ‖T.toContinuousLinearMap‖
  have hJ : 0 ≤ J := by unfold J; positivity
  have hj : ∀ y, ‖T y‖ ≤ J*‖y‖ := fun y =>
    (T.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hm.le) (norm_nonneg _))
  refine ⟨δ,C+J*C,hδ,by positivity,fun t ht => (h₃ t ⟨ht.1,ht.2.trans hδr⟩).1,?_⟩
  intro s hs' x
  obtain ⟨v,hv,hv',hall⟩ := h s hs' x
  refine ⟨v,hv,hv',?_⟩
  intro t ht
  obtain ⟨y,hy,hy',hdev,hval⟩ := hall t ht
  have ht' := ht.1
  have b : C ≤ C+J*C := le_add_of_nonneg_right (by positivity)
  have b' : J*C ≤ C+J*C := le_add_of_nonneg_left hC.le
  have hu' : ∀ z, ‖U s z‖ ≤ J*‖z‖ := fun z => (hu s hs' z).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨h0,h1⟩ := transfers T (U s) ht' hdev hJ hj hu'
  refine ⟨y,hy,hy',hdev.trans (by gcongr),?_,h0.trans (by gcongr),h1.trans (by gcongr)⟩
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ht']
  apply (mul_le_mul_of_nonneg_left hval ht').trans
  calc
    _ = C*t^2*‖x‖^2 := by ring
    _ ≤ _ := by gcongr

end RitzPk.BandPerturb
end
