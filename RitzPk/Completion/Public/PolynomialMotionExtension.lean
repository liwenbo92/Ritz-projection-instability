import RitzPk.Completion.Public.PolynomialPhysicalMesh
import RitzPk.Completion.Geometry.OneSidedPerturbedBoundaryCharts
import RitzMain.Geometry.BoundedExtension
import RitzMain.Realization.AdmissibleRitzBackground

/-! Extend the actual degree-q nodal displacement on the closed domain.
The bounded extension acts once, with separate value and secant budgets.
Only the secant constant determines the perturbation threshold. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric
open scoped NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

set_option maxHeartbeats 800000 in
/-- Extend a displacement with independent nonnegative value and secant
budgets. Smallness is needed only for the second one. -/
theorem extend_pair
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ (C δ r : ℝ) (L : ℝ≥0), 0 < C ∧ 0 < δ ∧ 0 < r ∧
      ∀ (U : FixedRealization Ω) (v s : ℝ), 0 ≤ v → 0 ≤ s → s ≤ δ →
        (∀ x ∈ closure (Ω : Set (E d)), dist (nodal U.mesh q x) x ≤ A*v) →
        (∀ x ∈ closure (Ω : Set (E d)), ∀ y ∈ closure (Ω : Set (E d)),
          dist (nodal U.mesh q x-x) (nodal U.mesh q y-y) ≤ A*s*dist x y) →
        ∃ X : Motion U q, (∀ x, dist (X.home x) x ≤ C*v) ∧
          (∀ x y, dist (X.home x-x) (X.home y-y) ≤ C*s*dist x y) ∧
          HasUniformLipschitzBoundary (X.domain : Set (E d)) r L := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨B,hB,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨r,L,κ,hr,hκ,hκ1,hcharts⟩ :=
    OneSided.exists_uniform_ambientHomeomorph_boundaryCharts hLip hΩ.isCompact_closure
  let C := (B : ℝ)*A
  have hC : 0 < C := mul_pos (show (0 : ℝ) < (B : ℝ) from hB) hA
  let ε := min (κ : ℝ) (1/2)
  have hε : 0 < ε := lt_min (show (0 : ℝ) < (κ : ℝ) from hκ) (by norm_num)
  refine ⟨C,ε/C,r,L,hC,div_pos hε hC,hr,?_⟩
  intro U v s hv0 hs0 hδ hv hs
  let S := closure (Ω : Set (E d))
  let g : E d → E d := fun x => nodal U.mesh q x - x
  let b : ℝ≥0 := ⟨A*s,mul_nonneg hA.le hs0⟩
  let m : ℝ≥0 := ⟨A*v,mul_nonneg hA.le hv0⟩
  have hg : LipschitzOnWith b g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hs x hx y hy
  have hgm : ∀ x ∈ S, ‖g x‖ ≤ (m : ℝ) := by
    intro x hx
    simpa only [dist_eq_norm] using! hv x hx
  obtain ⟨u,huS,hu,hmu⟩ := hext S g b m hg hgm
  have hb : ((B*b : ℝ≥0) : ℝ) = C*s := by
    rw [NNReal.coe_mul]
    exact (mul_assoc (B : ℝ) A s).symm
  have hsmall : ((B*b : ℝ≥0) : ℝ) ≤ ε := by
    rw [hb,mul_comm]
    exact (le_div_iff₀ hC).mp hδ
  have hbk : B*b ≤ κ := hsmall.trans (min_le_left _ _)
  have hhalf : ((B*b : ℝ≥0) : ℝ) ≤ 1/2 := hsmall.trans (min_le_right _ _)
  have hk := hbk.trans_lt hκ1
  have hM (x : E d) : ‖u x‖ ≤ C*v := by
    apply (hmu x).trans
    rw [NNReal.coe_mul]
    exact (mul_assoc (B : ℝ) A v).symm.le
  let t : IsotopyTime := ⟨1,by constructor <;> norm_num⟩
  let F := ambientHomeomorph hu hk t
  have hF (x : E d) : F x = x + u x := by
    simp only [F,ambientHomeomorph_apply,t,one_smul]
  have hres (x : E d) : F x-x = u x := by rw [hF,add_sub_cancel_left]
  have hf : LipschitzWith 2 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F x) (F y) ≤ 2 * dist x y
    have h := (ambientHomeomorph_shifted_lipschitz hu hk t 0).dist_le_mul x y
    simp only [dist_sub_right,NNReal.coe_add,NNReal.coe_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hi : LipschitzWith 2 F.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F.symm x) (F.symm y) ≤ 2 * dist x y
    rw [dist_eq_norm,dist_eq_norm]
    have h := inverse_stability hu hk hM t t x y
    rw [sub_self,abs_zero,mul_zero,add_zero] at h
    apply h.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-((B*b : ℝ≥0) : ℝ))).mpr
    calc
      ‖x-y‖ = 2*‖x-y‖*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : EqOn F (nodal U.mesh q) S := by
    intro x hx
    rw [hF,huS hx]
    dsimp only [g]
    abel
  let X : Motion U q := ⟨hq,F,hf,hi,he⟩
  refine ⟨X,?_,?_,hr,?_⟩
  · intro x
    change dist (F x) x ≤ _
    rw [dist_eq_norm,hres]
    exact hM x
  · intro x y
    change dist (F x-x) (F y-y) ≤ _
    rw [hres,hres,← hb]
    exact hu.dist_le_mul x y
  · intro z hz
    obtain ⟨G,hG,hL,_⟩ := hcharts hu hk hbk t z hz
    exact ⟨G,hG,hL.lipschitzOnWith⟩

set_option maxHeartbeats 800000 in
/-- The displacement order p depends on the chart regularity. The
degree q of the interpolant may be higher. -/
theorem extend_power (p : ℕ) (hp : 1 ≤ p)
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ (C δ r : ℝ) (L : ℝ≥0), 0 < C ∧ 0 < δ ∧ 0 < r ∧
      ∀ (U : FixedRealization Ω) (H : ℝ), 0 ≤ H → H ≤ δ →
        (∀ x ∈ closure (Ω : Set (E d)), dist (nodal U.mesh q x) x ≤ A*H^(p+1)) →
        (∀ x ∈ closure (Ω : Set (E d)), ∀ y ∈ closure (Ω : Set (E d)),
          dist (nodal U.mesh q x-x) (nodal U.mesh q y-y) ≤ A*H^p*dist x y) →
        ∃ X : Motion U q, (∀ x, dist (X.home x) x ≤ C*H^(p+1)) ∧
          (∀ x y, dist (X.home x-x) (X.home y-y) ≤ C*H^p*dist x y) ∧
          HasUniformLipschitzBoundary (X.domain : Set (E d)) r L := by
  obtain ⟨C,δ,r,L,hC,hδ,hr,hext⟩ := extend_pair hd hΩ hLip hq A hA
  refine ⟨C,min 1 δ,r,L,hC,lt_min zero_lt_one hδ,hr,?_⟩
  intro U H hH hsmall
  have hpow : H^p ≤ H := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hH (hsmall.trans (min_le_left _ _)) hp
  exact hext U _ _ (pow_nonneg hH (p+1)) (pow_nonneg hH p)
    (hpow.trans (hsmall.trans (min_le_right _ _)))

theorem extend (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ (C δ r : ℝ) (L : ℝ≥0), 0 < C ∧ 0 < δ ∧ 0 < r ∧
      ∀ (U : FixedRealization Ω) (H : ℝ), 0 ≤ H → H ≤ δ →
        (∀ x ∈ closure (Ω : Set (E d)), dist (nodal U.mesh q x) x ≤ A*H^(q+1)) →
        (∀ x ∈ closure (Ω : Set (E d)), ∀ y ∈ closure (Ω : Set (E d)),
          dist (nodal U.mesh q x-x) (nodal U.mesh q y-y) ≤ A*H^q*dist x y) →
        ∃ X : Motion U q, (∀ x, dist (X.home x) x ≤ C*H^(q+1)) ∧
          (∀ x y, dist (X.home x-x) (X.home y-y) ≤ C*H^q*dist x y) ∧
          HasUniformLipschitzBoundary (X.domain : Set (E d)) r L :=
  extend_power q hq hd hΩ hLip hq A hA

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
