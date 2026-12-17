import V09Audit.BandAssembly
import V09Audit.BandCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
  (I : W →ₗ[ℝ] TenControl k) (J : W →ₗ[ℝ] ReceiverFields k alpha p)

def expansion (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)
    (δ C : ℝ) (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) : Prop :=
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let H := fun u : PlanarState k alpha × ℝ =>
    velocityCollarMinimumTotal hk p x u.1 u.2 + 2*S x u.1
  (∀ u, H v ≤ H u) ∧ (∀ u, H u = H v → u = v) ∧
  ∀ t ∈ Ioc 0 δ, ∃ y : (PlanarState k alpha × ℝ) × W,
    let E := fun z => energy hk hsg I J S hS t (x,z)
    (∀ z, E y ≤ E z) ∧ (∀ z, E z = E y → z = y) ∧
    ‖y-(v,0)‖ ≤ C*t*‖x‖ ∧
    |E y - (S x x + t*H v)| ≤ C*t^2*‖x‖^2 ∧
    ‖(x+t • y.1.1) - (x+t • v.1)‖ ≤ C*t^2*‖x‖ ∧
    ‖t • innerChild hk hsg J S hS (x,y) - t • firstOrder hk hsg S hS x v‖ ≤ C*t^2*‖x‖

/-- The same minimizer supplies the two transfers and the minimum.
The velocity, including its common constant, is fixed before the width. -/
theorem uniform {P : Type*} [TopologicalSpace P] {K : Set P}
    (hp : Positive alpha p) (hr : ∀ w, Residual (I w))
    (hi : ∀ w, normalAction alpha p (I w) (I w) = ‖w‖^2)
    (hK : IsCompact K) (S : P → RealAction (PlanarState k alpha))
    (hs : ∀ s ∈ K, actionSymmetric (S s)) (hn : ∀ s ∈ K, actionPSD (S s))
    (hc : ∀ x, ContinuousOn (fun s => S s x x) K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s, ∀ h : s ∈ K, ∀ x : PlanarState k alpha,
      ∃ v, expansion hk hsg I J (S s) (hn s h) δ C x v := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let d := tenShearT (cutWeight alpha p.eta)
  let L := corner hk hsg J
  obtain ⟨B,D,hB,hD,hstrip⟩ := strip_formula hk I hp hr hi
  obtain ⟨δ,C,hδ,hC,hjac,H⟩ := compact hk hsg L d B D hp hK S hs hn hc hB hD
  refine ⟨δ,C,hδ,hC,?_⟩
  intro s h x
  obtain ⟨v,hmin,hv,huniq,hall⟩ := H s h x
  let Q := divided hk hsg L d B D (S s) (hn s h)
  have h0 (u : PlanarState k alpha × ℝ) :
      Q 0 (x,u,0) (x,u,0) = velocityCollarMinimumTotal hk p x u.1 u.2 + 2*S s x u.1 := by
    unfold Q
    rw [zero_width hk hsg L d B D (S s) (hn s h) hp (hs s h) x u.1 u.2 0,
      norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  refine ⟨v,hmin,?_,?_⟩
  · intro u hu
    have h' : Q 0 (x,u,0) (x,u,0) = Q 0 (x,v,0) (x,v,0) := (h0 u).trans (hu.trans (h0 v).symm)
    have hm : Minimum (Q 0) x (u,0) := fun z => h'.le.trans (hv z)
    exact congrArg Prod.fst (huniq (u,0) hm)
  intro t ht
  have ht' : t ∈ Icc 0 δ := ⟨ht.1.le,ht.2⟩
  obtain ⟨y,hy,hy',hdev,hval,hcen,hrec⟩ := hall t ht'
  have iden (z : (PlanarState k alpha × ℝ) × W) :
      energy hk hsg I J (S s) (hn s h) t (x,z) = S s x x + t*Q t (x,z) (x,z) := by
    unfold energy
    rw [hstrip t (hjac t ht')]
    exact (original (leading (alpha := alpha) (W := W) hk p) central (S s) (hs s h)
      (load hk hsg L (S s) (hn s h)) (cells d B D t) t (x,z)).symm
  refine ⟨y,?_,?_,hdev,?_,hcen,?_⟩
  · intro z
    dsimp only
    rw [iden,iden]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hy z) ht.1.le) _
  · intro z hz
    dsimp only at hz
    rw [iden,iden] at hz
    have he := mul_left_cancel₀ ht.1.ne' (add_left_cancel hz)
    exact hy' z (fun u => he.le.trans (hy u))
  · dsimp only
    rw [iden,← h0 v]
    exact hval
  · have he : satellite hk hsg L (S s) (hn s h) (x,v,0) = firstOrder hk hsg (S s) (hn s h) x v := by
      unfold satellite L
      rw [LinearMap.comp_apply,LinearMap.comp_apply,corner_zero]
      rfl
    rw [← he]
    exact hrec

end RitzPk.Completion.Planar.Material
end
