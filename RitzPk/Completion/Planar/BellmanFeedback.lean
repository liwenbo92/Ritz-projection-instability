import RitzPk.Completion.Core.BellmanNullSection
import RitzPk.Completion.Planar.BellmanForms

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar

variable {k : ℕ} {alpha : ℝ} (hk : 0 < k)

namespace AttainedBellmanEquation
variable (E : AttainedBellmanEquation (alpha := alpha) hk)

/-- One legal null feedback, on every state and all four blocks.  Its
existence follows from the original attained residual, not from a
separately assumed family of minimizing paths. -/
theorem exists_linear_feedback :
    ∃ G : Module.End ℝ (PlanarState k alpha),
      (∀ x, LegalVelocity hk x (G x)) ∧
      (∀ x, runningCost hk x (G x)+2*E.P x (G x)=0) := by
  obtain ⟨L,hstate,hnull⟩ := Bellman.exists_null_feedback
    (legalRunningAction hk alpha) (legalRunningAction_symmetric hk alpha)
    E.P (legalState hk alpha) (legalVelocity hk alpha)
    (fun w => by
      rw [legalRunningAction_diagonal]
      exact E.residual_nonnegative _ _ (legalPair_equation hk w))
    (by
      intro x
      obtain ⟨v,hlegal,hzero⟩ := E.attained_control x
      let w : legalPairs hk alpha := ⟨(x,v),(mem_legalPairs hk x v).mpr hlegal⟩
      exact ⟨w,rfl,by simpa only [legalRunningAction_diagonal] using! hzero⟩)
  let G : Module.End ℝ (PlanarState k alpha) := (legalVelocity hk alpha).comp L
  refine ⟨G,?_,?_⟩
  · intro x
    have h := legalPair_equation hk (L x)
    simpa only [hstate] using! h
  · intro x
    have h := hnull x
    rw [legalRunningAction_diagonal,hstate] at h
    exact h

def feedback : Module.End ℝ (PlanarState k alpha) :=
  Classical.choose (E.exists_linear_feedback hk)

theorem feedback_legal (x : PlanarState k alpha) :
    LegalVelocity hk x (E.feedback hk x) :=
  (Classical.choose_spec (E.exists_linear_feedback hk)).1 x

theorem feedback_null (x : PlanarState k alpha) :
    runningCost hk x (E.feedback hk x)+2*E.P x (E.feedback hk x)=0 :=
  (Classical.choose_spec (E.exists_linear_feedback hk)).2 x

/-- For the real and imaginary parts of a possible unstable eigenmode,
both actual running costs vanish.  The planar detectability argument can
therefore inspect the exact long, characteristic and short equations. -/
theorem feedback_eigenmode_zero_cost (ha : 0 < alpha) (ha' : alpha < 2/3)
    (a b : ℝ) (ha0 : 0 ≤ a) (x y : PlanarState k alpha)
    (hx : E.feedback hk x = a • x-b • y)
    (hy : E.feedback hk y = b • x+a • y) :
    runningCost hk x (E.feedback hk x)=0 ∧
      runningCost hk y (E.feedback hk y)=0 := by
  have h1 := E.feedback_null hk x
  have h2 := E.feedback_null hk y
  rw [hx] at h1
  rw [hy] at h2
  have hsub : E.P x (a • x-b • y) = a*E.P x x - b*E.P x y := by
    calc
      _ = E.P x (a • x) - E.P x (b • y) :=
        LinearMap.map_sub (M := PlanarState k alpha) (M₂ := ℝ)
          (σ := RingHom.id ℝ) (E.P x) _ _
      _ = _ := by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hsub] at h1
  simp only [map_add,map_smul,smul_eq_mul] at h2
  rw [E.symmetric y x] at h2
  have hstorage : 0 ≤ 2*a*(E.P x x+E.P y y) :=
    mul_nonneg (mul_nonneg (by norm_num) ha0)
      (add_nonneg (E.nonnegative x) (E.nonnegative y))
  have hcostx := runningCost_nonneg hk ha ha' x (E.feedback hk x)
  have hcosty := runningCost_nonneg hk ha ha' y (E.feedback hk y)
  rw [hx] at hcostx
  rw [hy] at hcosty
  constructor
  · rw [hx]
    nlinarith
  · rw [hy]
    nlinarith

end AttainedBellmanEquation
end RitzPk.Completion.Planar
