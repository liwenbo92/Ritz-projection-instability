import RitzPk.Seeds.PlanarTrajectory

/-! The complete common control and c trajectory for P31 (4.3).
The coefficient j=0 is identically zero. The rates for positive j
are j, μ and j+1; all denominators are nonzero for 0<μ<1.
All paths are explicit; there is no assumed infinite-horizon optimizer. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial Filter
open scoped BigOperators Topology

def factorSlow (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) : ℝ :=
  (1-μ)*p0.eval 0*(profileFactor k).coeff j/((j+1:ℝ)-μ)

def factorFast (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) : ℝ :=
  p0.coeff j-factorSlow k μ p0 j

theorem qFactorCoeff_modes (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    qFactorCoeff k μ p0 j s = factorSlow k μ p0 j*decMode μ s+
      factorFast k μ p0 j*decMode (j+1:ℝ) s := by
  unfold qFactorCoeff factorFast factorSlow forcedMode; ring

/-- Use zero padding for the factor coefficient at j≥k; in particular
retain the genuine top coefficient j=k of the degree k common control. -/
def controlSlow (k : ℕ) (θ μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) : ℝ :=
  θ*(p0.eval 0*(endpointProfile k).coeff j-(if j<k then factorSlow k μ p0 j else 0))

def controlFast (k : ℕ) (θ μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) : ℝ :=
  -θ*(if j<k then factorFast k μ p0 j else 0)

theorem unforcedControl_coeff_modes (k : ℕ) (θ μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    (unforcedControl k θ μ p0 s).coeff j = controlSlow k θ μ p0 j*decMode μ s+
      controlFast k θ μ p0 j*decMode (j+1:ℝ) s := by
  unfold unforcedControl controlSlow controlFast endpointPath
  rw [coeff_C_mul,coeff_sub,coeff_C_mul,qFactorPath,finitePoly_coeff,qFactorCoeff_modes]
  split_ifs <;> ring

def commonCoeff (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  if j=0 then 0 else
    c0.coeff j*decMode (j:ℝ) s+
      controlSlow k θ μ p0 j*forcedMode (j:ℝ) μ s+
      controlFast k θ μ p0 j*forcedMode (j:ℝ) (j+1:ℝ) s

def commonPath (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  finitePoly (k+1) (fun j => commonCoeff k θ μ p0 c0 j s)

def commonVel (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  unforcedControl k θ μ p0 s-X*derivative (commonPath k θ μ p0 c0 s)

theorem commonPath_degree (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (s : ℝ) :
    (commonPath k θ μ p0 c0 s).natDegree≤k := by
  simpa [commonPath] using finitePoly_degree (k+1) (fun j => commonCoeff k θ μ p0 c0 j s)

@[simp] theorem commonPath_anchor (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (s : ℝ) :
    (commonPath k θ μ p0 c0 s).eval 0=0 := by
  rw [← coeff_zero_eq_eval_zero,commonPath,finitePoly_coeff]
  simp [commonCoeff]

theorem commonPath_initial (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ)
    (hc : c0.natDegree≤k) (hc0 : c0.eval 0=0) : commonPath k θ μ p0 c0 0=c0 := by
  ext j; rw [commonPath,finitePoly_coeff]
  by_cases hj : j<k+1
  · rw [if_pos hj]; by_cases hj0:j=0
    · subst j; simp [commonCoeff,coeff_zero_eq_eval_zero,hc0]
    · simp [commonCoeff,hj0]
  · rw [if_neg hj]; exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem unforcedControl_degree (k : ℕ) (hk : 0<k) (θ μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) :
    (unforcedControl k θ μ p0 s).natDegree≤k := by
  unfold unforcedControl
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (endpointProfile_degree k hk)
  · exact (qFactorPath_degree k hk μ p0 s).le

theorem commonCoeff_deriv_pos (k : ℕ) (θ μ : ℝ) (hμ : μ<1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) (hj : 0<j) (s : ℝ) :
    HasDerivAt (commonCoeff k θ μ p0 c0 j)
      (controlSlow k θ μ p0 j*decMode μ s+
        controlFast k θ μ p0 j*decMode (j+1:ℝ) s-(j:ℝ)*commonCoeff k θ μ p0 c0 j s) s := by
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hne : (j:ℝ)≠μ := by linarith
  have hne' : (j:ℝ)≠j+1 := by linarith
  unfold commonCoeff
  simp only [if_neg hj.ne']
  convert ((((decMode_deriv (j:ℝ) s).const_mul (c0.coeff j)).add
    ((forcedMode_deriv (j:ℝ) μ s hne).const_mul (controlSlow k θ μ p0 j))).add
    ((forcedMode_deriv (j:ℝ) (j+1:ℝ) s hne').const_mul (controlFast k θ μ p0 j))) using 1 <;> first | rfl | ring

theorem commonVel_coeff (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    (commonVel k θ μ p0 c0 s).coeff j =
      (unforcedControl k θ μ p0 s).coeff j-(j:ℝ)*(commonPath k θ μ p0 c0 s).coeff j := by
  rw [commonVel,coeff_sub,coeff_euler]

theorem commonPath_deriv (k : ℕ) (hk : 0<k) (θ μ : ℝ) (hμ : μ<1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r => (commonPath k θ μ p0 c0 r).coeff j) ((commonVel k θ μ p0 c0 s).coeff j) s := by
  rw [commonVel_coeff]
  simp only [commonPath,finitePoly_coeff]
  by_cases hj : j<k+1
  · simp only [if_pos hj]
    by_cases h0 : j=0
    · subst j
      rw [coeff_zero_eq_eval_zero,unforcedControl_anchor k hk θ μ hμ]
      simpa [commonCoeff] using hasDerivAt_const s (0:ℝ)
    · rw [unforcedControl_coeff_modes]
      exact commonCoeff_deriv_pos k θ μ hμ p0 c0 j (Nat.pos_of_ne_zero h0) s
  · simp only [if_neg hj]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (unforcedControl_degree k hk θ μ p0 s) (by omega))]
    simpa using hasDerivAt_const s (0:ℝ)

theorem commonVel_equation (k : ℕ) (θ μ : ℝ) (p0 c0 : Polynomial ℝ) (s : ℝ) :
    commonVel k θ μ p0 c0 s+X*derivative (commonPath k θ μ p0 c0 s)=unforcedControl k θ μ p0 s := by
  unfold commonVel; ring

/-- A coefficientwise exponential bound, stronger than just convergence.
Each coefficient has its own finite constant; the full finite vector can
use their finite sum. -/
theorem scalar_modes_envelope (a b c ν s : ℝ) (ha : ν≤a) (hb : ν≤b) (hc : ν≤c) (hs : 0 ≤ s)
    (P Q R : ℝ) :
    |P*decMode a s+Q*forcedMode a b s+R*forcedMode a c s|≤
      (|P|+|Q| *(2/|a-b|)+|R| *(2/|a-c|))*decMode ν s := by
  have h1:=abs_add_le (P*decMode a s+Q*forcedMode a b s) (R*forcedMode a c s)
  have h2:=abs_add_le (P*decMode a s) (Q*forcedMode a b s)
  simp only [abs_mul] at h1 h2
  rw [abs_of_nonneg (show 0 ≤ decMode a s from (Real.exp_pos _).le)] at h2
  have h3:=mul_le_mul_of_nonneg_left (decMode_le a ν s ha hs) (abs_nonneg P)
  have h4:=mul_le_mul_of_nonneg_left (forcedMode_abs_le a b ν s ha hb hs) (abs_nonneg Q)
  have h5:=mul_le_mul_of_nonneg_left (forcedMode_abs_le a c ν s ha hc hs) (abs_nonneg R)
  calc
    _ ≤ |P| *decMode ν s+|Q| *((2/|a-b|)*decMode ν s)+|R| *((2/|a-c|)*decMode ν s) := by linarith
    _ = _ := by ring

theorem qFactorCoeff_envelope (k : ℕ) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (j : ℕ) :
    ∃ C₀≥0, ∀ s≥0, |qFactorCoeff k μ p0 j s|≤C₀*decMode μ s := by
  have hj : 0≤(j:ℝ):=Nat.cast_nonneg _
  refine ⟨|p0.coeff j|+|(1-μ)*p0.eval 0*(profileFactor k).coeff j| *(2/|(j+1:ℝ)-μ|),by positivity,?_⟩
  intro s hs
  simpa [qFactorCoeff] using scalar_modes_envelope (j+1:ℝ) μ μ μ s (by linarith) le_rfl le_rfl hs
    (p0.coeff j) ((1-μ)*p0.eval 0*(profileFactor k).coeff j) 0

theorem commonCoeff_envelope (k : ℕ) (θ μ : ℝ) (hμ : μ<1) (p0 c0 : Polynomial ℝ) (j : ℕ) :
    ∃ C₀≥0, ∀ s≥0, |commonCoeff k θ μ p0 c0 j s|≤C₀*decMode μ s := by
  by_cases hj : j=0
  · exact ⟨0,le_rfl,by intro s hs; simp [commonCoeff,hj]⟩
  have hj' : (1:ℝ)≤j := by exact_mod_cast Nat.pos_of_ne_zero hj
  refine ⟨|c0.coeff j|+|controlSlow k θ μ p0 j| *(2/|(j:ℝ)-μ|)+
    |controlFast k θ μ p0 j| *(2/|(j:ℝ)-(j+1)|),by positivity,?_⟩
  intro s hs
  simpa [commonCoeff,hj] using scalar_modes_envelope (j:ℝ) μ (j+1:ℝ) μ s
    (by linarith) le_rfl (by linarith) hs (c0.coeff j) (controlSlow k θ μ p0 j) (controlFast k θ μ p0 j)

/-- The physical limit is not a premise here. This is a literal
algebraic/differential attaining path on the unforced long sector. -/
theorem unforced_path_equations (k : ℕ) (hk : 0<k) (θ μ : ℝ) (hμ : μ<1)
    (p0 c0 : Polynomial ℝ) (hp : p0.natDegree<k) (hc : c0.natDegree≤k) (hc0 : c0.eval 0=0) :
    qFactorPath k μ p0 0=p0 ∧ commonPath k θ μ p0 c0 0=c0 ∧
    (∀ s, (anchored (qFactorPath k μ p0 s)).eval 1=0 ∧ (commonPath k θ μ p0 c0 s).eval 0=0 ∧
      (qFactorVel k μ p0 s).eval 0= -μ*(qFactorPath k μ p0 s).eval 0 ∧
      commonVel k θ μ p0 c0 s+X*derivative (commonPath k θ μ p0 c0 s)=unforcedControl k θ μ p0 s) ∧
    (∀ j s, HasDerivAt (fun r => (qFactorPath k μ p0 r).coeff j) ((qFactorVel k μ p0 s).coeff j) s) ∧
    (∀ j s, HasDerivAt (fun r => (commonPath k θ μ p0 c0 r).coeff j) ((commonVel k θ μ p0 c0 s).coeff j) s) := by
  refine ⟨qFactorPath_initial k μ p0 hp,commonPath_initial k θ μ p0 c0 hc hc0,?_,
    qFactorPath_deriv k hk μ hμ p0,commonPath_deriv k hk θ μ hμ p0 c0⟩
  intro s
  refine ⟨by simp [anchored],commonPath_anchor k θ μ p0 c0 s,?_,commonVel_equation k θ μ p0 c0 s⟩
  rw [qFactorVel_endpoint k hk μ hμ,qFactorPath_endpoint k hk μ hμ]

end RitzPk.Strip
