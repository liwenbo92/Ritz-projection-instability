import RitzPk.Completion.Public.PolynomialModulusEstimate
import RitzPk.Completion.Public.PolynomialLowerTaylor

/-!
# Taylor interpolation at the continuity endpoint

A top-order oscillation W pays W H^q for values and W H^(q-1)
for secants, with H the actual child diameter. Bounds on the
derivatives of the model are independent of the factor W/H used
temporarily in descending the matching jets.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage.VolumeOscillation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric Filter JetEstimate
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {A W L H : ℝ} {C : ℕ → ℝ}

def Model (F : E d → E d) (S : Set (E d)) (q : ℕ) (W A H : ℝ) : Prop :=
  ∃ p : E d → E d, VectorPolynomial q p ∧
    (∀ x ∈ S, dist (F x) (p x) ≤ W * H^q) ∧
    (∀ x ∈ S, ∀ y ∈ S, dist (p x-F x) (p y-F y) ≤ W * H^(q-1) * dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ S, ‖iteratedFDeriv ℝ j p x‖ ≤ A

/-- A model based entirely on this child. Its derivative bound is
1+A, where A can be chosen once for the finite original mesh. -/
theorem model_of_oscillation {F : E d → E d} {S : Set (E d)}
    (hq : 1 ≤ q) (hc : ∀ x ∈ S, ContDiffAt ℝ q F x)
    (hb : ∀ j : ℕ, j ≤ q → ∀ x ∈ S, ‖iteratedFDeriv ℝ j F x‖ ≤ A)
    (hv : Convex ℝ S) (hs : Bornology.IsBounded S) (hne : S.Nonempty)
    (hH : 0 < diam S) (hu : diam S ≤ 1) (hW : 0 ≤ W) (hw : W ≤ 1)
    (hosc : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ q F x - iteratedFDeriv ℝ q F y‖ ≤ W) :
    Model F S q W (1+A) (diam S) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨p,hp,hm,ht⟩ := PolynomialJets.of_contDiffAt (q := q) hc z hz
  have hpc : ContDiff ℝ q p := hp.smooth.of_le le_top
  have htop (x : E d) (hx : x ∈ S) : gap q p F x ≤ W / diam S * diam S := by
    rw [gap,ht x hx,hm q le_rfl,div_mul_cancel₀ _ hH.ne']
    exact hosc z hz x hx
  have hmatch (j : ℕ) (hjq : j ≤ q) : gap j p F z = 0 := by
    rw [gap,hm j hjq,sub_self,norm_zero]
  have hraw := descend (q := q) hv hs hz (div_nonneg hW hH.le) p F
    (fun _ _ => hpc.contDiffAt) hc hmatch htop
  have he (j : ℕ) (hjq : j ≤ q) (x : E d) (hx : x ∈ S) :
      gap j p F x ≤ W * diam S ^ (q-j) := by
    apply (hraw j hjq x hx).trans_eq
    rw [show q+1-j = q-j+1 by omega,pow_succ]
    field_simp [hH.ne'] <;> ring
  refine ⟨p,hp,?_,?_,?_⟩
  · intro x hx
    have hw' := he 0 (Nat.zero_le _) x hx
    rw [gap_zero,Nat.sub_zero] at hw'
    rw [dist_comm,dist_eq_norm]
    exact hw'
  · have h₁ : (1 : WithTop ℕ∞) ≤ (q : WithTop ℕ∞) := by exact_mod_cast hq
    exact secant hv p F (fun x _ => (hpc.of_le h₁).differentiable one_ne_zero x)
      (fun x hx => ((hc x hx).of_le h₁).differentiableAt one_ne_zero) (he 1 hq)
  · intro j _ hjq x hx
    have hgap : gap j p F x ≤ 1 :=
      (he j hjq x hx).trans ((mul_le_of_le_one_right hW
        (pow_le_one₀ hH.le hu)).trans hw)
    calc
      _ = ‖(iteratedFDeriv ℝ j p x - iteratedFDeriv ℝ j F x) + iteratedFDeriv ℝ j F x‖ :=
        by rw [sub_add_cancel]
      _ ≤ gap j p F x + ‖iteratedFDeriv ℝ j F x‖ := norm_add_le _ _
      _ ≤ 1 + A := add_le_add hgap (hb j hjq x hx)

/-- Interpolate the residual at the entire degree-q lattice. At j=q
the factor H^q exactly offsets H^(-q), including the case q=1. -/
theorem interpolate (M : MappedMesh Ω) (i : Fin M.n) (hq : 1 ≤ q)
    (hW : 0 < W) (hw : W ≤ 1) (hL : 0 < L)
    (hC : ∀ j, 0 < C j) (hnode : NodeRates d q C)
    (hH : 0 < H) (hu : H ≤ 1) (he : AffineControl (toRaw M i) H L)
    (hp : Model (M.T i).forward (M.T i).refCell q W A H) :
    (∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (poly M q i x - (M.T i).forward x) (poly M q i y - (M.T i).forward y) ≤
        (1+C 1*L)*W*H^(q-1)*dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (M.T i).refCell,
      ‖iteratedFDeriv ℝ j (poly M q i) x‖ ≤ A + C j*L^j := by
  obtain ⟨p,hp,hv,hs,hj⟩ := hp
  let a := W*H^q
  have ha : 0 < a := mul_pos hW (pow_pos hH _)
  obtain ⟨f,hf,hb,hrepr⟩ := normalized_remainder M i hq hp ha hv
  let g := f ∘ (toRaw M i).symm
  have hg : ContDiff ℝ ⊤ g := (vector_poly_pullback hf (toRaw M i).symm).smooth
  have hjet (j : ℕ) (x : E d) (hx : x ∈ (M.T i).refCell) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ C j * (L/H)^j :=
    (ChildAffine.iteratedFDeriv_comp_affine_norm f (toRaw M i).symm j x).trans
      (mul_le_mul (hnode f hf hb j _ (toRaw_into M i hx))
        (pow_le_pow_left₀ (norm_nonneg _) (control_symm he hH hL) j)
        (by positivity) (hC j).le)
  constructor
  · have hc : Convex ℝ (M.T i).refCell := by
      rw [M.refSimplex]
      exact convex_convexHull ℝ _
    have hLip : LipschitzOnWith ⟨C 1*(L/H),mul_nonneg (hC 1).le (by positivity)⟩ g
        (M.T i).refCell := by
      apply hc.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hg.differentiable (by simp) z)
      intro z hz
      change ‖fderiv ℝ g z‖ ≤ C 1*(L/H)
      simpa only [norm_iteratedFDeriv_one,pow_one] using hjet 1 z hz
    intro x hx y hy
    have heq (z : E d) : poly M q i z - (M.T i).forward z =
        (p z - (M.T i).forward z) + a • g z := by
      rw [hrepr]
      dsimp only [g]
      abel
    rw [heq x,heq y]
    apply (dist_add_add_le _ _ _ _).trans
    have hh : dist (a • g x) (a • g y) ≤ a*(C 1*(L/H)*dist x y) := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hLip.dist_le_mul x hx y hy) ha.le
    apply (add_le_add (hs x hx y hy) hh).trans_eq
    have hpow : H^q = H^(q-1)*H := by rw [← pow_succ,Nat.sub_add_cancel hq]
    dsimp only [a]
    rw [hpow]
    field_simp [hH.ne'] <;> ring
  · intro j hj0 hjq x hx
    rw [hrepr]
    apply (add_smul_jet p g hp.smooth hg a ha.le j x).trans
    refine add_le_add (hj j hj0 hjq x hx)
      ((mul_le_mul_of_nonneg_left (hjet j x hx) ha.le).trans ?_)
    have hscale := scale_cancel (q := q-1) hH hu hW hL hC
      (show j ≤ q-1+1 by omega)
    rw [Nat.sub_add_cancel hq] at hscale
    apply hscale.trans
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (hC j).le (pow_nonneg hL.le _)) hw

end RitzPk.Completion.Public.PolynomialHistory.NodalImage.VolumeOscillation
