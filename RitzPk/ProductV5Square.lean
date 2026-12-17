import RitzPk.AssembleV5Green
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

include P in
theorem rep_zero [Nonempty ι] (v : F) {x : V} (hx : x ∉ Ω) :
    rep hΩ M v x = 0 := by
  obtain ⟨_,g,_,hl,_,hs,he,_,_⟩ := Completion.Geometry.Host.exists_fullPk_compactRepresentative M hΩ v
  obtain ⟨hc,hv⟩ := (rep_exists M v hΩ).choose_spec
  have h : rep hΩ M v = g := Measure.eq_of_ae_eq (hv.symm.trans he) hc hl.continuous
  rw [h]
  have hi := interior_maximal ((subset_closure (s:=Function.support g)).trans hs)
    hl.continuous.isOpen_support
  rw [P.inside_eq] at hi
  exact not_ne_iff.mp (fun hn => hx (hi hn))

theorem affine_smooth (p : Aff) : ContDiff ℝ ∞ p :=
  (⟨p,p.continuous_of_finiteDimensional⟩ : V →ᴬ[ℝ] ℝ).contDiff

theorem affine_hessian (p : Aff) (hf : ContDiff ℝ ∞ f) (x : V) :
    hsquare (f - ⇑p) x = hsquare f x := by
  let q : V →ᴬ[ℝ] ℝ := ⟨p,p.continuous_of_finiteDimensional⟩
  have hd (a b : V) : D a (D b (f - ⇑q)) x = D a (D b f) x := by
    rw [directional_sub _ (diff hf) (diff q.contDiff),
      directional_sub _ (diff (smoothD hf b)) (diff (smoothD q.contDiff b))]
    have he : D b (⇑q) = fun _ => q.contLinear b := by
      ext y; rw [directional,q.fderiv]
    rw [he]
    simp [directional]
  change hsquare (f - ⇑q) x = _
  simp only [hsquare,hd]

def weight (z : V) := den 0 z

theorem weight_eq (z x : V) : weight z x = ‖x-z‖^2 := by simp [weight,den]

theorem weight_two (z x a b : V) :
    D a (D b (weight z)) x = 2 * inner ℝ b a := by
  have hd : D b (weight z) = (2:ℝ) • lin b z := by
    ext y
    simp [weight,dden,lin,real_inner_comm b]
  rw [hd,directional_smul _ _ (diff (lin_smooth _ _)),dlin]
  rfl

theorem sq4 (a b c d : ℝ) : (a+b+(c+d))^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),
    sq_nonneg (b-d),sq_nonneg (c-d)]

theorem weight_entry (hf : ContDiff ℝ ∞ f) (z x : V) (i j : Fin 2) :
    D (B i) (D (B j) (weight z * f)) x ^2 ≤
      16*f x ^2 + 32 * (‖x-z‖^2 * ‖gradient f x‖^2) +
      4 * (‖x-z‖^2)^2 * D (B i) (D (B j) f) x ^2 := by
  have h1 (i j : Fin 2) :
      (D (B i) (weight z) x * D (B j) f x)^2 ≤ 4 * (‖x-z‖^2 * ‖gradient f x‖^2) := by
    rw [weight,dden,real_inner_comm (B i),mul_pow,mul_pow,mul_assoc]
    have hl : inner ℝ (B i) (x-z) ^ 2 ≤ ‖x-z‖^2 :=
      coord_sq z x (B i) (OrthonormalBasis.norm_eq_one B i).le
    norm_num only
    exact mul_le_mul_of_nonneg_left (mul_le_mul hl (component_le f j x)
      (sq_nonneg _) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)
  have h2 : (D (B i) (D (B j) (weight z)) x * f x)^2 ≤ 4 * f x ^2 := by
    rw [weight_two,OrthonormalBasis.inner_eq_ite]
    split <;> nlinarith [sq_nonneg (f x)]
  have hw : ContDiff ℝ ∞ (weight z) := den_smooth z 0
  rw [dprod hw hf]
  refine (sq4 _ _ _ _).trans ?_
  change 4 * ((D (B i) (D (B j) (weight z)) x * f x)^2 +
    (D (B j) (weight z) x * D (B i) f x)^2 +
    (D (B i) (weight z) x * D (B j) f x)^2 +
    (weight z x * D (B i) (D (B j) f) x)^2) ≤ _
  rw [weight_eq]
  linarith only [h1 i j,h1 j i,h2]

theorem weight_hess (hf : ContDiff ℝ ∞ f) (z x : V) :
    hsquare (weight z * f) x ≤ 64*f x ^2 + 128 * (‖x-z‖^2 * ‖gradient f x‖^2) +
      4 * (‖x-z‖^2)^2 * hsquare f x := by
  simp only [hsquare,Fin.sum_univ_two]
  linarith only [weight_entry hf z x 0 0,weight_entry hf z x 0 1,
    weight_entry hf z x 1 0,weight_entry hf z x 1 1]

end Assembly

end RitzPk.PlanarV5.Regular
