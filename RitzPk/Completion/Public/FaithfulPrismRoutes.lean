import RitzPk.Completion.Public.FaithfulSelection
import RitzPk.Completion.Geometry.SurfaceLip

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric RitzPk.Completion.Geometry
open scoped Topology NNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem G15_surplus_tail_of_fitted_prisms (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy)
    (B₀ : PrismBounds) (fit : FitsNodalPrisms P Q B₀) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => Q.surplusTail P.height m+(heightScale m)^2) B k hd C ell Λ ν F,
            StrictMono X.level ∧ ∀ J p, p ∈ frontier (P.proxy : Set (E d)) →
              X.height J p = Q.nodal (X.level J) P.height p -
                2*Q.surplusTail P.height (X.level J)-A₀*(heightScale (X.level J))^2) := by
  have hp : 0 < d := by omega
  obtain ⟨L,hslope⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  obtain ⟨C,ε,hC,hε,extend⟩ :=
    SecantAmbient.exists_uniform hp B₀.error B₀.error_nonneg B₀.lip
  obtain ⟨A,hA,hlate⟩ := P.surplus_height_bounds hp Q L C hC.le
  let e := fun m => Q.surplusTail P.height m+(heightScale m)^2
  let shift := fun m => 2*Q.surplusTail P.height m+A*(heightScale m)^2
  have heq : Q.surplusShiftedHeight P.height A =
      fun m x => Q.nodal m P.height x - shift m := by
    funext m x
    unfold SurfaceP1Hierarchy.surplusShiftedHeight shift
    ring
  rw [heq] at hlate
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero] using
      (P.surplusTail_small hp Q).add (heightScale_tendsto_zero.pow 2)
  have route : HeightRoute P Q e shift id L C := by
    refine ⟨fun _ _ h => h,⟨0,fun t _ => ⟨t,le_rfl,by simp only [id_eq]; omega⟩⟩,
      fun m => le_add_of_nonneg_left (Q.surplusTail_nonneg P.height m),hlim,
      ⟨3+A,by positivity,?_⟩,fun m => hslope m (shift m),hlate⟩
    intro m x hx
    have h := Q.surplusShiftedHeight_gap P.proxyBounded P.height
      P.heightLipschitz.continuousOn (P.summable_surplus hp Q) A m x hx
    rw [heq] at h
    have hs := Q.surplusTail_nonneg P.height m
    refine ⟨(add_nonneg hs (mul_nonneg hA.le (sq_nonneg _))).trans h.1,h.2.trans ?_⟩
    unfold e
    nlinarith [mul_nonneg hA.le hs,sq_nonneg (heightScale m)]
  obtain ⟨Z⟩ := fit.background hp hC hε extend route
  refine ⟨A,hA,?_⟩
  intro k hk ell hell
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨T,hT⟩ := Z.strong hd hk hell route.increasing route.windows seed
  refine ⟨Z.bounds,T,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,_,hs,hh⟩ := hT Λ ν hΛ hν
  refine ⟨F,X,hs rfl,?_⟩
  intro J x _
  rw [hh]
  unfold shift
  ring

/-- An alternative to the open projection in DomainRefinements. -/
theorem surplus_families_of_fitted_prisms (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (B₀ : PrismBounds) (fit : FitsNodalPrisms P Q B₀) :
    SurplusFamilies hd P Q := by
  obtain ⟨_,_,hfamily⟩ := G15_surplus_tail_of_fitted_prisms hd P Q B₀ fit
  intro k hk ell hell
  obtain ⟨B,C,hold⟩ := hfamily k hk ell hell
  refine ⟨B,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX,_⟩ := hold Λ ν hΛ hν
  exact ⟨F,X,hX⟩

theorem G14_linear_of_fitted_prisms (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (B₀ : PrismBounds) (fit : FitsNodalPrisms P Q B₀)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F,
        StrictMono X.level) :=
  faithful_linear_rate hd P Q (surplus_families_of_fitted_prisms hd P Q B₀ fit) k hk ell hell

theorem G14_C1_height_of_fitted_prisms (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy)
    (B₀ : PrismBounds) (fit : FitsNodalPrisms P Q B₀) (hreg : MacroHeightC1 P Q) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ ω t) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
          (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
            (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F,
              StrictMono X.level) :=
  G14_C1_height_of_surplus hd P Q (surplus_families_of_fitted_prisms hd P Q B₀ fit) hreg

theorem G14_holder_height_of_fitted_prisms (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)

    (B₀ : PrismBounds) (fit : FitsNodalPrisms P Q B₀) (hreg : MacroHeightHolder P Q α) :
    ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F,
            StrictMono X.level) :=
  G14_holder_height_of_surplus hd P Q α hα hα1 (surplus_families_of_fitted_prisms hd P Q B₀ fit) hreg

end RitzPk.Completion.Public
