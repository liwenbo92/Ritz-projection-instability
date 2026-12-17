import RitzPk.CopiesV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry Set Metric MeasureTheory
open scoped Classical Distributions ENNReal
variable {n k : ℕ} (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

theorem exact_supply (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1)))
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (M₀ : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M₀) :
    ∃ (D δ b η : ℝ) (Z : AffineSupplyData Ω (fun _ => Ω) (fun _ => hΩ) k), 0 ≤ D ∧ 0 < δ ∧ 0 < b ∧ 0 < η ∧
      ∀ m hm J, let P := Z.supply.complete m hm J
                volume.real (tsupport (P.certificate.input : E (n+1) → ℝ)) ≤ D * P.mesh.maxDiameter^(n+1) ∧
                ∃ s : ℝ, s = dyadic m * η ∧ 0 < s ∧ δ*s ≤ P.mesh.maxDiameter ∧ P.mesh.maxDiameter ≤ b*s ∧
                  ∃ t : E (n+1), ∀ x : E (n+1), P.certificate.input (t + s • x) = (I.input J).w x := by
  obtain ⟨K, start, η, a, b, κ, C,D,δ, hK, hKΩ, hη, ha, ha1, hb, hκ,hD,hδ, hcomplete⟩ :=
    S.scaled_completions hk I hd Ω hΩ hne M₀ H
  let complete : ∀ m, start ≤ m → ∀ J,
      AffineCompletion Ω hΩ k K (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => (hcomplete m hm J).choose
  refine ⟨D,δ,b/η,η,{
    contained := fun _ => le_rfl
    K := K, compact := hK, inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal, gamma := I.growth, reaction := I.reaction, shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := AffineInsertionScale.minConstant_pos I.intercept ha I.ratio_pos
    a_le_one := AffineInsertionScale.minConstant_le_one I.intercept ha.le ha1
      I.ratio_pos.le I.ratio_lt_one.le
    b_pos := hb
    rho_pos := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    rho_lt_one := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    B_nonneg := AffineInsertionScale.energyBase_nonneg I.slope I.ratio_pos.le
    c_pos := I.signal_pos, gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos, shape_pos := hκ
    energy_nonneg := AffineInsertionScale.energyConstant_nonneg C I.ratio
      I.intercept (n+1) hη.le
    supply := {
      complete := complete
      minmax := ?_
      energy := ?_ } },hD,hδ,div_pos hb hη,hη,?_⟩
  · intro m hm J
    have hp := (hcomplete m hm J).choose_spec
    refine ⟨hp.1, ?_, hp.2.2.1⟩
    rw [AffineInsertionScale.min_identity]
    exact hp.2.1
  · intro hd3 m hm J
    have hp := (hcomplete m hm J).choose_spec
    exact hp.2.2.2.1.trans
      (AffineInsertionScale.energy_bound C I.intercept I.slope (n+1) m J
        hη.le I.ratio_pos.le hd3)
  · intro m hm J
    have h := (hcomplete m hm J).choose_spec
    refine ⟨h.2.2.2.2.1,dyadic m*η,rfl,mul_pos (dyadic_pos m) hη,h.2.2.2.2.2.1,
      h.2.2.1.trans_eq ?_,h.2.2.2.2.2.2⟩
    field_simp

end RitzPk.Completion.EnclosedSeed

end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open LocalEnergy Completion RitzMain.Analysis.ScaleSelection
variable {Ω : TopologicalSpace.Opens V} (hΩ : Bornology.IsBounded (Ω : Set V))

def DyadicConclusion (Ω : TopologicalSpace.Opens V)
    (hΩ : Bornology.IsBounded (Ω : Set V)) : Prop :=
  ∃ (G : PhysicalFrameGeometry 2) (φ : TestFunction G.parent ℝ ⊤) (i : Fin G.count),
    let τ := (G.child i).ratio
    G.count = 2 ∧ (∀ u, τ ≤ (G.child u).ratio) ∧ 0 < τ ∧ τ < 1/2 ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∃ x, φ x = 1) ∧ tsupport (φ : V → ℝ) ⊆ (G.frame : Set V) ∧
    Tendsto (rate τ) atTop (𝓝 0) ∧
    ∃ (δ B c₀ η : ℝ), 0 < δ ∧ 0 < B ∧ 0 < c₀ ∧ 0 < η ∧
    ∃ (K : Set V) (κ c γ D : ℝ),
    IsCompact K ∧ K ⊆ (Ω : Set V) ∧ 0 < κ ∧ 0 < c ∧ 1 < γ ∧ 0 ≤ D ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (M : ℕ → BoundaryFittedMesh Ω) (w : ℕ → TestFunction Ω ℝ ⊤) (b : ℝ) (n l : ℕ),
      0 < b ∧ 2 ≤ l ∧
      (∀ j, ∃ (s : ℝ) (t : V), s = dyadic (linearLevel n l j)*η ∧ 0 < s ∧ δ*s ≤ (M j).maxDiameter ∧ (M j).maxDiameter ≤ B*s ∧
        Placed t φ j s (w j) ∧
        ‖H01_gradient Ω (H01_test Ω (w j))‖ =
          ‖H01_gradient G.parent (H01_test G.parent φ)‖ * (Real.sqrt 2)^j ∧
        c₀ ≤ (M j).maxDiameter^2 * maxHessian (w j) * τ^(2*j)) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ j, 1 ≤ j →
        errorSize (M j) hΩ (w j) / ((M j).maxDiameter^2 * maxHessian (w j)) ≤ A * rate τ j) ∧
      (∀ j, (M j).ShapeBound κ ∧ tsupport (w j : V → ℝ) ⊆ K ∧
        (∀ x, 0 ≤ w j x) ∧ eLpNorm (w j : V → ℝ) ∞ (volume.restrict (Ω : Set V)) = 1 ∧
        volume.real (tsupport (w j : V → ℝ)) ≤ D*(M j).maxDiameter^2 ∧
        physicalEssentialSup Ω (H01_test Ω (w j) -
          meshRitz (by decide) Ω hΩ 1 (M j) (H01_test Ω (w j))) ≠ ⊤) ∧
      Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0) ∧
      (∀ j, 1 ≤ j → 0 < (M j).minDiameter ∧
        Λ*(M j).maxDiameter^ν ≤ (M j).minDiameter ∧
        1+|Real.log (M j).minDiameter| ≤ b*(1+(j:ℝ)) ∧
        c*γ^j ≤ outputSize (M j) hΩ (w j)) ∧
      Tendsto (fun j => errorSize (M j) hΩ (w j)) atTop atTop ∧
      (∀ᶠ j in atTop, 0 < (M j).maxDiameter^2 * maxHessian (w j)) ∧
      Tendsto (fun j => errorSize (M j) hΩ (w j) /
        ((M j).maxDiameter^2 * maxHessian (w j))) atTop (𝓝 0)

theorem appendix_A1_dyadic (hne : (Ω : Set V).Nonempty) (M₀ : BoundaryFittedMesh Ω) :
    DyadicConclusion Ω hΩ := by
  obtain ⟨H⟩ := exists_affineHierarchy (by decide) Ω hΩ hne M₀
  obtain ⟨S,I,φ,i,hcount,_,hφ,hx,hf,hi,ht,hm⟩ := seed
  let τ := (S.geometry.child i).ratio
  have hp : 0 < τ := (S.geometry.child i).ratioPos
  obtain ⟨C,hC,hsmall⟩ := smallest φ (fun z => (hφ z).1) hx i
  obtain ⟨D,δ,B,η,P,hD,hδ,hB,hη,harea⟩ := S.exact_supply (by decide) I (by decide) Ω hΩ hne M₀ H
  refine ⟨S.geometry,φ,i,hcount,hm,hp,ht,hφ,hx,hf,rate_zero hp ht,
    δ,B,(δ/C)^2,η,hδ,hB,by positivity,hη,P.K,P.shape,P.c/P.reaction,P.gamma,D,P.compact,P.inAmbient,P.shape_pos,
    div_pos P.c_pos P.reaction_pos,P.gamma_gt_one,hD,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨n,l,hr,b,hl',hb,hstage,hfine,hpoly⟩ :=
    affineSupply_strong (by decide) (fun _ => Ω) (fun _ => hΩ) 1 P.K P.start
      P.a P.b P.rho P.B P.c P.gamma P.reaction P.shape P.energy P.a_pos P.a_le_one P.b_pos
      P.rho_pos P.rho_lt_one P.B_nonneg P.c_pos P.gamma_gt_one
      P.reaction_pos P.energy_nonneg P.supply Λ ν hΛ hν
  let Q := fun j => P.supply.complete (linearLevel n l j) (hr j) j
  let M := fun j => (Q j).mesh
  let w : ℕ → TestFunction Ω ℝ ⊤ := fun j => (Q j).certificate.input
  have he (j : ℕ) : ((Q j).certificate.output (by decide)).toReal = outputSize (M j) hΩ (w j) := by
    unfold outputSize
    rw [show meshRitz (by decide) Ω hΩ 1 (M j) = (affineTrialStage Ω hΩ 1 (M j)).ritz
      (by decide) from (affineTrialStage_ritz Ω hΩ 1 (M j) (by decide)).symm]
    rfl
  have hs (j : ℕ) := size_bounds (M j) hΩ hne (Q j).shape (w j) (Q j).certificate.unit
    (harea _ (hr j) j).1
  have hy : Tendsto (fun j => outputSize (M j) hΩ (w j) /
      (1+|Real.log (M j).minDiameter|)) atTop atTop := by
    have ht := (hpoly 1 zero_le_one).1
    change Tendsto (fun j => ((Q j).certificate.output (by decide)).toReal /
      (1+|Real.log (M j).minDiameter|)^(1:ℝ)) atTop atTop at ht
    simpa only [Real.rpow_one,he] using ht
  have ha : 0 ≤ energyCost Ω P.shape := by
    have hl : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
    have hu := area_unit_pos
    unfold energyCost
    positivity
  have hc := ratio_convergence (A:=2*D*energyCost Ω P.shape) (by positivity)
    (fun j => le_add_of_nonneg_right (abs_nonneg (Real.log (M j).minDiameter)))
    (fun j => show 0 ≤ errorSize (M j) hΩ (w j) from ENNReal.toReal_nonneg)
    (fun j => (hs j).2) hy
  let E₀ := ‖H01_gradient S.geometry.parent (H01_test S.geometry.parent φ)‖
  have hE : 0 ≤ E₀ := norm_nonneg _
  have data (j : ℕ) : ∃ (s : ℝ) (t : V), s = dyadic (linearLevel n l j)*η ∧ 0 < s ∧ δ*s ≤ (M j).maxDiameter ∧ (M j).maxDiameter ≤ B*s ∧
        Placed t φ j s (w j) ∧ ‖H01_gradient Ω (H01_test Ω (w j))‖ = E₀*(Real.sqrt 2)^j ∧
        (δ/C)^2 ≤ (M j).maxDiameter^2 * maxHessian (w j) * τ^(2*j) := by
    obtain ⟨s,hscale,hp',hl,hu,t,hx'⟩ := (harea _ (hr j) j).2
    have hw : Placed t φ j s (w j) := fun x => (hx' x).trans (congrArg (fun f : TestFunction S.geometry.outer ℝ ⊤ => f x) (hi j))
    exact ⟨s,t,hscale,hp',hl,hu,hw,placed_energy t hp' hcount φ j (w j) hw,
      scaled j (w j) hp' hδ hC hl (hsmall j t s hp' (w j) hw)⟩
  refine ⟨M,w,b,n,l,hb,hl',data,?_,fun j => ⟨(Q j).shape,(Q j).certificate.support,(Q j).certificate.nonnegative,
    (Q j).certificate.unit,(harea _ (hr j) j).1,(hs j).1⟩,hfine,?_,?_,hc⟩
  · refine ⟨(1+Real.sqrt (energyCost Ω P.shape*b)*E₀)/(δ/C)^2,by positivity,?_⟩
    intro j hj
    obtain ⟨_,_,_,_,_,_,_,hg,hh⟩ := data j
    exact bound hp hδ hC hb hE hΩ hne (M j) (Q j).shape (w j) j (hstage j hj).2.2.1 hg (hs j).2.1 hh
  · intro j hj
    obtain ⟨hμ,hg,hl,_,hY,_⟩ := hstage j hj
    exact ⟨hμ,hg,hl,hY.trans_eq (he j)⟩
  · apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [hy.eventually (eventually_ge_atTop (max a 0 + 1))] with j hj
    have hn := le_max_right a (0 : ℝ)
    have h₀ := le_max_left a (0 : ℝ)
    have hl := (le_div_iff₀ (by positivity : 0 < 1+|Real.log (M j).minDiameter|)).mp hj
    have he' := (abs_le.mp (hs j).2.1).1
    nlinarith only [hl,he',h₀,mul_nonneg (by linarith : 0 ≤ max a 0+1)
      (abs_nonneg (Real.log (M j).minDiameter))]

end RitzPk.PlanarV5.Copies
end
