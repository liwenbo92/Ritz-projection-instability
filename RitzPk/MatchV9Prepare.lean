import RitzPk.MatchV9Target
import RitzPk.BraidV9Lip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace RitzPk.FitV9.Tube.Fold.Match
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology NNReal ContDiff Distributions
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

open PersistentFrozen Inputs
variable {v : ℕ} {V : Target Ω v}

theorem prepare (V : Target Ω q) (hd : 2 ≤ n+1) (hq : 0 < q) (hB : Buffer Ω B)
    (hκ : 0 < κ) (hlo : 0 < lo) :
    ∃ (G : PolynomialGeometryConstants) (first : ℕ), graphCost (n+1) V.cost ≤ G.transport ∧
      ∀ m : ℕ, first ≤ m → ∀ T : RawSubdivision V.R,
        (∃ Q : Order T.mesh, ∀ i, T.parent i ≠ V.I.subdivision.parent V.I.cell →
          State.Direct V.roots.order (V.roots.offset + m) T Q i) →
        RefShape T.mesh κ → lo * dyadic m ≤ T.mesh.maxDiameter →
        ∃ Y : Stage T.realization q V.cost, Y.home = V.P (V.roots.offset+m) ∧
          EqOn Y.home id V.core ∧ EqOn Y.home id (ball 0 V.r)ᶜ ∧ C1Controlled G B (V.cost+1) Y := by
  obtain ⟨C,r,l,hC,hr,hglue⟩ := V.budget
  have hd' : 0 < n+1 := by omega
  let K := V.cost
  have hK : 0 < (K:ℝ) := V.positive
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  obtain ⟨L,hL,hnorm⟩ := subdivision_metric_with K hd' V.R hκ
  obtain ⟨F,hF,hfor⟩ := stage_forward_linear_with K hd' hq
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates_with K hd' hq hL
  let t := dyadic V.roots.offset
  have ht : 0 < t := dyadic_pos V.roots.offset
  have hscale (m : ℕ) : dyadic (V.roots.offset+m) = t * dyadic m :=
    pow_add (1/2 : ℝ) _ _
  let a := lo/(K:ℝ)
  have ha : 0 < a := div_pos hlo hK
  let G : PolynomialGeometryConstants := {
    comparison := C*t/a
    comparison_pos := div_pos (mul_pos hC ht) ha
    chartRadius := r
    chartRadius_pos := hr
    chartSlope := l
    normalized := L
    normalized_pos := hL
    forward := F
    forward_pos := hF
    inverse := I
    inverse_pos := hI
    transport := max 1 (graphCost (n+1) K)
    transport_pos := zero_lt_one.trans_le (le_max_left _ _) }
  have hv : Tendsto (fun m => C*t*dyadic m) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul (C*t)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hglue
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨G,max m₀ m₁,le_max_right _ _,?_⟩
  intro m hm S hfollow hs hlo'
  obtain ⟨hf,hb,ho,hi,hchart,hval,hZ⟩ := hm₀ (V.roots.offset+m) (by omega)
  let X : Motion S.realization q K := ⟨hq,_,hf,hb,hZ S hfollow⟩
  have hmetric := hnorm S hs X
  let Y := X.stage hd' hmetric
  have hlower : a*dyadic m ≤ Y.mesh.maxDiameter := by
    rw [show a = lo/(K:ℝ) from rfl,div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm _ (K:ℝ)]
    exact hlo'.trans Y.maximum.1
  have hv' (x) : dist (Y.home x) x ≤ C*t*dyadic m := by
    apply (hval x).trans_eq
    rw [hscale]
    ring
  have hv'' : C*t*dyadic m ≤ C*t/a*Y.mesh.maxDiameter := by
    calc
      _ = C*t/a*(a*dyadic m) := by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_pos (mul_pos hC ht) ha).le
  refine ⟨Y,rfl,hi,ho,⟨?_,hchart,hmetric,fun x => (hv' x).trans hv'',?_,hfor Y,hinv Y hmetric⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hB x hx _ ((hv' x).trans (hm₁ m (by omega)).le)
  · intro x y
    rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (Y.lip.dist_le_mul x y) le_rfl)

end RitzPk.FitV9.Tube.Fold.Match
end
