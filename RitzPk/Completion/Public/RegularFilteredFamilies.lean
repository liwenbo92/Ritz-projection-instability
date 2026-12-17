import RitzPk.Completion.Public.RegularFilteredInverse
import RitzPk.Completion.Public.RegularFilteredRule

/-! Simultaneous finite-order normalization on the direct and relative
histories. The choice of rate multiplier precedes the choice of clock. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Metric
open RitzPk.Completion.Geometry PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (normal RefShape)
open scoped Classical NNReal

variable {d k m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {a b κ D H : ℝ} {R : FixedRealization Ω}

theorem finite_package (hd : 2 ≤ d) (hm : 1 ≤ m) (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hH : 0 ≤ H) :
    ∃ G : RegularGeometryConstants, ∀ {Ω : TopologicalSpace.Opens (E d)}
      {k : ℕ} {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω} {b : ℝ}
      {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : Stages R m F a b),
      (∀ j, RefShape (Y.mesh j) κ) →
      (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) D) →
      (∀ j i r, 2 ≤ r → r ≤ m → ∀ x ∈ ((Y.mesh j).T i).refCell,
        ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).forward x‖ ≤ H) →
      ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν, ∃ X : LocalReconstruction R m U G a b,
        X.changeMap = Y.changeMap ∧ X.mesh = (fun j => normal (Y.mesh j)) := by
  obtain ⟨G,ht,h⟩ := forward_package hd hm ha hκ hD hH
  obtain ⟨I,hi⟩ := inverse_package (by omega : 0 < d) hm G
  refine ⟨inverseBudget G I,?_⟩
  intro Ω k C ell Λ ν R b F Y hs hbi hraw
  obtain ⟨U,X,he,he',⟨V⟩⟩ := h Y hs hbi hraw
  exact ⟨U,X.finishForward V ht I (hi X.mesh V X.small),he,he'⟩

theorem direct_local (hd : 2 ≤ d) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants, ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        Nonempty (LocalReconstruction P.realization m F G a b) := by
  obtain ⟨a,b,κ,H,ha,hb,hκ,hH,C,h⟩ := FilteredLift.raw_stages P hd hm reg k hk
  obtain ⟨G,hG⟩ := finite_package hd hm ha hκ (Moving.bound_pos P.realization) hH.le
  refine ⟨a,b,ha,hb,G,C,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,Y,hs,hbi,hraw⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨U,X,_⟩ := hG Y hs hbi hraw
  exact ⟨U,⟨X⟩⟩

set_option maxHeartbeats 4500000 in
/-- Use a common calibrated grid for any raw chart property. Both
the regularity data and the fixed reservoir refer to these stages. -/
theorem core_rule_stages (hd : 2 ≤ d) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k)
    {V : Moving.Property d} (rule : Moving.Rule P V) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Y : Stages P.realization m F a b,
          Y.Preserves K ∧ Moving.Extra V κ Y ∧
          (P.GlobalSmooth → ∀ j i, Nonempty (SmoothCellGeometry ((Y.mesh j).T i))) := by
  cases d with
  | zero => omega
  | succ n =>
    have hd' : 0 < n+1 := by omega
    obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
    obtain ⟨H,A,κ,lo,up,hs,hκ,_,_,grid⟩ := Active.calibrated P K hd hk seed
    obtain ⟨t,ht,make⟩ := rule.available κ hκ
    obtain ⟨f,hf,hsmall⟩ := rate_start P reg t up
    obtain ⟨s,g,hfs,hready⟩ := ready_exists H (Calibration.base_nonneg H) f
    have hs0 := hf.trans hfs
    have ha := ProjectionAt.multiplier_pos P ht
    refine ⟨ProjectionAt.multiplier P t,H.boundaryLower/H.coarseUpper,κ,ha,
      div_pos H.boundaryLower_pos H.coarseUpper_pos,hκ,A.structural,?_⟩
    intro ell hell Λ ν hΛ hν
    obtain ⟨W,paid,_,_,_,_,he⟩ := single_levels (charge_pos (ν := ν) H hΛ)
      H.rho_pos H.rho_lt_one.le hν 1 s g
    obtain ⟨X,sz,hmx⟩ := grid W he (H.minimumClockGap_pos.trans_le hready.separated) hs0
    have hj (j : ℕ) := (FixedChart.diameters_pos hd' (X.raw j).mesh).2
    have hf' (j : ℕ) : f ≤ W.m j := (hfs.trans W.ready).trans (W.m_mono (Nat.zero_le _))
    choose Z hz using fun j => make (X.raw j) (sz.shape j) (hj j)
      (hsmall (W.m j) (hf' j) _ (hj j) (hmx j).2)
    obtain ⟨F,Q,hQ,hK,hg⟩ := assembleAt (P := P) (W := W) ht hd hm reg K hs hκ
      he X sz Z hready hell hΛ hν paid
    refine ⟨F,Q,hK,⟨?_,?_,?_⟩,hg⟩
    · intro j
      rw [hQ j]
      exact sz.shape j
    · intro j
      rw [hQ j]
      intro i
      exact ((Z j).image hd).tile_bound i ((X.raw j).common_biLipschitz i)
    · intro j
      rw [hQ j]
      exact hz j

set_option maxHeartbeats 4500000 in
/-- The reference shape and the projection rate parameter have
different roles. Keep the calibrated distortion equality at κ and
choose the start level using the cost t of the filtered projection. -/
theorem filtered_core_local (hd : 2 ≤ d) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants, ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Q : LocalReconstruction P.realization m F G a b, Q.Preserves K := by
  obtain ⟨B,hB,rule⟩ := FilteredLift.order_rule P (by omega) reg
  obtain ⟨a,b,κ,ha,hb,hκ,C,h⟩ := core_rule_stages hd hm P reg K k hk rule
  obtain ⟨G,hG⟩ := finite_package hd hm ha hκ (Moving.bound_pos P.realization) (hB κ).le
  refine ⟨a,b,ha,hb,G,C,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,Q,hK,⟨hs,hbi,hraw⟩,_⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨U,Y,hY,_⟩ := hG Q hs hbi (fun j i r hr hrm => (hraw j i r hr hrm).2)
  refine ⟨U,Y,hK.support,?_⟩
  rw [hY]
  exact hK.fixed

end RitzPk.Completion.Public.RegularPhysical
