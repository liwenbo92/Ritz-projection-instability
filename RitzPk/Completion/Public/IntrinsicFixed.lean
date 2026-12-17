import RitzPk.Completion.Public.IntrinsicData
import RitzPk.Completion.Public.LipschitzCommonInput
import RitzPk.Completion.Geometry.InverseHolder
import RitzPk.Completion.Geometry.IntrinsicPresentation

/-!
# Fixed exact families on the intrinsic regular presentation

These are initialization and fixed-realization theorems. The direct
moving regular hierarchy has additional localization, normalization
and transport requirements. None of those are assumed here.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped Topology Classical

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem reservoir_of_whole_cell (R : FixedRealization Ω)
    (i : Fin R.mesh.n) (hi : R.mesh.WholeMapAffine i) :
    Nonempty (AffineRealizationReservoir R) := by
  obtain ⟨z,hz⟩ := R.mesh.interiorsNonempty i
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hc := (closedBall_subset_ball (half_lt_self hr)).trans hsub
  exact ⟨⟨closedBall z (r/2),isCompact_closedBall _ _,
    ⟨z,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (half_pos hr))⟩,
    hc.trans (R.mesh.interiorsFit i),i,hi,hc⟩⟩

/-- A new initial mesh with both genuine order-m representatives. -/
theorem intrinsic_regular_initialization (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) m) :
    ∃ R : BoundaryRegularRealization Ω m,
      Nonempty (AffineRealizationReservoir R.toRegularRealization.toFixedRealization) ∧
      (∀ i, Nonempty (RegularCellExtension (R.mesh.T i) m) ∧
        Nonempty (InverseRegularCellExtension (R.mesh.T i) m)) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → HasIntrinsicHolderBoundary Ω m α →
        ∀ i, TopDerivativeHolder m α (R.mesh.T i).forward (R.mesh.T i).refCell ∧
          TopDerivativeHolder m α (R.mesh.T i).inverse (R.mesh.T i).cell) := by
  have hd' : 0 < d := by omega
  obtain ⟨A⟩ := P18.roughGauge_exists hd' hΩ hne (P18.regular_lipschitz (Ω := Ω) hm hr)
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨T,⟨i,hi⟩,_,hcharts⟩ := B.exact_initialization hd' hm hΩ hne hr
  choose a ha using hcharts
  have hf (j : Fin T.mesh.n) : ContDiff ℝ m (T.mesh.T j).forward := by
    rw [ha j]
    exact B.extension_regular hm hr _
  let D (j : Fin T.mesh.n) := Classical.choice (InversePatch.exists_data (T.mesh.T j)
    (by exact_mod_cast hm : (1:WithTop ℕ∞) ≤ m) (hf j) (T.regularCell j).nonsingular)
  let R := InversePatch.boundary T D
  refine ⟨R,reservoir_of_whole_cell _ i hi,?_,?_⟩
  · intro j
    exact ⟨⟨CellwiseLift.regularCell R.toRegularRealization.toFixedRealization j hm
      univ isOpen_univ (subset_univ _) (hf j).contDiffOn⟩,
      ⟨⟨(D j).V,(D j).op,(D j).contains,(D j).regular⟩⟩⟩
  · intro α hp hb hreg j
    have hH (x : E d) (_ : x ∈ (T.mesh.T j).refCell) :
        HigherHolder m α (T.mesh.T j).forward x := by
      rw [ha j]
      exact B.extension_holder hm hp hb hreg _ x
    exact ⟨HolderGerm.on_compact hp (Host.chart_ref_compact (T.mesh.T j))
      (hf j).continuous_iteratedFDeriv'.continuousOn (fun x hx => (hH x hx).2),
      (D j).inverse_holder hm hp hb hH⟩

/-- The same finite set of chart functions also admits smooth inverse
representatives on a single open neighborhood per cell. -/
theorem intrinsic_smooth_global (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedSmoothBoundary (Ω : Set (E d))) :
    ∃ P : SmoothBoundaryPresentation Ω,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (P.realization.mesh.T i).forward) ∧ ∀ q : ℕ,
      ∃ Q : BoundaryPresentation Ω q, Q.realization = P.realization ∧ Q.RateClassR ∧
        Q.Holder 1 := by
  have hd' : 0 < d := by omega
  have hrm (l : ℕ) : HasOneSidedRegularBoundary (Ω : Set (E d)) l := by
    intro z hz
    obtain ⟨G,hG⟩ := hr z hz
    exact ⟨G,hG.of_le (WithTop.coe_le_coe.mpr (le_top : (l : ℕ∞) ≤ ⊤))⟩
  obtain ⟨A⟩ := P18.roughGauge_exists hd' hΩ hne (oneSided_lipschitz_of_C1 (hrm 1))
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨T,⟨i,hi⟩,_,hcharts⟩ := B.exact_initialization hd' le_rfl hΩ hne (hrm 1)
  have hf (j : Fin T.mesh.n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (T.mesh.T j).forward := by
    obtain ⟨a,ha⟩ := hcharts j
    rw [ha]
    apply contDiff_infty.mpr
    intro l
    exact (B.extension_regular (Nat.succ_pos l) (hrm (l+1)) a).of_le
      (by exact_mod_cast Nat.le_succ l)
  let D (j : Fin T.mesh.n) := Classical.choice (InversePatch.exists_data (T.mesh.T j)
    (by simp : (1:WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)) (hf j) (T.regularCell j).nonsingular)
  let R := InversePatch.boundary T D
  obtain ⟨K⟩ := reservoir_of_whole_cell R.toRegularRealization.toFixedRealization i hi
  let P : SmoothBoundaryPresentation Ω := ⟨R,K,fun j => {
    forward := R.regularCell j
    forwardSmooth := (hf j).contDiffOn
    inverse := ⟨(D j).V,(D j).op,(D j).contains,(D j).regular.of_le (by simp)⟩
    inverseSmooth := (D j).regular }⟩
  obtain ⟨hn,hc⟩ := B.direction_spec (B.level_regular le_rfl (hrm 1))
  refine ⟨P,hf,?_⟩
  intro q
  have hfq (j : Fin R.mesh.n) : ContDiff ℝ q (R.mesh.T j).forward :=
    (hf j).of_le (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))
  obtain ⟨Q,hQ,hJ,hH⟩ := P18.GaugeLevel.volume_presentation hd q R hne
    (oneSided_lipschitz_of_C1 (hrm 1)) hfq B.direction hn hc
  have htop (α : ℝ) (hp : 0 < α) (hb : α ≤ 1) : Q.Holder α := by
    apply hH
    intro j
    exact HolderGerm.on_compact hp (Host.chart_ref_compact (R.mesh.T j))
      (hfq j).continuous_iteratedFDeriv'.continuousOn
      (fun x _ => (HigherHolder.smooth (n := q) hp hb ((hf j).contDiffAt (x := x))).2)
  exact ⟨Q,hQ,⟨fun α hp hb => htop α hp hb.le,hJ⟩,htop 1 zero_lt_one le_rfl⟩

theorem intrinsic_smooth_initialization (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedSmoothBoundary (Ω : Set (E d))) :
    ∃ P : SmoothBoundaryPresentation Ω, ∀ q : ℕ,
      ∃ Q : BoundaryPresentation Ω q, Q.realization = P.realization ∧ Q.RateClassR ∧
        Q.Holder 1 := by
  obtain ⟨P,_,h⟩ := intrinsic_smooth_global hd hΩ hne hr
  exact ⟨P,h⟩

/-- One exact regular realization before all solution degrees and the
energy request. Common input is asserted separately only for d ≥ 3. -/
theorem intrinsic_fixed_families (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) m) :
    ∃ R : BoundaryRegularRealization Ω m,
      Nonempty (AffineRealizationReservoir R.toRegularRealization.toFixedRealization) ∧
      (∀ i, Nonempty (RegularCellExtension (R.mesh.T i) m) ∧
        Nonempty (InverseRegularCellExtension (R.mesh.T i) m)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        FixedRealizationStrong R.toRegularRealization.toFixedRealization k hd ell) ∧
      (3 ≤ d → ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        FixedRealizationCommonInput R.toRegularRealization.toFixedRealization hd ell ε) := by
  obtain ⟨R,hK,hcells,_⟩ := intrinsic_regular_initialization hd hm hΩ hne hr
  exact ⟨R,hK,hcells,G02 hd _ hne,fun hd3 ell ε hℓ hε => I03 hd3 _ hne ell ε hℓ hε⟩

theorem intrinsic_smooth_fixed_families (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedSmoothBoundary (Ω : Set (E d))) :
    ∃ P : SmoothBoundaryPresentation Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      FixedRealizationStrong P.realization.toRegularRealization.toFixedRealization k hd ell := by
  obtain ⟨P,_⟩ := intrinsic_smooth_initialization hd hΩ hne hr
  exact ⟨P,G02 hd _ hne⟩

end RitzPk.Completion.Public
