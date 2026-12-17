import RitzPk.MovingSupply
import RitzPk.MovingSeparation
import RitzPk.SmoothMoving

/-!
# Local chart estimates with a common small-motion threshold

The property is on actual chart data and is preserved by restriction.
It can carry all derivative orders together or a prescribed finite
order. The displacement is compared with the dyadic sibling level.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Direct
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference RitzPk.Completion.Geometry.PersistentFrozen
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d n k m j p : ℕ}

variable {Ω : TopologicalSpace.Opens (E d)} {P : ClosedFaces Ω m}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U} {Q : MappedCell d → Prop}

structure Maker (P : ClosedFaces Ω m) {U : Grid.InitialReservoir P.realization}
    {W : SiblingBank U k} {G : BirthBudget U W} (D : Bounds G)
    (Q : MappedCell d → Prop) (hd : 2 ≤ d) (hm : 1 ≤ m) (t : ℝ) : Prop where
  restrict : ∀ {V : FixedRealization Ω} (N : RawSubdivision V) (i : Fin N.mesh.n),
    Q (V.mesh.T (N.parent i)) → Q (N.mesh.T i)
  make : ∀ p (S : RawSubdivision P.realization), NodalImage.RefShape S.mesh D.κ →
    S.mesh.maxDiameter ≤ D.upper*dyadic p →
    (∀ i, ((S.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty →
      D.l / FixedChart.commonChartBound P.realization * dyadic p ≤ diam (S.mesh.T i).cell) →
    0 < S.mesh.maxDiameter → P.rate t S.mesh.maxDiameter ≤ 1/2 →
    ∃ Z : ProjectionAt P S (P.rate t S.mesh.maxDiameter),
      ∀ i, Q ((projected Z hd hm).mesh.T i)

structure Start (P : ClosedFaces Ω m) {U : Grid.InitialReservoir P.realization}
    {W : SiblingBank U k} {G : BirthBudget U W} (D : Bounds G) (K : Buffer U)
    (Q : MappedCell d → Prop) where
  hd : 2 ≤ d
  hm : 1 ≤ m
  reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1
  cost : ℝ
  cost_pos : 0 < cost
  rule : Maker P D Q hd hm cost
  start : ℕ
  small : ∀ p, start ≤ p → D.upper*dyadic p ≤ min K.width 1
  ready : ∀ p, start ≤ p → ∀ t, 0 < t → t ≤ D.upper*dyadic p →
    P.rate cost t ≤ 1/2 ∧ P.rate cost t * D.upper ≤ movingTolerance U

theorem start_exists {hd : 2 ≤ d} {hm : 1 ≤ m} {t : ℝ}
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (ht : 0 < t) (H : Maker P D Q hd hm t) (K : Buffer U) : Nonempty (Start P D K Q) := by
  have htol : 0 < min (1/2:ℝ) (movingTolerance U / D.upper) :=
    lt_min (by norm_num) (div_pos (movingTolerance_pos U) D.upper_pos)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.tendsto_nhds_nhds.mp (P.rate_limit reg t) _ htol
  have htend : Tendsto (fun p => D.upper*dyadic p) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul D.upper
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (htend.eventually (gt_mem_nhds (lt_min hδ (lt_min K.pos zero_lt_one))))
  have hsize (p : ℕ) (hp : s ≤ p) : D.upper*dyadic p < min δ (min K.width 1) := hs p hp
  refine ⟨⟨hd,hm,reg,t,ht,H,s,fun p hp => (hsize p hp).le.trans (min_le_right _ _),?_⟩⟩
  intro p hp z hz hu
  have he : dist z 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hz]
    exact hu.trans_lt ((hsize p hp).trans_le (min_le_left _ _))
  have hb := hsmall he
  rw [Real.dist_eq,sub_zero] at hb
  have hv := (le_abs_self _).trans hb.le
  exact ⟨hv.trans (min_le_left _ _),(le_div_iff₀ D.upper_pos).mp (hv.trans (min_le_right _ _))⟩

theorem Start.motion {S : RawSubdivision P.realization} (T : Start P D K Q)
    (hr : T.start ≤ p) (hh : 0 < S.mesh.maxDiameter) (hu : S.mesh.maxDiameter ≤ D.upper*dyadic p)
    (Z : ProjectionAt P S (P.rate T.cost S.mesh.maxDiameter)) (x : E d) :
    dist (Z.motion.home T.hd x) x ≤ K.width ∧
    dist (Z.motion.home T.hd x) x ≤ movingTolerance U * dyadic p := by
  rw [Z.motion.home_apply,dist_eq_norm,add_sub_cancel_left]
  have h := Z.value hh.le le_rfl x
  obtain ⟨h₁,h₂⟩ := T.ready p hr _ hh hu
  constructor
  · exact h.trans ((mul_le_of_le_one_left hh.le (h₁.trans (by norm_num))).trans
      (hu.trans ((T.small p hr).trans (min_le_left _ _))))
  · refine h.trans ((mul_le_mul_of_nonneg_left hu Z.nonnegative).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (dyadic_pos _).le

theorem of_rule (hd : 2 ≤ d) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {q : Property d} (h : Rule P q) (D : Bounds G) (K : Buffer U) :
    Nonempty (Start P D K (fun T => q D.κ T.refCell T.forward)) := by
  obtain ⟨t,ht,he⟩ := h.available D.κ D.hκ
  refine start_exists (hd := hd) (hm := hm) reg ht ⟨?_,?_⟩ K
  · intro V N i hi
    rw [N.forward_eq]
    exact h.restrict (N.referenceInto i) hi
  · intro p V hs _ _ hp hr
    obtain ⟨Z,hZ⟩ := he V hs hp hr
    exact ⟨Z,hZ⟩

open FilteredLift
def SmoothAt (H : ℕ → ℝ) (T : MappedCell d) : Prop :=
  Nonempty (SmoothCellGeometry T) ∧ ∀ r, 2 ≤ r → ∀ x ∈ T.refCell,
    ‖iteratedFDeriv ℝ r T.forward x‖ ≤ H r

theorem of_smooth {P : ClosedFaces Ω 1} {U : Grid.InitialReservoir P.realization}
    {W : SiblingBank U k} {G : BirthBudget U W}
    (hd : 2 ≤ d) (hg : P.GlobalSmooth) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (D : Bounds G) (K : Buffer U) :
    ∃ H : ℕ → ℝ, (∀ r, 0 < H r) ∧ Nonempty (Start P D K (SmoothAt H)) := by
  obtain ⟨t,ht,H,hH,hmake⟩ := smooth_maker P hg (by omega) reg D.hκ
    (div_pos D.hl (FixedChart.commonChartBound_pos P.realization)) D.upper
  refine ⟨H,hH,start_exists (hd := hd) (hm := le_rfl) reg ht ⟨?_,?_⟩ K⟩
  · intro V N i hi
    refine ⟨⟨Moving.Smooth.restrictSmooth N i (Classical.choice hi.1)⟩,?_⟩
    intro r hr x hx
    rw [N.forward_eq]
    exact hi.2 r hr x (N.referenceInto i hx)
  · intro p S hs hu hb hh he
    obtain ⟨Z,hZ⟩ := hmake p S hs hu hb hh he
    exact ⟨Z,fun i => ⟨⟨Z.smooth hd le_rfl hg i⟩,fun r hr => (hZ i r hr).2⟩⟩

end RitzPk.Completion.Public.RegularPhysical.Moving.Direct
