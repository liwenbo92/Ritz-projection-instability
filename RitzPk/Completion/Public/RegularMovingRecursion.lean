import RitzPk.Completion.Public.RegularMovingEstimates

/-! Insert only after reconstructing the current unfilled grid. A chart
property stable under restriction (for example a derivative oscillation
bound) can be returned along with the physical construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

abbrev Property (d : ℕ) := ℝ → Set (E d) → (E d → E d) → Prop

def Projects (P : ClosedFaces Ω m) (Q : Property d) (κ t : ℝ) : Prop :=
  ∀ S : RawSubdivision P.realization, NodalImage.RefShape S.mesh κ →
    0 < S.mesh.maxDiameter → P.rate t S.mesh.maxDiameter ≤ 1/2 →
    ∃ Z : ProjectionAt P S (P.rate t S.mesh.maxDiameter),
      ∀ i, Q κ (S.mesh.T i).refCell (Z.g i)

/-- The diameter-independent secant cost t need not be the raw shape
constant κ. Both must be chosen before selecting any grading pair. -/
structure Rule (P : ClosedFaces Ω m) (Q : Property d) : Prop where
  restrict : ∀ {κ U V f}, U ⊆ V → Q κ V f → Q κ U f
  available : ∀ κ : ℝ, 0 < κ → ∃ t : ℝ, 0 < t ∧ Projects P Q κ t

variable {P : ClosedFaces Ω m} {Q : Property d}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W}

structure Setup (P : ClosedFaces Ω m) (Q : Property d) {U : Grid.InitialReservoir P.realization}
    {W : SiblingBank U k} {G : BirthBudget U W} (D : Bounds G) (K : Buffer U) where
  hd : 2 ≤ d
  hm : 1 ≤ m
  reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1
  mobile : Mobile W
  restrict : ∀ {s v f}, s ⊆ v → Q D.κ v f → Q D.κ s f
  cost : ℝ
  cost_pos : 0 < cost
  make : Projects P Q D.κ cost
  start : ℕ
  small : ∀ p, start ≤ p → D.upper*dyadic p ≤ min K.width 1
  ready : ∀ p, start ≤ p → ∀ t, 0 < t → t ≤ D.upper*dyadic p → P.rate cost t ≤ 1/2

theorem setup_exists (hd : 2 ≤ d) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (mobile : Mobile W) (rule : Rule P Q) (D : Bounds G) (K : Buffer U) :
    Nonempty (Setup P Q D K) := by
  obtain ⟨t,ht,hmake⟩ := rule.available D.κ D.hκ
  obtain ⟨s,_,hs⟩ := rate_start P reg t D.upper
  have htend : Tendsto (fun p => D.upper*dyadic p) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul D.upper
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (htend.eventually (gt_mem_nhds (lt_min K.pos zero_lt_one)))
  exact ⟨⟨hd,hm,reg,mobile,(fun hsub hq => rule.restrict hsub hq),t,ht,hmake,max s r,
    fun p hp => (show D.upper*dyadic p < min K.width 1 from
      hr p ((le_max_right _ _).trans hp)).le,
    fun p hp => hs p ((le_max_left _ _).trans hp)⟩⟩

variable {D : Bounds G} {K : Buffer U}

structure Output (T : Setup P Q D K) (j p : ℕ) where
  X : State G j p
  Y : Pair T.hd X.state.subdivision m
  rate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter
  quality : ∀ i, Q D.κ (Y.V.mesh.T i).refCell (Y.V.mesh.T i).forward
  cert : SignedStageCertificate (Y.V.mesh.pkStage k) (cthickening K.width U.support)
    (W.signal*W.gamma^j) W.reaction
  positive : ∀ x, 0 ≤ cert.input x
  energy : ‖H01_gradient Ω (H01_test Ω cert.input)‖^2 ≤
    (dyadic p)^(d-2)*(W.energy*W.normBase^j)^2

def rawCover (S : RawSubdivision R) : ChartRestrictions R.mesh S.mesh id where
  parent := S.parent
  reference _ := AffineMap.id ℝ (E d)
  referenceInto i _ hx := S.referenceInto i hx
  forwardIdentity i _ _ := congrFun (S.forward_eq i) _

abbrev Advance (T : Setup P Q D K) (X : State G j p) (n q : ℕ) :=
  Σ Y : Output T n q,
    ChartRestrictions X.state.subdivision.mesh Y.X.state.subdivision.mesh id

namespace Setup
variable (T : Setup P Q D K)

set_option maxHeartbeats 4800000 in
theorem grow (X : State G j p) (n : ℕ) (hn : j ≤ n)
    (g : ℕ) (hg : 0 < g) (hr : T.start ≤ p+g) :
    Nonempty (Advance T X n (p+g)) := by
  let S := X.fine g
  let t := X.state.host g hg
  have hd : 0 < d := by have := T.hd; omega
  obtain ⟨hs,hu⟩ := D.fine_size hd X g
  have hh := (FixedChart.diameters_pos hd S.mesh).2
  have hsmall := T.ready (p+g) hr _ hh hu
  obtain ⟨Z,hZ⟩ := T.make S hs hh hsmall
  let V := projected Z T.hd T.hm
  obtain ⟨H⟩ := T.mobile p X.state g hg V t rfl (V.chartBiLipschitz t) n
  let N := H.filling
  let X' := X.fill hd g hg N H.boundary n hn H.minimumReference H.shapeReference
  let Y : Pair T.hd X'.state.subdivision m :=
    place Z T.hd T.hm t N H.boundary (X.state.host_inside_domain g hg)
  have hsupport : (V.mesh.T t).cell ⊆ cthickening K.width U.support := by
    rintro _ ⟨x,hx,rfl⟩
    have hval : ‖Z.motion.displacement x‖ ≤ K.width := by
      have hle : S.mesh.maxDiameter ≤ K.width :=
        hu.trans ((T.small (p+g) hr).trans (min_le_left _ _))
      exact (Z.value hh.le le_rfl x).trans ((mul_le_of_le_one_left hh.le
        (hsmall.trans (by norm_num))).trans hle)
    apply mem_cthickening_of_dist_le _ x K.width U.support (X.state.host_inside_support g hg hx)
    change dist (Z.motion.home T.hd x) x ≤ _
    rwa [Z.motion.home_apply,dist_eq_norm,add_sub_cancel_left]
  let cert : SignedStageCertificate (Y.V.mesh.pkStage k) (cthickening K.width U.support)
      (W.signal*W.gamma^n) W.reaction := {
    input := H.certificate.input
    support := fun _ hx => hsupport (H.certificate.support hx)
    unit := H.certificate.unit
    dual := H.certificate.dual
    signal_bound := H.certificate.signal_bound
    allProbe := H.certificate.allProbe }
  have hquality (i : Fin Y.V.mesh.n) : Q D.κ (Y.V.mesh.T i).refCell (Y.V.mesh.T i).forward := by
    let M := right Z T.hd T.hm t N H.boundary
    change Q D.κ (M.mesh.T i).refCell (M.mesh.T i).forward
    rw [M.forward_eq]
    exact T.restrict (M.referenceInto i) (hZ (M.parent i))
  have hrate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter :=
    rate_after T.reg T.cost_pos Z T.hd (FixedHost.maximumLower V t N T.hd H.boundary)
  let O : Output T n (p+g) := ⟨X',Y,hrate,hquality,cert,H.positive,H.energySquared⟩
  exact ⟨⟨O,rawCover ((X.state.fine g).trans (X.state.inserted g hg N H.boundary))⟩⟩

theorem advance (X : State G j p) (n : ℕ) (hn : j ≤ n)
    (q : ℕ) (hp : p < q) (hr : T.start ≤ q) :
    Nonempty (Advance T X n q) := by
  have he : q = p+(q-p) := by omega
  have ha := T.grow X n hn (q-p) (by omega) (by omega)
  rwa [← he] at ha

section Sequence
variable (level : ℕ → ℕ) (hmono : StrictMono level) (hstart : 0 < level 0)
    (hr : ∀ j, T.start ≤ level j)

def first : Output T 0 (level 0) :=
  (Classical.choice (T.advance (State.start G) 0 le_rfl _ hstart (hr 0))).1

def successor (j : ℕ) (X : Output T j (level j)) : Advance T X.X (j+1) (level (j+1)) :=
  Classical.choice (T.advance X.X (j+1) (Nat.le_succ j) _ (hmono (Nat.lt_succ_self j)) (hr _))

def stream : ∀ j, Output T j (level j) :=
  Nat.rec (motive := fun j => Output T j (level j)) (T.first level hstart hr) (fun j X => (T.successor level hmono hr j X).1)

def step (j : ℕ) :
    ChartRestrictions (T.stream level hmono hstart hr j).Y.V.mesh
      (T.stream level hmono hstart hr (j+1)).Y.V.mesh
      ((T.stream level hmono hstart hr j).Y.move.between
        (T.stream level hmono hstart hr (j+1)).Y.move T.hd) :=
  let X := T.stream level hmono hstart hr j
  let E' := T.successor level hmono hr j X
  X.Y.next E'.1.Y E'.2

end Sequence
end Setup

end RitzPk.Completion.Public.RegularPhysical.Moving
