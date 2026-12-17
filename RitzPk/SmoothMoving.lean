import RitzPk.Completion.Public.RegularSmoothFamily
import RitzPk.Completion.Public.RegularMovingStages

/-!
# One smooth moving hierarchy without a supplied affine reservoir

This is the moving recursion with a level-dependent projection. A
boundary cell at the unfilled level has a lower diameter bound at
that level. This permits the common smooth filter schedule. Both
directions of the smooth representative survive the host insertion.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Smooth
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

open FilteredLift

def restrictSmooth {V : FixedRealization Ω} (T : RawSubdivision V) (i : Fin T.mesh.n)
    (h : SmoothCellGeometry (V.mesh.T (T.parent i))) : SmoothCellGeometry (T.mesh.T i) where
  forward := restrictRegular T i h.forward
  forwardSmooth := by rw [T.forward_eq]; exact h.forwardSmooth
  inverse := restrictInverse T i h.inverse
  inverseSmooth := by rw [T.inverse_eq]; exact h.inverseSmooth

theorem boundary_size (D : Bounds A) (X : State A j p) (g : ℕ)
    (i : Fin (X.fine g).mesh.n)
    (hi : (((X.fine g).mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty) :
    D.l / FixedChart.commonChartBound R * dyadic (p+g) ≤
      diam ((X.fine g).mesh.T i).cell := by
  let S := X.fine g
  have h := D.control (X.children g) (X.invariant.grid g) (X.clean_children g)
  have hsize := (FixedChart.image_diameter_bounds (S.mesh.T i) (S.common_biLipschitz i)
    (Set.Subset.refl _) (Host.chart_ref_compact _)).1
  rw [Host.chart_forward_image] at hsize
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right ((h i).2.2.2 hi)
    (FixedChart.commonChartBound_pos R).le).trans hsize

variable {P : ClosedFaces Ω 1}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W}

structure Setup (P : ClosedFaces Ω 1) {U : Grid.InitialReservoir P.realization}
    {W : SiblingBank U k} {G : BirthBudget U W} (D : Bounds G) (K : Buffer U) where
  hd : 2 ≤ d
  reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1
  mobile : Mobile W
  smooth : P.GlobalSmooth
  cost : ℝ
  cost_pos : 0 < cost
  H : ℕ → ℝ
  positive : ∀ r, 0 < H r
  make : ∀ p (S : RawSubdivision P.realization), NodalImage.RefShape S.mesh D.κ →
    S.mesh.maxDiameter ≤ D.upper*dyadic p →
    (∀ i, ((S.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty →
      D.l / FixedChart.commonChartBound P.realization * dyadic p ≤ diam (S.mesh.T i).cell) →
    0 < S.mesh.maxDiameter → P.rate cost S.mesh.maxDiameter ≤ 1/2 →
    ∃ Z : ProjectionAt P S (P.rate cost S.mesh.maxDiameter),
      ∀ i r, 2 ≤ r → AtOrder r (S.mesh.T i).refCell (H r) (Z.g i)
  start : ℕ
  small : ∀ p, start ≤ p → D.upper*dyadic p ≤ min K.width 1
  ready : ∀ p, start ≤ p → ∀ t, 0 < t → t ≤ D.upper*dyadic p → P.rate cost t ≤ 1/2

theorem setup_exists (hd : 2 ≤ d) (hg : P.GlobalSmooth)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (mobile : Mobile W) (D : Bounds G) (K : Buffer U) :
    Nonempty (Setup P D K) := by
  obtain ⟨t,ht,H,hH,hmake⟩ := smooth_maker P hg (by omega) reg D.hκ
    (div_pos D.hl (FixedChart.commonChartBound_pos P.realization)) D.upper
  obtain ⟨s,_,hs⟩ := rate_start P reg t D.upper
  have htend : Tendsto (fun p => D.upper*dyadic p) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul D.upper
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (htend.eventually (gt_mem_nhds (lt_min K.pos zero_lt_one)))
  exact ⟨⟨hd,reg,mobile,hg,t,ht,H,hH,hmake,max s r,
    fun p hp => (show D.upper*dyadic p < min K.width 1 from
      hr p ((le_max_right _ _).trans hp)).le,
    fun p hp => hs p ((le_max_left _ _).trans hp)⟩⟩

variable {D : Bounds G} {K : Buffer U}

structure Output (T : Setup P D K) (j p : ℕ) where
  X : State G j p
  Y : Pair T.hd X.state.subdivision 1
  rate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter
  quality : ∀ i r, 2 ≤ r → ∀ x ∈ (Y.V.mesh.T i).refCell,
    ‖iteratedFDeriv ℝ r (Y.V.mesh.T i).forward x‖ ≤ T.H r
  smooth : ∀ i, Nonempty (SmoothCellGeometry (Y.V.mesh.T i))
  cert : SignedStageCertificate (Y.V.mesh.pkStage k) (cthickening K.width U.support)
    (W.signal*W.gamma^j) W.reaction
  positive : ∀ x, 0 ≤ cert.input x
  energy : ‖H01_gradient Ω (H01_test Ω cert.input)‖^2 ≤
    (dyadic p)^(d-2)*(W.energy*W.normBase^j)^2

abbrev Advance (T : Setup P D K) (X : State G j p) (n q : ℕ) :=
  Σ Y : Output T n q,
    ChartRestrictions X.state.subdivision.mesh Y.X.state.subdivision.mesh id

namespace Setup
variable (T : Setup P D K)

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
  obtain ⟨Z,hZ⟩ := T.make (p+g) S hs hu (boundary_size D X g) hh hsmall
  let V := projected Z T.hd le_rfl
  obtain ⟨H⟩ := T.mobile p X.state g hg V t rfl (V.chartBiLipschitz t) n
  let N := H.filling
  let X' := X.fill hd g hg N H.boundary n hn H.minimumReference H.shapeReference
  let Y : Pair T.hd X'.state.subdivision 1 :=
    place Z T.hd le_rfl t N H.boundary (X.state.host_inside_domain g hg)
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
  let M := right Z T.hd le_rfl t N H.boundary
  have hquality (i : Fin Y.V.mesh.n) (r : ℕ) (hr : 2 ≤ r) :
      ∀ x ∈ (Y.V.mesh.T i).refCell, ‖iteratedFDeriv ℝ r (Y.V.mesh.T i).forward x‖ ≤ T.H r := by
    change ∀ x ∈ (M.mesh.T i).refCell, ‖iteratedFDeriv ℝ r (M.mesh.T i).forward x‖ ≤ T.H r
    rw [M.forward_eq]
    exact fun x hx => (hZ (M.parent i) r hr).2 x (M.referenceInto i hx)
  have hsmooth (i : Fin Y.V.mesh.n) : Nonempty (SmoothCellGeometry (Y.V.mesh.T i)) :=
    ⟨restrictSmooth M i (Z.smooth T.hd le_rfl T.smooth (M.parent i))⟩
  have hrate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter :=
    rate_after T.reg T.cost_pos Z T.hd (FixedHost.maximumLower V t N T.hd H.boundary)
  let O : Output T n (p+g) := ⟨X',Y,hrate,hquality,hsmooth,cert,H.positive,H.energySquared⟩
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

end RitzPk.Completion.Public.RegularPhysical.Moving.Smooth
