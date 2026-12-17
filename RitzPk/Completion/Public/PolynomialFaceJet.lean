import RitzPk.Completion.Public.PolynomialAnchoredModulus
import RitzPk.Completion.Geometry.HigherHolder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A calculus of jets measured by the original boundary modulus

A face projection can have deficient rank. Use the chain rule at the
supplied ambient representatives, with an open differentiability germ
at each point. All oscillation estimates themselves concern pairs in
the closed set. In particular the extension is never sampled off the
original face in the estimate. Only the original modulus occurs, even
under a large affine dilation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.FaceJet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzPk.Completion.Geometry
open scoped Classical Topology BigOperators NNReal

variable {d q n : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {S K : Set (E d)}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : E d → V}

structure Good (P : BoundaryPresentation Ω q) (n : ℕ) (S : Set (E d))
    (f : E d → V) : Prop where
  convex : Convex ℝ S
  regular : ∀ x ∈ S, ContDiffAt ℝ n f x
  estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S,
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ C * commonBoundaryModulus P (dist x y)

namespace Good

theorem at_zero : Good P 0 S f ↔ Convex ℝ S ∧
    (∀ x ∈ S, ContDiffAt ℝ (↑(0 : ℕ)) f x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S,
      dist (f x) (f y) ≤ C * commonBoundaryModulus P (dist x y) := by
  have h (x y : E d) : ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = dist (f x) (f y) := by
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,
      ← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]
  constructor
  · intro hf
    exact ⟨hf.convex,hf.regular,by simpa only [h] using hf.estimate⟩
  · rintro ⟨hc,hr,he⟩
    exact ⟨hc,hr,by simpa only [h] using he⟩

theorem step : Good P (n+1) S f ↔ (∀ x ∈ S, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) ∧
    Good P n S (fderiv ℝ f) := by
  have h (x y : E d) : ‖iteratedFDeriv ℝ (n+1) f x - iteratedFDeriv ℝ (n+1) f y‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ f) y‖ := by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
    exact (continuousMultilinearCurryRightEquiv' ℝ n (E d) V).symm.isometry.dist_eq _ _
  constructor
  · intro hf
    exact ⟨hf.regular,hf.convex,fun x hx => HigherHolder.derivative (hf.regular x hx),
      by simpa only [h] using hf.estimate⟩
  · rintro ⟨hr,hf⟩
    exact ⟨hf.convex,hr,by simpa only [h] using hf.estimate⟩

theorem congr (hf : Good P n S f) (h : ∀ x ∈ S, g =ᶠ[𝓝 x] f) : Good P n S g := by
  obtain ⟨C,hC,he⟩ := hf.estimate
  refine ⟨hf.convex,fun x hx => (hf.regular x hx).congr_of_eventuallyEq (h x hx),C,hC,?_⟩
  intro x hx y hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (h x hx) n).self_of_nhds,
    (Filter.EventuallyEq.iteratedFDeriv ℝ (h y hy) n).self_of_nhds]
  exact he x hx y hy

/-- One spare derivative pays the linear part of the augmented modulus. -/
theorem extra (P : BoundaryPresentation Ω q) (hS : IsCompact S) (hc : Convex ℝ S)
    (hr : ∀ x ∈ S, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) : Good P n S f := by
  induction n generalizing V with
  | zero =>
    have h1 : ContDiffOn ℝ 1 f S :=
      fun x hx => (HigherHolder.low (n := 0) (hr x hx)).contDiffWithinAt
    obtain ⟨L,hL⟩ := h1.exists_lipschitzOnWith one_ne_zero hc hS
    refine at_zero.mpr ⟨hc,fun x hx => (hr x hx).of_le (by norm_num),L,L.coe_nonneg,?_⟩
    intro x hx y hy
    exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left
      (PieceNormal.commonBoundaryModulus_ge_radius P dist_nonneg) L.coe_nonneg)
  | succ n ih =>
    refine step.mpr ⟨fun x hx =>
      (hr x hx).of_le (by exact_mod_cast Nat.le_succ (n+1)),?_⟩
    exact ih (fun x hx => HigherHolder.derivative (hr x hx))

theorem smooth (P : BoundaryPresentation Ω q) (n : ℕ) (hS : IsCompact S)
    (hc : Convex ℝ S) (hf : ContDiff ℝ ⊤ f) : Good P n S f :=
  extra P hS hc (fun _ _ => (hf.of_le le_top).contDiffAt)

/-- Simultaneous induction avoids an explicit combinatorial formula
for derivatives of products. The outer map in the second law is
globally smooth, so its Lipschitz bound may use a closed ball. -/
private def Laws (P : BoundaryPresentation Ω q) (n : ℕ) (S : Set (E d)) : Prop :=
  ∀ {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {u : E d → U}, Good P n S u →
    (∀ {v : E d → Z}, Good P n S v → Good P n S (fun z => (u z,v z))) ∧
    (∀ {v : U → Z}, ContDiff ℝ ⊤ v → Good P n S (v ∘ u))

set_option maxHeartbeats 1600000 in
private theorem laws (P : BoundaryPresentation Ω q) (hS : IsCompact S) (n : ℕ) :
    Laws P n S := by
  induction n with
  | zero =>
    intro U Z _ _ _ _ _ _ u hu
    constructor
    · intro v hv
      obtain ⟨C,hC,hu'⟩ := (at_zero.mp hu).2.2
      obtain ⟨B,hB,hv'⟩ := (at_zero.mp hv).2.2
      refine at_zero.mpr ⟨hu.convex,fun x hx => (hu.regular x hx).prodMk (hv.regular x hx),
        C+B,add_nonneg hC hB,?_⟩
      intro x hx y hy
      have hw := commonBoundaryModulus_nonneg P (dist x y)
      rw [Prod.dist_eq,add_mul]
      exact max_le ((hu' x hx y hy).trans (le_add_of_nonneg_right (mul_nonneg hB hw)))
        ((hv' x hx y hy).trans (le_add_of_nonneg_left (mul_nonneg hC hw)))
    · intro v hv
      obtain ⟨C,hC,hu'⟩ := (at_zero.mp hu).2.2
      have hucont : ContinuousOn u S :=
        fun x hx => (hu.regular x hx).continuousAt.continuousWithinAt
      obtain ⟨r,hr⟩ := hS.exists_bound_of_continuousOn hucont
      have hmem (x : E d) (hx : x ∈ S) : u x ∈ closedBall (0:U) r := by
        simpa only [mem_closedBall,dist_zero_right] using hr x hx
      have h1 : ContDiff ℝ 1 v := hv.of_le le_top
      obtain ⟨L,hL⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_closedBall (0:U) r) (isCompact_closedBall (0:U) r)
      refine at_zero.mpr ⟨hu.convex,fun x hx =>
        (hv.of_le le_top).contDiffAt.comp x (hu.regular x hx),
        (L:ℝ)*C,mul_nonneg L.coe_nonneg hC,?_⟩
      intro x hx y hy
      rw [mul_assoc]
      exact (hL.dist_le_mul _ (hmem x hx) _ (hmem y hy)).trans
        (mul_le_mul_of_nonneg_left (hu' x hx y hy) L.coe_nonneg)
  | succ n ih =>
    intro U Z _ _ _ _ _ _ u hu
    have du := (step.mp hu).2
    constructor
    · intro v hv
      refine step.mpr ⟨fun x hx => (hu.regular x hx).prodMk (hv.regular x hx),?_⟩
      let A : ((E d →L[ℝ] U) × (E d →L[ℝ] Z)) →ₗ[ℝ] (E d →L[ℝ] U × Z) :=
        { toFun := fun p => p.1.prod p.2
          map_add' := by intros; ext <;> rfl
          map_smul' := by intros; ext <;> rfl }
      have hA : ContDiff ℝ ⊤ (fun p => A p) := A.toContinuousLinearMap.contDiff
      have hp := (ih (Z := E d →L[ℝ] Z) du).1 (step.mp hv).2
      apply ((ih (Z := E d →L[ℝ] U × Z) hp).2 hA).congr
      intro x hx
      filter_upwards [HigherHolder.diff (hu.regular x hx),
        HigherHolder.diff (hv.regular x hx)] with z hz hz'
      exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
    · intro v hv
      refine step.mpr ⟨fun x hx => (hv.of_le le_top).contDiffAt.comp x (hu.regular x hx),?_⟩
      have hu' := extra (n := n) P hS hu.convex hu.regular
      have hdv : ContDiff ℝ ⊤ (fderiv ℝ v) := hv.fderiv_right le_top
      have hd := (ih (Z := U →L[ℝ] Z) hu').2 hdv
      have hp := (ih (Z := E d →L[ℝ] U) hd).1 du
      have hcomp : ContDiff ℝ ⊤
          (fun p : (U →L[ℝ] Z) × (E d →L[ℝ] U) => p.1.comp p.2) :=
        contDiff_fst.clm_comp contDiff_snd
      apply ((ih (Z := E d →L[ℝ] Z) hp).2 hcomp).congr
      intro x hx
      filter_upwards [HigherHolder.diff (hu.regular x hx)] with z hz
      exact (((hv.differentiable (by simp)) (u z)).hasFDerivAt.comp z hz.hasFDerivAt).fderiv

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem pair {v : E d → W} (hf : Good P n S f) (hv : Good P n S v)
    (hS : IsCompact S) : Good P n S (fun x => (f x,v x)) :=
  (laws P hS n (Z := W) hf).1 hv

theorem post {v : V → W} (hf : Good P n S f) (hv : ContDiff ℝ ⊤ v)
    (hS : IsCompact S) : Good P n S (v ∘ f) :=
  (laws P hS n (Z := W) hf).2 hv

theorem smul {w : E d → ℝ} (hw : Good P n S w) (hf : Good P n S f)
    (hS : IsCompact S) : Good P n S (fun x => w x • f x) :=
  (hw.pair hf hS).post (v := fun p : ℝ × V => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd) hS

theorem add (hf : Good P n S f) (hg : Good P n S g)
    (hS : IsCompact S) : Good P n S (fun x => f x + g x) :=
  (hf.pair hg hS).post (v := fun p : V × V => p.1+p.2)
    (contDiff_fst.add contDiff_snd) hS

theorem sub (hf : Good P n S f) (hg : Good P n S g)
    (hS : IsCompact S) : Good P n S (fun x => f x - g x) :=
  (hf.pair hg hS).post (v := fun p : V × V => p.1-p.2)
    (contDiff_fst.sub contDiff_snd) hS

set_option maxHeartbeats 1200000 in
/-- Smooth precomposition needs only a maps-to condition, with no
injectivity or ambient interior assumption on the image. At order
zero a single integer dilation pays the Lipschitz constant. -/
theorem pre {u : E d → E d} (hf : Good P n K f) (hu : ContDiff ℝ ⊤ u)
    (hS : IsCompact S) (hc : Convex ℝ S) (hm : MapsTo u S K) :
    Good P n S (f ∘ u) := by
  induction n generalizing V with
  | zero =>
    obtain ⟨C,hC,hf'⟩ := (at_zero.mp hf).2.2
    have h1 : ContDiff ℝ 1 u := hu.of_le le_top
    obtain ⟨L,hL⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero hc hS
    obtain ⟨m,hmL⟩ := exists_nat_gt (L : ℝ)
    refine at_zero.mpr ⟨hc,fun x hx =>
      (hf.regular _ (hm hx)).comp x (hu.of_le le_top).contDiffAt,
      C*(m:ℝ),mul_nonneg hC (Nat.cast_nonneg m),?_⟩
    intro x hx y hy
    have hxy : dist (u x) (u y) ≤ (m:ℝ)*dist x y :=
      (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hmL.le dist_nonneg)
    have hω := (commonBoundaryModulus_monotoneOn P dist_nonneg
      (dist_nonneg.trans hxy) hxy).trans (Anchored.modulus_nat P m dist_nonneg)
    rw [mul_assoc]
    exact (hf' _ (hm hx) _ (hm hy)).trans (mul_le_mul_of_nonneg_left hω hC)
  | succ n ih =>
    refine step.mpr ⟨fun x hx =>
      (hf.regular _ (hm hx)).comp x (hu.of_le le_top).contDiffAt,?_⟩
    have hd : Good P n S ((fderiv ℝ f) ∘ u) := ih (step.mp hf).2
    have hdu : Good P n S (fderiv ℝ u) :=
      smooth P n hS hc (hu.fderiv_right le_top)
    have hcomp : ContDiff ℝ ⊤
        (fun p : (E d →L[ℝ] V) × (E d →L[ℝ] E d) => p.1.comp p.2) :=
      contDiff_fst.clm_comp contDiff_snd
    apply ((hd.pair hdu hS).post hcomp hS).congr
    intro x hx
    filter_upwards [hu.continuous.continuousAt.eventually
      (HigherHolder.diff (hf.regular _ (hm hx)))] with z hz
    exact (hz.hasFDerivAt.comp z ((hu.differentiable (by simp)) z).hasFDerivAt).fderiv

end Good

variable [FiniteDimensional ℝ V]

theorem affine_smooth (A : E d →ᵃ[ℝ] V) : ContDiff ℝ ⊤ (fun x => A x) := by
  have h : (A : E d → V) = fun x => A.linear.toContinuousLinearMap x + A 0 := A.decomp
  change ContDiff ℝ ⊤ (A : E d → V)
  rw [h]
  exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const

theorem affine (P : BoundaryPresentation Ω q) (n : ℕ) (hS : IsCompact S)
    (hc : Convex ℝ S) (A : E d →ᵃ[ℝ] V) : Good P n S (fun x => A x) :=
  Good.smooth P n hS hc (affine_smooth A)

theorem piece (P : BoundaryPresentation Ω q) (a : Fin P.count)
    (hS : IsCompact S) (hc : Convex ℝ S) (π : E d →ᵃ[ℝ] E d)
    (hm : MapsTo π S (P.realization.mesh.referenceFace (P.cell a) (P.face a))) :
    Good P q S (fun x => (P.extension a).map (π x)) := by
  have hf : Good P q (P.realization.mesh.referenceFace (P.cell a) (P.face a))
      (P.extension a).map := by
    refine ⟨convex_convexHull ℝ _,?_,1,zero_le_one,?_⟩
    · intro x hx
      exact (P.extension a).regular.contDiffAt
        ((P.extension a).neighborhood_open.mem_nhds ((P.extension a).contains hx))
    · intro x hx y hy
      rw [one_mul]
      exact (Anchored.face_pair P a hx hy le_rfl).trans (sub_le_self _ dist_nonneg)
  exact hf.pre (affine_smooth π) hS hc hm

/-- A weighted residual at one boundary vertex. The subtracted
affine interpolant is evaluated after projection, like the face map. -/
theorem correction (P : BoundaryPresentation Ω q) (a : Fin P.count)
    (hS : IsCompact S) (hc : Convex ℝ S) (w : E d →ᵃ[ℝ] ℝ)
    (π A : E d →ᵃ[ℝ] E d)
    (hm : MapsTo π S (P.realization.mesh.referenceFace (P.cell a) (P.face a))) :
    Good P q S (fun x => w x • ((P.extension a).map (π x) - A (π x))) :=
  (affine P q hS hc w).smul
    ((piece P a hS hc π hm).sub (affine P q hS hc (A.comp π)) hS) hS

theorem sum {ι : Type} (s : Finset ι) (f : ι → E d → V)
    (hS : IsCompact S) (hc : Convex ℝ S) (hf : ∀ i ∈ s, Good P n S (f i)) :
    Good P n S (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Good.smooth P n hS hc contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hS

/-- Collect finitely many actual forward estimates. The stretch can
be exactly one because all costs have already been paid in the
coefficient using the common boundary modulus. -/
def transfer (P : BoundaryPresentation Ω q) (R : FixedRealization Ω)
    (h : ∀ i, Good P q (R.mesh.T i).refCell (R.mesh.T i).forward) :
    JetTransfer P R := by
  let C (i : Fin R.mesh.n) := Classical.choose (h i).estimate
  have hC (i : Fin R.mesh.n) : 0 ≤ C i := (Classical.choose_spec (h i).estimate).1
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),1,le_rfl,?_⟩
  intro i x hx y hy
  rw [one_mul]
  exact ((Classical.choose_spec (h i).estimate).2 x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i))
    (commonBoundaryModulus_nonneg P _))

end RitzPk.Completion.Public.PolynomialHistory.FaceJet
