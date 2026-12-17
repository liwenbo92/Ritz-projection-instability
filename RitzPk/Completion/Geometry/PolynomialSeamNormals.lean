import RitzPk.Completion.Geometry.PieceNormalModulusProducer
import RitzPk.Completion.Geometry.MatchedOutwardComparison
import RitzPk.Completion.Geometry.MatchedFacetNormal

/-!
# Outward normal comparison with independent face order and seam degree

The order r controlling the Taylor remainder can differ from the
polynomial degree g of the selected exact seam. In particular, P05
uses r = q-1, g = q. The orientation proof uses the occupied side.
The target still needs an actual finite regular presentation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open RitzPk.Completion.Public
open scoped Topology ENNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def boundaryInterpolationError (P : BoundaryPresentation Ω q) (δ : ℝ) : ℝ :=
  polynomialInterpolationError q (commonBoundaryModulus P) δ

/-- An actual regular target boundary is explicit: an arbitrary
Lipschitz image has a measure-theoretic normal a.e., but need not have a
classical C1 defining function a.e. as IsOutwardNormal requires here.
Polynomial target facets supply this finite regular boundary premise. -/
theorem matched_cofactor_normal_bound_any_degree {g : ℕ} (hd : 2 ≤ d)
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins g) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (U : TopologicalSpace.Opens (E d)) (Q : BoundaryPresentation U 1)
        (Y : E d ≃ₜ E d) (b : ℝ), 0 ≤ b → b < ε →
        Y '' (Ω : Set (E d)) = (U : Set (E d)) →
        (∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
          dist (Y x-x) (Y y-y) ≤ b*dist x y) →
        ∃ exceptional : Set (E d),
          (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
          ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y x ∉ exceptional →
            ∃ n : E d, IsOutwardNormal U (Y x) n ∧ dist n (J.normal x) ≤ C*b := by
  obtain ⟨a,C₀,D,ε₀,ha,hC₀,hD,hε₀,hext⟩ :=
    Matched.exists_matched_boundary_extension hd P
  have hC₀pos : 0<C₀ := zero_lt_one.trans_le hC₀
  let ε : ℝ := min ε₀ (1/(4*C₀))
  have hε : 0<ε := lt_min hε₀ (by positivity)
  refine ⟨4*C₀,ε,mul_pos (by norm_num) hC₀pos,hε,?_⟩
  intro U Q Y b hb hbε hY hres
  have hbε₀ : b<ε₀ := hbε.trans_le (min_le_left _ _)
  have hC₀b : C₀*b<1/4 := by
    have h := (lt_div_iff₀ (by positivity : 0<4*C₀)).mp
      (hbε.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨Z,hZdomain,hZboundary,hZvalue,hZresidual,hZinverse⟩ :=
    hext U Q Y b hb hbε₀ hY hres
  refine ⟨Q.originalSkeleton ∪ Y '' P.originalSkeleton,
    Matched.matched_skeletons_hausdorff_null hd P Q Y hb hres,?_⟩
  intro x hx hgood
  have hxOriginal : x ∉ P.originalSkeleton := by
    intro hxS
    exact hgood (Or.inr ⟨x,hxS,rfl⟩)
  have hyTarget : Y x ∉ Q.originalSkeleton :=
    fun hyS => hgood (Or.inl hyS)
  have hyBoundary : Y x ∈ frontier (U : Set (E d)) := by
    rw [← Matched.boundary_image Y hY]
    exact mem_image_of_mem Y hx.1
  have hnOriginal : IsOutwardNormal Ω x (J.normal x) := J.normalValid x hx
  have hZx : Z x=Y x := hZboundary x hx.1

  have htarget : ∃ n : E d, IsOutwardNormal U (Y x) n := by
    exact Matched.outwardNormal_off_originalSkeleton hd (by norm_num) Q
      (Y x) hyBoundary hyTarget
  obtain ⟨n,hn⟩ := htarget
  refine ⟨n,hn,?_⟩
  have hnZ : IsOutwardNormal U (Z x) n := by rw [hZx]; exact hn
  have hdist := Matched.outward_normal_dist_le Z (mul_nonneg hC₀pos.le hb)
    hZdomain hZresidual hnOriginal hnZ
  calc
    dist n (J.normal x) ≤ 2*(C₀*b) := hdist
    _ ≤ (4*C₀)*b := by nlinarith [mul_nonneg hC₀pos.le hb]

theorem nearest_distance_le_twice {U : Set (E d)} {x y p : E d}
    (hx : x ∈ U) (hp : dist y p = infDist y U) :
    dist x p ≤ 2*dist y x := by
  have hnear : dist y p ≤ dist y x := by
    rw [hp]
    exact infDist_le_dist_of_mem hx
  calc
    dist x p ≤ dist x y+dist y p := dist_triangle _ _ _
    _ ≤ 2*dist y x := by rw [dist_comm x y]; linarith

theorem seam_fixed_displacement (Y : E d ≃ₜ E d) (S : Set (E d))
    (b : ℝ) (hfix : ∀ z ∈ S, Y z=z)
    (hLip : ∀ x z, dist (Y x-x) (Y z-z) ≤ b*dist x z)
    (x z : E d) (hz : z ∈ S) : dist (Y x) x ≤ b*dist x z := by
  have h := hLip x z
  rw [hfix z hz,sub_self,dist_zero_right] at h
  simpa only [dist_eq_norm] using h

/-- The geometric seam-avoidance step is written. In particular a
nearest point cannot land on a nonsmooth selected seam. -/
theorem nearest_seam_clearance_any_degree {g : ℕ} {P : BoundaryPresentation Ω q}
    (Y : E d ≃ₜ E d) (J : P.MixedJoins g)
    {C b : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b) (hsmall : 2*C*b < 1)
    (hfix : ∀ z ∈ J.selected, Y z=z)
    (hLip : ∀ x ∈ frontier (Ω : Set (E d)), ∀ z ∈ frontier (Ω : Set (E d)),
      dist (Y x-x) (Y z-z) ≤ b*dist x z)
    {x p : E d} (hx : x ∈ frontier (Ω : Set (E d)) \ J.selected)
    (hp : dist (Y x) p=infDist (Y x) (frontier (Ω : Set (E d)))) :
    (∀ z ∈ J.selected, C*dist x p < dist x z) ∧ p ∉ J.selected := by
  have hC0 : 0 ≤ C := by linarith
  have hnear := nearest_distance_le_twice hx.1 hp
  have hclear : ∀ z ∈ J.selected, C*dist x p < dist x z := by
    intro z hz
    have hdist : 0 < dist x z := dist_pos.mpr (by intro h; exact hx.2 (h.symm ▸ hz))
    have hboundary : z ∈ frontier (Ω : Set (E d)) :=
      BoundaryPresentation.MixedJoins.selected_subset_frontier (P := P) J hz
    have hlocal := hLip x hx.1 z hboundary
    rw [hfix z hz,sub_self,dist_zero_right] at hlocal
    have hfixdist : dist (Y x) x ≤ b*dist x z := by
      simpa only [dist_eq_norm] using hlocal
    calc
      C*dist x p ≤ C*(2*dist (Y x) x) := mul_le_mul_of_nonneg_left hnear hC0
      _ ≤ C*(2*(b*dist x z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfixdist (by norm_num)) hC0
      _ = (2*C*b)*dist x z := by ring
      _ < dist x z := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hdist
  refine ⟨hclear,?_⟩
  intro hpS
  have hbad := hclear p hpS
  have hle : dist x p ≤ C*dist x p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC dist_nonneg
  exact not_lt_of_ge hle hbad

/-- This intermediate statement only needs a signed estimate at the
matched point. The quantified nearest point is supplied by the upgrade. -/
def MatchedOnly {g : ℕ} {P : BoundaryPresentation Ω q} (J : P.MixedJoins g)
    (U : TopologicalSpace.Opens (E d)) (Y : E d ≃ₜ E d) (b : ℝ) : Prop :=
  ∃ exceptional : Set (E d),
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y x ∉ exceptional →
      ∃ n : E d, IsOutwardNormal U (Y x) n ∧ dist n (J.normal x) ≤ b

theorem upgrade_seam_normals {g : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins g) (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ (U : TopologicalSpace.Opens (E d))
        (Y : E d ≃ₜ E d),
        Y '' (Ω : Set (E d)) = (U : Set (E d)) →
        (∀ z ∈ J.selected, Y z=z) →
        (∀ x ∈ frontier (Ω : Set (E d)),
          dist (Y x) x ≤ A*δ*boundaryInterpolationError P δ) →
        (∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
          dist (Y x-x) (Y y-y) ≤ A*boundaryInterpolationError P δ*dist x y) →
        MatchedOnly J U Y (c*(A*boundaryInterpolationError P δ)) →
        ∃ exceptional : Set (E d),
          (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional=0 ∧
          ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y x ∉ exceptional →
            ∃ n : E d, IsOutwardNormal U (Y x) n ∧
              dist n (J.normal x) ≤ K*boundaryInterpolationError P δ ∧
              ∀ p ∈ frontier (Ω : Set (E d)),
                dist (Y x) p=infDist (Y x) (frontier (Ω : Set (E d))) →
                IsOutwardNormal Ω p (J.normal p) ∧
                  dist n (J.normal p) ≤ K*boundaryInterpolationError P δ := by
  obtain ⟨μ,D,hD,hμ,hmono,hpiece,hbudget⟩ :=
    PieceNormal.exists_admissible_closedPieceNormal_modulus (by omega) hq P
  have hover : ∀ i : Fin P.count,
      ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), x ∉ J.selected →
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), y ∉ J.selected →
        dist (J.normal x) (J.normal y) ≤ μ (dist x y) := by
    intro i x hx hxs y hy hys
    rw [← PieceNormal.closedPieceNormal_agrees P J i hx hxs,
      ← PieceNormal.closedPieceNormal_agrees P J i hy hys]
    exact hpiece i x hx y hy
  obtain ⟨C,r,hC,hr,hpaste⟩ :=
    PieceNormal.boundary_oscillation_of_piece_modulus_any_degree P J μ hμ hmono hover
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hB : Tendsto (fun δ => A*boundaryInterpolationError P δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [boundaryInterpolationError,mul_zero] using
      (PieceNormal.polynomialError_tends_zero P).const_mul A
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun δ => 2*A*δ*boundaryInterpolationError P δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [boundaryInterpolationError,mul_zero,zero_mul] using
      (hδ.const_mul (2*A)).mul (PieceNormal.polynomialError_tends_zero P)
  have hs : Tendsto (fun δ => 2*C*(A*boundaryInterpolationError P δ))
      (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using hB.const_mul (2*C)
  refine ⟨c*A+C*D,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hv.eventually (gt_mem_nhds hr),hs.eventually (gt_mem_nhds zero_lt_one),
    hbudget (2*C*A) (by positivity)] with δ hδpos hrad hclear hmod
  intro U Y hY hfix hval hlip hlocal
  let B := boundaryInterpolationError P δ
  have hδpos' : 0 < δ := hδpos
  have hB0 : 0 ≤ B := PieceNormal.polynomialError_nonnegative P hδpos'.le
  obtain ⟨S,hS,hmatched⟩ := hlocal
  refine ⟨S,hS,?_⟩
  intro x hx hxS
  obtain ⟨n,hn,hdist⟩ := hmatched x hx hxS
  have hmatch' : dist n (J.normal x) ≤ (c*A)*B := by
    rw [mul_assoc]
    exact hdist
  refine ⟨n,hn,hmatch'.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hCp.le hD.le)) hB0),?_⟩
  intro p hp hnear
  have htwice : dist x p ≤ 2*A*δ*B := by
    calc
      _ ≤ 2*dist (Y x) x := nearest_distance_le_twice hx.1 hnear
      _ ≤ 2*(A*δ*B) := mul_le_mul_of_nonneg_left (hval x hx.1) (by norm_num)
      _ = _ := by ring
  obtain ⟨hsep,hpS⟩ := nearest_seam_clearance_any_degree (P := P) Y J hC
    (mul_nonneg hA.le hB0) hclear hfix hlip hx hnear
  have hpaste' := hpaste x hx p ⟨hp,hpS⟩ (htwice.trans_lt hrad) hsep
  have harg : C*dist x p ≤ (2*C*A)*δ*B := by
    calc
      _ ≤ C*(2*A*δ*B) := mul_le_mul_of_nonneg_left htwice hCp.le
      _ = _ := by ring
  have hm : μ (C*dist x p) ≤ D*B :=
    (hmono (show 0 ≤ C*dist x p from mul_nonneg hCp.le dist_nonneg)
      ((show 0 ≤ C*dist x p from mul_nonneg hCp.le dist_nonneg).trans harg) harg).trans hmod
  refine ⟨J.normalValid p ⟨hp,hpS⟩,?_⟩
  calc
    dist n (J.normal p) ≤ dist n (J.normal x)+dist (J.normal x) (J.normal p) :=
      dist_triangle _ _ _
    _ ≤ c*A*B + C*(D*B) :=
      add_le_add hmatch' (hpaste'.trans (mul_le_mul_of_nonneg_left hm hCp.le))
    _ = (c*A+C*D)*B := by ring

/-- The actual matched estimate and every-nearest estimate are uniform
in the target. The displacement is assumed only on the original boundary.
No crossing count, seam smoothness or unique projection is required. -/
theorem fixed_seam_normals {g : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins g) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ (U : TopologicalSpace.Opens (E d)) (Q : BoundaryPresentation U 1)
        (Y : E d ≃ₜ E d),
        Y '' (Ω : Set (E d)) = (U : Set (E d)) →
        (∀ z ∈ J.selected, Y z=z) →
        (∀ x ∈ frontier (Ω : Set (E d)),
          dist (Y x) x ≤ A*δ*boundaryInterpolationError P δ) →
        (∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
          dist (Y x-x) (Y y-y) ≤ A*boundaryInterpolationError P δ*dist x y) →
        ∃ exceptional : Set (E d),
          (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional=0 ∧
          ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y x ∉ exceptional →
            ∃ n : E d, IsOutwardNormal U (Y x) n ∧
              dist n (J.normal x) ≤ K*boundaryInterpolationError P δ ∧
              ∀ p ∈ frontier (Ω : Set (E d)),
                dist (Y x) p=infDist (Y x) (frontier (Ω : Set (E d))) →
                IsOutwardNormal Ω p (J.normal p) ∧
                  dist n (J.normal p) ≤ K*boundaryInterpolationError P δ := by
  obtain ⟨c,ε,hc,hε,hmatch⟩ := matched_cofactor_normal_bound_any_degree hd P J
  obtain ⟨K,hK,hup⟩ := upgrade_seam_normals hd hq P J A hA c hc
  have hB : Tendsto (fun δ => A*boundaryInterpolationError P δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [boundaryInterpolationError,mul_zero] using
      (PieceNormal.polynomialError_tends_zero P).const_mul A
  refine ⟨K,hK,?_⟩
  filter_upwards [hup,self_mem_nhdsWithin,hB.eventually (gt_mem_nhds hε)] with δ hh hd' hs
  intro U Q Y hY hfix hval hlip
  exact hh U Y hY hfix hval hlip (hmatch U Q Y _
    (mul_nonneg hA.le (PieceNormal.polynomialError_nonnegative P (le_of_lt (show 0 < δ from hd'))))
    hs hY hlip)

/-- For the P05 regularity order, the same unmodified common augmented
modulus has an upper and lower power budget. The lower bound lets the
comparison start with the usual C^(r,1) interpolation estimates. -/
theorem top_lipschitz_boundary_budget (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.Holder 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ δ : ℝ, 0 ≤ δ →
      δ^q ≤ boundaryInterpolationError P δ ∧ boundaryInterpolationError P δ ≤ L*δ^q := by
  classical
  unfold BoundaryPresentation.Holder TopDerivativeHolder at hP
  choose C hC hK using hP
  let M := ∑ i, C i
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+M,by positivity,?_⟩
  intro δ hδ
  have hupper : commonBoundaryModulus P δ ≤ (1+M)*δ := by
    unfold commonBoundaryModulus
    rw [abs_of_nonneg hδ,add_mul,one_mul]
    apply add_le_add le_rfl
    apply Real.sSup_le
    · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
      have hi : C i ≤ M := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
      have h := hK i x hx y hy
      rw [Real.rpow_one] at h
      exact h.trans (mul_le_mul hi hxy dist_nonneg hM)
    · exact mul_nonneg hM hδ
  have heq : δ^(q-1)*δ = δ^q := by rw [← pow_succ,Nat.sub_add_cancel hq]
  constructor
  · exact heq.symm.trans_le (mul_le_mul_of_nonneg_left
      (PieceNormal.commonBoundaryModulus_ge_radius P hδ) (pow_nonneg hδ (q-1)))
  · calc
      boundaryInterpolationError P δ ≤ δ^(q-1)*((1+M)*δ) :=
        mul_le_mul_of_nonneg_left hupper (pow_nonneg hδ _)
      _ = (1+M)*δ^q := by rw [mul_left_comm,heq]

/-- The P05 normal component, including the quadratic-seam C^(1,1) case.
The target is the actual computational domain. The constants precede
every later choice of scale and approximation, with no new seam data. -/
theorem P05_fixed_seam_normals {qGeom : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ qGeom)
    (P : BoundaryPresentation Ω (qGeom-1)) (hP : P.Holder 1)
    (J : P.MixedJoins qGeom) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ (U : TopologicalSpace.Opens (E d)) (Q : BoundaryPresentation U 1)
        (Y : E d ≃ₜ E d),
        Y '' (Ω : Set (E d)) = (U : Set (E d)) →
        (∀ z ∈ J.selected, Y z=z) →
        (∀ x ∈ frontier (Ω : Set (E d)), dist (Y x) x ≤ A*δ^qGeom) →
        (∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
          dist (Y x-x) (Y y-y) ≤ A*δ^(qGeom-1)*dist x y) →
        ∃ exceptional : Set (E d),
          (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional=0 ∧
          ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y x ∉ exceptional →
            ∃ n : E d, IsOutwardNormal U (Y x) n ∧
              dist n (J.normal x) ≤ K*δ^(qGeom-1) ∧
              ∀ p ∈ frontier (Ω : Set (E d)),
                dist (Y x) p=infDist (Y x) (frontier (Ω : Set (E d))) →
                IsOutwardNormal Ω p (J.normal p) ∧ dist n (J.normal p) ≤ K*δ^(qGeom-1) := by
  have hr : 1 ≤ qGeom-1 := by omega
  obtain ⟨L,hL,hB⟩ := top_lipschitz_boundary_budget hr P hP
  obtain ⟨K,hK,hnorm⟩ := fixed_seam_normals hd hr P J A hA
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,hnorm] with δ hδpos hδnorm
  intro U Q Y hY hfix hv hl
  have hδ : 0 < δ := hδpos
  obtain ⟨hlo,hhi⟩ := hB δ hδ.le
  have hinc : A*δ^qGeom ≤ A*δ*boundaryInterpolationError P δ := by
    have heq : δ^qGeom = δ*δ^(qGeom-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ qGeom)]
    calc
      _ = A*δ*δ^(qGeom-1) := by rw [heq,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (mul_nonneg hA.le hδ.le)
  obtain ⟨S,hS,hN⟩ := hδnorm U Q Y hY hfix (fun x hx => (hv x hx).trans hinc)
    (fun x hx y hy => (hl x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlo hA.le) dist_nonneg))
  have hK' : K*boundaryInterpolationError P δ ≤ K*L*δ^(qGeom-1) := by
    rw [mul_assoc K L]
    exact mul_le_mul_of_nonneg_left hhi hK.le
  refine ⟨S,hS,?_⟩
  intro x hx hxS
  obtain ⟨n,hn,hmatch,hnear⟩ := hN x hx hxS
  refine ⟨n,hn,hmatch.trans hK',?_⟩
  intro p hp hnear'
  obtain ⟨hp',hclose⟩ := hnear p hp hnear'
  exact ⟨hp',hclose.trans hK'⟩

end RitzPk.Completion.Geometry
