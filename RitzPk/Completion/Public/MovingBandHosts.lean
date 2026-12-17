import RitzPk.Completion.Public.SuppliedLocalizedHosts
import RitzPk.Completion.Inputs.CatalogueRetainedRows

/-!
# Moving hosts on prescribed dyadic backgrounds

The original family index is shift + m. Physical time m and the common
ball are shared across a countable collection with differing ambients.
Even the closed cells at distinct physical times are disjoint. This
construction precedes source insertion and the later grading request.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev
open RitzMain.Analysis.ScaleSelection RitzPk.Completion.Inputs Set Filter Metric
open scoped Topology Classical Distributions

variable {d q : ℕ} {Ω O : TopologicalSpace.Opens (E d)} {ell : ℝ}

structure MovingBands (O : TopologicalSpace.Opens (E d)) where
  center : E d
  radius : ℝ
  positive : 0 < radius
  inside : closedBall center radius ⊆ (O : Set (E d))
  axis : Fin d

namespace MovingBands
variable (G : MovingBands O)

def common : Set (E d) := closedBall G.center (G.radius/2)
def scale (m : ℕ) : ℝ := (G.radius/10)*dyadic m
def point (m : ℕ) : E d :=
  G.center + (4*G.scale m) • EuclideanSpace.basisFun (Fin d) ℝ G.axis
def band (m : ℕ) : Set (E d) :=
  {x | 3*G.scale m ≤ dist x G.center ∧ dist x G.center ≤ 5*G.scale m}

theorem common_compact : IsCompact G.common := isCompact_closedBall _ _
theorem common_inside : G.common ⊆ (O : Set (E d)) :=
  (closedBall_subset_closedBall (by linarith [G.positive] : G.radius/2 ≤ G.radius)).trans G.inside

theorem scale_pos (m : ℕ) : 0 < G.scale m :=
  mul_pos (div_pos G.positive (by norm_num)) (dyadic_pos m)

theorem point_dist (m : ℕ) : dist (G.point m) G.center = 4*G.scale m := by
  rw [point,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (G.scale_pos m)),
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,mul_one]

theorem band_common (m : ℕ) : G.band m ⊆ G.common := by
  intro x hx
  have hd : dyadic m ≤ 1 := by
    simpa only [dyadic,pow_zero] using dyadic_le_of_le (Nat.zero_le m)
  have hs : G.scale m ≤ G.radius/10 :=
    mul_le_of_le_one_right (by linarith [G.positive] : 0 ≤ G.radius/10) hd
  exact mem_closedBall.mpr (hx.2.trans (by linarith))

theorem point_common (m : ℕ) : G.point m ∈ G.common := by
  apply G.band_common m
  change 3*G.scale m ≤ dist (G.point m) G.center ∧ dist (G.point m) G.center ≤ 5*G.scale m
  rw [G.point_dist]
  constructor <;> linarith [G.scale_pos m]

theorem in_band {m : ℕ} {x : E d} (hx : dist x (G.point m) ≤ G.scale m) :
    x ∈ G.band m := by
  have h₁ := dist_triangle (G.point m) x G.center
  rw [dist_comm (G.point m) x,G.point_dist] at h₁
  have h₂ := dist_triangle x (G.point m) G.center
  rw [G.point_dist] at h₂
  exact ⟨by linarith,by linarith⟩

theorem in_coordinate_band {m : ℕ} {x : E d} (hx : dist x (G.point m) ≤ G.scale m) :
    x G.axis - G.center G.axis ∈ Icc (3*G.scale m) (5*G.scale m) := by
  have hp : G.point m G.axis = G.center G.axis + 4*G.scale m := by
    simp [point,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.basisFun_apply]
  rw [dist_eq_norm] at hx
  have he : |x G.axis - G.point m G.axis| ≤ G.scale m := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (x-G.point m) G.axis).trans hx
  rw [hp,abs_le] at he
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

theorem gap {m n : ℕ} (hmn : m < n) : 5*G.scale n < 3*G.scale m := by
  have ht : G.scale n ≤ G.scale (m+1) :=
    mul_le_mul_of_nonneg_left (dyadic_le_of_le (show m+1 ≤ n from hmn))
      (by linarith [G.positive] : 0 ≤ G.radius/10)
  have he : G.scale (m+1) = G.scale m / 2 := by
    unfold scale dyadic
    rw [pow_succ]
    ring
  linarith [G.scale_pos m]

theorem disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (G.band m) (G.band n) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (G.gap h).not_ge (hx.1.trans hy.2)
  · exact (G.gap h).not_ge (hy.1.trans hx.2)

end MovingBands

/-- The old selection remains indexed by the original mesh family.
Every conclusion for the shifted tail holds from physical time zero. -/
structure ShiftedSelection (G : MovingBands O) (B : SuppliedMappedFamily Ω)
    extends HostSelection O B where
  shift : ℕ
  common_eq : compact = G.common
  available : ∀ m, G.common ⊆ (B.domain (shift+m) : Set (E d))
  maximum : ∀ m, (B.mesh (shift+m)).maxDiameter ≤ G.scale m
  through : ∀ m, G.point m ∈ ((B.mesh (shift+m)).T (host (shift+m))).cell

theorem shiftedSelection_exists (G : MovingBands O) (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) (D : DyadicSupply B ell) :
    Nonempty (ShiftedSelection G B) := by
  have hK := P.exhaustive G.common G.common_compact G.common_inside
  have ht : Tendsto (fun i => D.upper*ell*dyadic i) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (D.upper*ell)
  obtain ⟨i,hi⟩ := eventually_atTop.mp hK
  have hev : ∀ᶠ j in atTop, i ≤ j ∧ D.start ≤ j ∧ D.upper*ell*dyadic j < G.radius/10 :=
    (eventually_ge_atTop i).and ((eventually_ge_atTop D.start).and
      (ht.eventually (gt_mem_nhds (show 0 < G.radius/10 by linarith [G.positive]))))
  obtain ⟨s,his,hs,hsmall⟩ := hev.exists
  have hav (m : ℕ) : G.common ⊆ (B.domain (s+m) : Set (E d)) := hi _ (by omega)
  have hmax (m : ℕ) : (B.mesh (s+m)).maxDiameter ≤ G.scale m := by
    apply (D.sizes (s+m) (by omega)).2.trans
    have he : dyadic (s+m) = dyadic s * dyadic m := pow_add (1/2 : ℝ) s m
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall.le (dyadic_pos m).le
  let p : ℕ → E d := fun j => G.point (j-s)
  have hcell (j : ℕ) (hj : p j ∈ (B.domain j : Set (E d))) :
      ∃ i : Fin (B.mesh j).n, p j ∈ ((B.mesh j).T i).cell := by
    have hc := subset_closure hj
    rw [(B.mesh j).cover] at hc
    exact mem_iUnion.mp hc
  let H : ∀ j, Fin (B.mesh j).n := fun j =>
    if hj : p j ∈ (B.domain j : Set (E d)) then Classical.choose (hcell j hj)
    else ⟨0,(B.mesh j).nPos⟩
  have through (m : ℕ) : G.point m ∈ ((B.mesh (s+m)).T (H (s+m))).cell := by
    have he : p (s+m) = G.point m := congrArg G.point (by omega : s+m-s=m)
    have hp : p (s+m) ∈ (B.domain (s+m) : Set (E d)) := he.symm ▸ hav m (G.point_common m)
    dsimp only [H]
    rw [dif_pos hp,← he]
    exact Classical.choose_spec (hcell _ hp)
  refine ⟨{
    host := H, compact := G.common, compactness := G.common_compact,
    insideOriginal := G.common_inside, compactInStage := hK, hostInCompact := ?_,
    shift := s, common_eq := rfl, available := hav, maximum := hmax, through := through }⟩
  filter_upwards [eventually_ge_atTop s] with j hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  intro x hx
  apply G.band_common m
  apply G.in_band
  exact ((dist_le_diam_of_mem ((B.mesh (s+m)).T (H (s+m))).compactCell.isBounded
    hx (through m)).trans
      (Geometry.FixedChart.cell_diameter_bounds (B.mesh (s+m)) (H (s+m))).2).trans (hmax m)

namespace ShiftedSelection
variable {G : MovingBands O} {B : SuppliedMappedFamily Ω} (H : ShiftedSelection G B)

def cell (m : ℕ) : Set (E d) := ((B.mesh (H.shift+m)).T (H.host (H.shift+m))).cell

theorem near {m : ℕ} {x : E d} (hx : x ∈ H.cell m) : dist x (G.point m) ≤ G.scale m :=
  ((dist_le_diam_of_mem ((B.mesh (H.shift+m)).T (H.host (H.shift+m))).compactCell.isBounded
    hx (H.through m)).trans
      (hostSize_bounds B H.toHostSelection (H.shift+m)).2).trans (H.maximum m)

theorem cell_band (m : ℕ) : H.cell m ⊆ G.band m := fun _ hx => G.in_band (H.near hx)

theorem cell_coordinate_band (m : ℕ) {x : E d} (hx : x ∈ H.cell m) :
    x G.axis - G.center G.axis ∈ Icc (3*G.scale m) (5*G.scale m) :=
  G.in_coordinate_band (H.near hx)

theorem cell_common (m : ℕ) : H.cell m ⊆ G.common := (H.cell_band m).trans (G.band_common m)

theorem cell_disjoint {Ω' : TopologicalSpace.Opens (E d)} {B' : SuppliedMappedFamily Ω'}
    (H' : ShiftedSelection G B') {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (H.cell m) (H'.cell n) :=
  (G.disjoint hmn).mono (H.cell_band m) (H'.cell_band n)

end ShiftedSelection

/-- The label enters only the shift and choice of original cells.
No common ambient bound or uniform exhaustion threshold is needed. -/
theorem movingBandHosts_exists (hd : 0 < d) (hne : (O : Set (E d)).Nonempty)
    (ambient : ℕ → TopologicalSpace.Opens (E d)) (B : ∀ a, SuppliedMappedFamily (ambient a))
    (degree : ℕ → ℕ) (length : ℕ → ℝ)
    (P : ∀ a, ControlledPolynomialSupply O (B a) (degree a))
    (D : ∀ a, DyadicSupply (B a) (length a)) :
    ∃ G : MovingBands O, ∃ H : ∀ a, ShiftedSelection G (B a),
      G.axis.val = 0 ∧ ∀ a b m n, m ≠ n → Disjoint ((H a).cell m) ((H b).cell n) := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (O.isOpen.mem_nhds hp)
  let G : MovingBands O := ⟨p,r,hr,hball,⟨0,hd⟩⟩
  let H : ∀ a, ShiftedSelection G (B a) := fun a =>
    Classical.choice (shiftedSelection_exists G (B a) (P a) (D a))
  exact ⟨G,H,rfl,fun a b _ _ h => (H a).cell_disjoint (H b) h⟩

/-- Encode the degree predecessor and family label in the existing
countable row index. The row truncation and background shift differ. -/
def bandLabel (i : ℕ) : ℕ := (Nat.unpair (catalogueDegreeIndex i)).2

def bandDegree (i : ℕ) : ℕ := (Nat.unpair (catalogueDegreeIndex i)).1 + 1

theorem band_rows_cofinal (cut : ℕ → ℕ) (k a M : ℕ) :
    ∃ t, M ≤ retainedRow cut (Nat.pair k a) t ∧ ∀ j,
      let i := catalogueEncode (Nat.pair k a) t j
      bandLabel i = a ∧ bandDegree i = k+1 ∧
      retainedLevel cut i = siblingLevel (retainedRow cut (Nat.pair k a) t) j := by
  obtain ⟨t,ht⟩ := retainedRow_unbounded cut (Nat.pair k a) M
  refine ⟨t,ht,?_⟩
  intro j
  simp [bandLabel,bandDegree]

namespace MovingBands
variable (G : MovingBands O)

/-- Local finiteness off the accumulation point holds for any injective
enumeration, with no monotonicity condition on physical time. -/
theorem locallyFiniteOff (level : ℕ → ℕ) (hinj : Function.Injective level)
    (x : E d) (hx : x ≠ G.center) :
    ∃ U : Set (E d), IsOpen U ∧ x ∈ U ∧
      {i : ℕ | ∃ y ∈ U, y ∈ G.band (level i)}.Finite := by
  have hd : 0 < dist x G.center / 2 := half_pos (dist_pos.mpr hx)
  have ht : Tendsto (fun m => 5*G.scale m) atTop (𝓝 0) := by
    simpa only [scale,mul_zero] using
      (dyadic_tendsto_zero.const_mul (G.radius/10)).const_mul 5
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hd))
  refine ⟨ball x (dist x G.center / 2),isOpen_ball, mem_ball_self hd,?_⟩
  have hfin : (level ⁻¹' Set.Iio N).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iio N)
  apply hfin.subset
  rintro i ⟨y,hy,hb⟩
  change level i < N
  by_contra! h
  have hxy := mem_ball.mp hy
  rw [dist_comm] at hxy
  linarith only [dist_triangle x y G.center,hxy,hb.2,hN _ h]

variable {ambient : ℕ → TopologicalSpace.Opens (E d)}
  {B : ∀ a, SuppliedMappedFamily (ambient a)}
  (H : ∀ a, ShiftedSelection G (B a)) (cut : ℕ → ℕ)

def retainedCell (i : ℕ) : Set (E d) := (H (bandLabel i)).cell (retainedLevel cut i)

theorem retained_disjoint : Pairwise (fun i j =>
    Disjoint (G.retainedCell H cut i) (G.retainedCell H cut j)) := by
  intro i j hij
  exact (H (bandLabel i)).cell_disjoint (H (bandLabel j))
    (fun he => hij (retainedLevel_injective cut he))

/-- Slot in any actual open subhosts and their normalized nonnegative
smooth sources. All geometric fields of the series interface follow
from the original moving cell selection. -/
def openHostSources (U : ℕ → TopologicalSpace.Opens (E d))
    (hU : ∀ i, (U i : Set (E d)) ⊆ G.retainedCell H cut i)
    (f : ∀ i, TestFunction (U i) ℝ ⊤)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hpeak : ∀ i, ∃ x, f i x = 1) :
    OpenHostSources O := by
  have hband (i : ℕ) : (U i : Set (E d)) ⊆ G.band (retainedLevel cut i) :=
    (hU i).trans ((H (bandLabel i)).cell_band _)
  have hcommon (i : ℕ) : (U i : Set (E d)) ⊆ G.common :=
    (hband i).trans (G.band_common _)
  refine {
    host := U, inside := fun i => (hcommon i).trans G.common_inside
    disjoint := by
      intro i j hij
      exact (G.retained_disjoint H cut hij).mono (hU i) (hU j)
    profile := f, range := hf, peak := hpeak
    locality := ⟨ball G.center G.radius,isOpen_ball⟩
    localityBounded := isBounded_ball
    localityInside := ball_subset_closedBall.trans G.inside
    common := G.common, commonCompact := G.common_compact, commonInside := G.common_inside
    commonLocal := closedBall_subset_ball (by linarith [G.positive])
    hostCommon := hcommon, accumulation := G.center
    accumulationInside := G.inside (mem_closedBall_self G.positive.le)
    atAccumulation := ?_, locallyFiniteOff := ?_ }
  · intro i
    by_contra hn
    have hc := (hband i ((f i).tsupport_subset (subset_tsupport _ hn))).1
    rw [dist_self] at hc
    linarith [G.scale_pos (retainedLevel cut i)]
  · intro x hx
    obtain ⟨W,hW,hxW,hfin⟩ := G.locallyFiniteOff _ (retainedLevel_injective cut) x hx
    refine ⟨W,hW,hxW,hfin.subset ?_⟩
    rintro i ⟨y,hy,hn⟩
    exact ⟨y,hy,hband i ((f i).tsupport_subset (subset_tsupport _ hn))⟩

end MovingBands
end RitzPk.Completion.Public.SuppliedLocalized
