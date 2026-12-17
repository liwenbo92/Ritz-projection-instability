import RitzPk.Completion.Geometry.TrueBoundaryLevel
import RitzPk.Completion.Geometry.GridInterpolationC1
import RitzPk.Completion.Geometry.AtlasGauge
import RitzPk.Completion.Geometry.GaugeRealization
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open scoped Topology NNReal Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)
  {x : E d} {α : ℝ}

theorem correction_budget :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ e : E d → ℝ, (∀ x, 0 ≤ e x ∧ e x ≤ (ε:ℝ)) →
      LipschitzWith ε e →
      LipschitzWith (1/2 : ℝ≥0) (fun x => (B.weight x * e x) • A.V x) ∧
      ∀ x, A.ray x (B.weight x * e x) ∈ (Ω : Set (E d)) ↔ B.level x + e x < 0 := by
  have hw : ContDiff ℝ 1 (B.window : ℝ → ℝ) := B.window.contDiff
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport B.window.hasCompactSupport hw
    (by simp)
  let δ := 1 / (4 * (A.L:ℝ))
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos (by norm_num) A.L_pos)
  have hden : 0 < 1+2*(L:ℝ) := by positivity
  let b := min B.T (min B.margin (δ/(1+2*(L:ℝ))))
  have hb : 0 < b := lt_min B.time_pos (lt_min B.margin_pos (div_pos hδ hden))
  let ε : ℝ≥0 := ⟨b,hb.le⟩
  have ht : (ε:ℝ) ≤ B.T := min_le_left _ _
  have hm : (ε:ℝ) ≤ B.margin := (min_le_right _ _).trans (min_le_left _ _)
  have he : (ε:ℝ)*(1+2*(L:ℝ)) ≤ δ :=
    (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hb,?_⟩
  intro e hs hl
  refine ⟨?_,fun x => (A.inside _).trans
    (B.corrected_sign (hs x).1 ((hs x).2.trans hm) ((hs x).2.trans ht) x)⟩
  let u := fun x => B.weight x * e x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcap : |B.weight x| ≤ 1 := by
    rw [abs_of_nonneg (B.weight_range x).1]
    exact (B.weight_range x).2
  have hu : |u x| ≤ B.T := by
    unfold u
    rw [abs_mul,abs_of_nonneg (hs x).1]
    exact (mul_le_of_le_one_left (hs x).1 hcap).trans ((hs x).2.trans ht)
  have hg : dist (B.g x) (B.g y) ≤ 2 * dist x y := by
    rw [Real.dist_eq]
    have h := B.lip y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h],B.lip x y⟩
  have hh : |B.weight x - B.weight y| ≤ (L:ℝ)*(2*dist x y) := by
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hg L.coe_nonneg)
  have hxy : |u x-u y| ≤ δ*dist x y :=
    cutoff_product_bound hcap hh (by rw [abs_of_nonneg (hs y).1]; exact (hs y).2)
      (by rw [← Real.dist_eq]; exact hl.dist_le_mul x y) dist_nonneg he
  have hv : dist (u x • A.V y) (u y • A.V y) ≤ 1/4 * dist x y := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul hxy (A.size y) (norm_nonneg _) ((abs_nonneg _).trans hxy)).trans_eq ?_
    unfold δ
    have hn := A.L_pos.ne'
    field_simp
    <;> ring
  have hb' := (B.shift_error hu x y).trans (mul_le_mul_of_nonneg_right B.tiny dist_nonneg)
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  change dist (u x • A.V x) (u y • A.V y) ≤ 1/2 * dist x y
  exact (dist_triangle _ (u x • A.V y) _).trans
    (by linarith only [hv,hb',(show 0 ≤ dist x y from dist_nonneg)])

theorem deep_ball (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (p : E d) (r : ℝ), 0 < r ∧ ball p r ⊆ (Ω : Set (E d)) ∧
      ∀ x ∈ ball p r, B.weight x = 0 := by
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd Ω hΩ hne
  have he := (A.edge z).mp hz
  have hz' : |A.f z| ≤ A.r := by rw [he,abs_zero]; exact A.r_pos.le
  have hs : |(-B.T)| ≤ 2*B.T := by rw [abs_neg,abs_of_pos B.time_pos]; linarith [B.time_pos]
  have ht : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith [B.time_pos]
  have hu := B.rise_f hz' hs ht (neg_nonpos.mpr B.time_pos.le)
  rw [A.ray_zero,he,sub_neg_eq_add,zero_add] at hu
  let p := A.ray z (-B.T)
  have hc := mul_pos A.c_pos B.time_pos
  have hp : B.g p < -(A.c*B.T/2) := by
    unfold p
    linarith only [hu,(B.offset (A.ray z (-B.T))).2,hc]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (B.smooth.continuous.continuousAt (Iio_mem_nhds hp))
  refine ⟨p,r,hr,?_,?_⟩
  · intro y hy
    apply (A.inside y).mpr
    linarith only [show B.g y < -(A.c*B.T/2) from hball hy,(B.offset y).1,hc]
  · intro y hy
    apply B.weight_outer
    linarith only [show B.g y < -(A.c*B.T/2) from hball hy,neg_le_abs (B.g y)]

def extension (a : E d →ᵃ[ℝ] ℝ) (x : E d) :=
  A.ray x (B.weight x * (a x-B.level x))

theorem affine_smooth (a : E d →ᵃ[ℝ] ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (a : E d → ℝ) := by
  have he : (a : E d → ℝ) = fun x => a.linear.toContinuousLinearMap x + a 0 := a.decomp
  rw [he]
  exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const

theorem extension_regular (hq : 1 ≤ q) (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) q)
    (a : E d →ᵃ[ℝ] ℝ) : ContDiff ℝ q (B.extension a) := by
  have hq' : (q : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤)
  exact (A.ray_smooth.of_le hq').comp (contDiff_id.prodMk ((B.weight_smooth.of_le hq').mul
    (((affine_smooth a).of_le hq').sub (B.level_regular hq hreg))))

theorem extension_holder (hq : 1 ≤ q) (ha : 0 < α) (hb : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω q α) (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    HigherHolder q α (B.extension a) x := by
  let H := fun p : E d × ℝ => A.ray p.1 (B.weight p.1 * (a p.1-p.2))
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) H :=
    A.ray_smooth.comp (contDiff_fst.prodMk ((B.weight_smooth.comp contDiff_fst).mul
      (((affine_smooth a).comp contDiff_fst).sub contDiff_snd)))
  have hi : HigherHolder q α (id : E d → E d) x := HigherHolder.smooth ha hb contDiffAt_id
  exact (hi.pair (B.level_holder hq ha hb hreg x) ha hb).post (g := H)
    ((hc.of_le (WithTop.coe_le_coe.mpr (le_top : ((q+1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt) ha hb

/-- Exact order-q volume, order-q boundary, one whole affine cell and
the actual extensions. The same output works for any later exponent. -/
theorem exact_initialization (hd : 0 < d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ∃ R : BoundaryRegularRealization Ω q,
      (∃ i, R.mesh.WholeMapAffine i) ∧
      (∀ i, Nonempty (RegularCellExtension (R.mesh.T i) q)) ∧
      (∀ i, ∃ a : E d →ᵃ[ℝ] ℝ, (R.mesh.T i).forward = B.extension a) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,r,hr,hball,hoff⟩ := B.deep_ball hd hΩ hne
  obtain ⟨ε,hε,hbudget⟩ := B.correction_budget
  have hg : ContDiff ℝ 1 B.level := (B.level_regular hq hreg).of_le (by exact_mod_cast hq)
  obtain ⟨p,hc,M,hsmall,ha,he,hl,ho⟩ :=
    GridInterpolation.fitted_C1 hΩ B.level hg B.level_sign ε hε r hr
  let D := negativeOpen p hc
  let u (x : E d) := B.weight x * (p x - B.level x)
  obtain ⟨hlift,hsign⟩ := hbudget (fun x => p x-B.level x)
    (fun x => ⟨(he x).1.le,(le_abs_self _).trans (he x).2⟩) hl
  obtain ⟨F,hF,hK,hJ⟩ := Collar.exists_halfLipschitz_ambientHomeomorph hlift
  have happly (x : E d) : F x = A.ray x (u x) := hF x
  have hmem (x : E d) : F x ∈ (Ω : Set (E d)) ↔ x ∈ (D : Set (E d)) := by
    change F x ∈ (Ω : Set (E d)) ↔ p x < 0
    rw [happly]
    have h := hsign x
    rw [show B.level x + (p x - B.level x) = p x by ring] at h
    exact h
  have him : F '' (D : Set (E d)) = (Ω : Set (E d)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      refine ⟨F.symm y,(hmem _).mp ?_,F.apply_symm_apply y⟩
      rwa [F.apply_symm_apply]
  have hfix : ∀ y ∈ ball z r, F y = y := by
    intro y hy
    rw [happly,show u y = 0 by unfold u; rw [hoff y hy,zero_mul],A.ray_zero]
  have hz : z ∈ (D : Set (E d)) := (hmem z).mp (by
    rw [hfix z (mem_ball_self hr)]
    exact hball (mem_ball_self hr))
  have hn : (D : Set (E d)).Nonempty := ⟨z,hz⟩
  choose a ha' using ha
  let P : ∀ s : simplicialTopCells M.complex, CellwiseLift.Chart q F
      (simplicialTopCellHull M.complex s) := fun s =>
    { g := B.extension (a s)
      U := univ
      isOpen := isOpen_univ
      contains := subset_univ _
      regular := (B.extension_regular hq hreg _).contDiffOn
      agrees := by
        intro y hy
        rw [happly]
        unfold extension u
        rw [ha' s hy] }
  let R := CellwiseLift.build M hn F him hK hJ P hq (CellwiseLift.regular_image F him ho.symm)
  refine ⟨R,?_,fun i => ⟨(CellwiseLift.volume M hn F him hK hJ P hq).regularCell i⟩,
    fun i => ⟨a ((CellwiseLift.enumeration M).2 i),rfl⟩⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hz)
  let i := (CellwiseLift.enumeration M).2.symm s
  refine ⟨i,AffineMap.id ℝ (E d),?_⟩
  intro y hy
  have hy' : y ∈ simplicialTopCellHull M.complex s := by
    change y ∈ simplicialTopCellHull M.complex ((CellwiseLift.enumeration M).2 i) at hy
    simpa only [i,Equiv.apply_symm_apply] using hy
  exact (CellwiseLift.agrees M hn F him hK P i hy).trans
    (hfix y (mem_ball.mpr (hsmall s y hy' z hs)))

end RitzPk.Completion.Geometry.P18.GaugeLevel
