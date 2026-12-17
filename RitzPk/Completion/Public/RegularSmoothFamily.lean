import RitzPk.Completion.Public.RegularSmoothNormalize
import RitzPk.Completion.Public.RegularSmoothReach
import RitzPk.Completion.Public.RegularSmoothSecant

/-!
# One smooth history for every finite derivative order

Only the structural dyadic level enters the choice of filter. The
result is a single collection of maps, including on the finitely many
early levels where a particular derivative can exceed the filter degree.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Metric Filter
open RitzPk.Completion.Geometry PersistentFixed BoundaryProjection CompatibleNodal
open PolynomialHistory PolynomialHistory.ClosedFaces FilteredLift
open PolynomialHistory.NodalImage (RefShape)
open scoped Classical NNReal Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem marked_scale (P : ClosedFaces Ω 1) (T : RawSubdivision P.realization)
    {lo up : ℝ} (hm : T.mesh.maxDiameter ≤ up)
    (hb : ∀ i, ((T.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty →
      lo ≤ diam (T.mesh.T i).cell)
    (i : Fin T.mesh.n) (a : Fin P.count) (ha : (marked T.mesh (wall P a) i).Nonempty) :
    diam (T.mesh.T i).refCell ∈ Icc (lo / FixedChart.commonChartBound P.realization)
      (FixedChart.commonChartBound P.realization * up) := by
  let R := P.realization
  have hD := FixedChart.commonChartBound_pos R
  obtain ⟨j,hj⟩ := ha
  have hx := hb i ⟨physicalVertex T.mesh i j,physicalVertex_mem T.mesh i j,
    wall_subset P a ((mem_marked T.mesh (wall P a) i j).mp hj)⟩
  have h := (FixedChart.image_diameter_bounds (R.mesh.T (T.parent i))
    (R.chartBiLipschitz (T.parent i)) (T.referenceInto i)
    (Host.chart_ref_compact (T.mesh.T i))).2
  rw [T.original_image i] at h
  refine ⟨(div_le_iff₀ hD).mpr ?_,(T.reference_diameter_le i).trans
    (mul_le_mul_of_nonneg_left hm hD.le)⟩
  rw [mul_comm]
  exact (hx.trans h).trans (mul_le_mul_of_nonneg_right
    (FixedChart.chartBound_le_common R (T.parent i)) diam_nonneg)

theorem smooth_maker (P : ClosedFaces Ω 1) (hg : P.GlobalSmooth)
    (hd : 0 < d) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ L : ℝ} (hk : 0 < κ) (hL : 0 < L) (U : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∃ H : ℕ → ℝ, (∀ r, 0 < H r) ∧
      ∀ p (T : RawSubdivision P.realization), RefShape T.mesh κ →
      T.mesh.maxDiameter ≤ U*dyadic p →
      (∀ i, ((T.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty →
        L*dyadic p ≤ diam (T.mesh.T i).cell) →
      0 < T.mesh.maxDiameter → P.rate t T.mesh.maxDiameter ≤ 1/2 →
      ∃ Z : ProjectionAt P T (P.rate t T.mesh.maxDiameter),
        ∀ i r, 2 ≤ r → AtOrder r (T.mesh.T i).refCell (H r) (Z.g i) := by
  let D := FixedChart.commonChartBound P.realization
  have hD : 0 < D := FixedChart.commonChartBound_pos _
  let l (p : ℕ) := L*dyadic p/D
  let u (p : ℕ) := D*(U*dyadic p)
  have hl (p : ℕ) : 0 < l p := div_pos (mul_pos hL (dyadic_pos p)) hD
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,mul_zero] using (dyadic_tendsto_zero.const_mul U).const_mul D
  obtain ⟨f,_,H,hH,hreach⟩ := reach_schedule P hg hd hk l u hl hu
  obtain ⟨t,ht,project⟩ := smooth_project P hd reg hk (hH 2)
  refine ⟨t,ht,H,hH,?_⟩
  intro p T hs hm hb hh small
  let Q := fun j i => Reach P T (f p) i j
  have hr (i : Fin T.mesh.n) (g : E d → E d) (hq : Q P.count i g) (r : ℕ) (h : 2 ≤ r) :=
    hreach p r h T hs i (marked_scale P T hm hb i) g hq
  obtain ⟨Z,hZ⟩ := project T hs hh small (f p) Q (reach_reg P T (f p))
    (fun i => by simp only [Q,Reach])
    (reach_advances P T (f p)) (fun i g h => hr i g h 2 le_rfl)
  exact ⟨Z,fun i => hr i _ (hZ i)⟩

set_option maxHeartbeats 5000000 in
theorem smooth_local (hd : 2 ≤ d) (P : ClosedFaces Ω 1) (hg : P.GlobalSmooth)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ G : RegularGeometryConstants, ∃ a b : ℝ, 0 < b ∧
      StrongTheorem Ω k hd .nonnegative ell (fun _ _ _ F =>
        ∃ Q : LocalReconstruction P.realization 1 F G a b,
          Q.Preserves K ∧ (∀ J, (Q.mesh J).maxDiameter ≤ 1) ∧
          (∀ J i, Nonempty (SmoothCellGeometry ((Q.mesh J).T i))) ∧
          (∀ m : ℕ, Nonempty (NormalizedRegularMaps Q.mesh m G))) := by
  cases d with
  | zero => omega
  | succ n =>
    have hd' : 0 < n+1 := by omega
    obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
    obtain ⟨H,A,κ,lo,up,hs,hκ,_,_,grid⟩ := Active.calibrated P K hd hk seed
    obtain ⟨t,ht,B,hB,make⟩ := smooth_maker P hg hd' reg hκ
      (mul_pos (by norm_num : (0:ℝ) < 2) H.boundaryLower_pos) up
    obtain ⟨f,hf,hsmall⟩ := rate_start P reg t up
    obtain ⟨s,g,hfs,hready⟩ := ready_exists H (Calibration.base_nonneg H) f
    have hs0 := hf.trans hfs
    have ha := ProjectionAt.multiplier_pos P ht
    obtain ⟨G,hG⟩ := smooth_package hd ha hκ (Moving.bound_pos P.realization)
      (H := B) (fun r => (hB r).le)
    refine ⟨G,ProjectionAt.multiplier P t,H.boundaryLower/H.coarseUpper,
      div_pos H.boundaryLower_pos H.coarseUpper_pos,A.structural,?_⟩
    intro Λ ν hΛ hν
    obtain ⟨W,paid,_,_,_,_,he⟩ := single_levels (charge_pos (ν := ν) H hΛ)
      H.rho_pos H.rho_lt_one.le hν 1 s g
    obtain ⟨X,sz,hmx⟩ := grid W he (H.minimumClockGap_pos.trans_le hready.separated) hs0
    have hj (j : ℕ) := (FixedChart.diameters_pos hd' (X.raw j).mesh).2
    have hf' (j : ℕ) : f ≤ W.m j := (hfs.trans W.ready).trans (W.m_mono (Nat.zero_le _))
    have hbd (j : ℕ) (i : Fin (X.raw j).mesh.n)
        (hi : (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty) :
        2*H.boundaryLower*dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell := by
      have h := (sz.boundary j i hi).1
      rw [congrFun he j] at h
      exact h
    choose Z hz using fun j => make (W.m j) (X.raw j) (sz.shape j) (hmx j).2 (hbd j)
      (hj j) (hsmall (W.m j) (hf' j) _ (hj j) (hmx j).2)
    obtain ⟨F,Q,hQ,hK,hsm⟩ := assembleAt (P := P) (W := W) ht hd le_rfl reg K hs hκ
      he X sz Z hready hell hΛ hν paid
    obtain ⟨U,Y,hY,_,hsize,hy,hz'⟩ := hG Q (by
      intro j
      rw [hQ j]
      exact sz.shape j) (by
      intro j
      rw [hQ j]
      intro i
      exact ((Z j).image hd).tile_bound i ((X.raw j).common_biLipschitz i)) (by
      intro j
      rw [hQ j]
      intro i r hr
      exact (hz j i r hr).2) (hsm hg)
    refine ⟨U,Y,⟨hK.support,?_⟩,hsize,hy,hz'⟩
    rw [hY]
    exact hK.fixed

end RitzPk.Completion.Public.RegularPhysical
