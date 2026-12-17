import RitzPk.Completion.Public.LipschitzAnnularAtlas
import RitzPk.Completion.Geometry.PersistentReferenceBounds
import RitzMain.Realization.InradiusBarycentricDerivative

/-!
# A single inverse bound for all sloped strips

Only the unrefined collar has to carry scaled bi-Lipschitz estimates.
On every first strip we work directly with angular coordinates and
physical flow time. No metric hypothesis on their affine lifts is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzMain.Geometry.OrderedRefinement RitzPk.Completion.Geometry
open Set Metric CompatibleNodal
open scoped Classical NNReal Topology

variable {d t : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {M : MappedMesh Ω} {i : Fin M.n} {A C h : ℝ}

def Scaled (f : E d → E d) (S : Set (E d)) (H A : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    H * dist x y ≤ A * dist (f x) (f y) ∧
    dist (f x) (f y) ≤ A * H * dist x y

/-- The scalar time is already in physical units. The remaining slot
is held at one in order to reuse the smooth atlas of the body prisms. -/
def Sloped (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (f : E d → E d) (S : Set (E d)) : Prop :=
  ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
    MapsTo T S (P.atlasBox Q z) ∧ (∀ x ∈ S, (T x).2.1 = 1) ∧
      EqOn (P.atlasMap Q z ∘ T) f S

theorem Model.weaken (H : Model M i A h) (hAC : A ≤ C) (hh : 0 ≤ h) :
    Model M i C h := by
  obtain ⟨hi,g,h₀,h₁⟩ := H
  exact ⟨fun x hx y hy => (hi x hx y hy).trans (mul_le_mul_of_nonneg_right hAC dist_nonneg),
    g,fun x hx => (h₀ x hx).trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _)),
    fun x hx y hy => (h₁ x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hh) dist_nonneg)⟩

/-- Recover both parameters through the original flow and the initial
closed-cell inverse, even on lower dimensional intersections. -/
theorem atlas_inverse (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Q.Flag, ∀ x ∈ P.atlasBox Q z, x.2.1 = 1 →
      ∀ y ∈ P.atlasBox Q z, y.2.1 = 1 →
        dist x y ≤ L * dist (P.atlasMap Q z x) (P.atlasMap Q z y) := by
  let R := Q.initial.toFixedRealization
  let B := FixedChart.commonChartBound R
  let A := max B 1
  have hB : 0 < B := FixedChart.commonChartBound_pos R
  have hA : 1 ≤ A := le_max_right _ _
  refine ⟨A*P.metricConstant,mul_pos (zero_lt_one.trans_le hA) P.metricConstant_pos,?_⟩
  rintro z ⟨x,s,u⟩ hx hs ⟨y,t,v⟩ hy ht
  change s = 1 at hs
  change t = 1 at ht
  subst s t
  have hx' : x ∈ Q.patch z := hx.1
  have hy' : y ∈ Q.patch z := hy.1
  let g := (Q.initial.mesh.T z.val.1).forward
  have hm (w) (hw : w ∈ Q.patch z) (r) (hr : r ∈ Icc (P.lower/2) P.upper) :
      (g w,r) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R :=
    ⟨z.property ⟨w,hw,rfl⟩,
      (neg_neg_of_pos P.a_pos).le.trans ((half_pos P.lower_pos).le.trans hr.1),
      hr.2.trans P.upper_R.le⟩
  have hmetric := (div_le_iff₀ P.metricConstant_pos).mp
    (P.metric _ (hm x hx' u hx.2.2) _ (hm y hy' v hy.2.2)).1
  have hb : dist x y ≤ dist (g x) (g y)*B :=
    (div_le_iff₀ hB).mp ((FixedChart.common_biLipschitz R z.val.1).2 x
      (FixedChart.referenceFace_subset _ _ _ hx') y
      (FixedChart.referenceFace_subset _ _ _ hy')).1
  rw [P.atlas_eval Q z x hx',P.atlas_eval Q z y hy',one_mul,one_mul,mul_assoc]
  rw [mul_comm _ P.metricConstant] at hmetric
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmetric (zero_le_one.trans hA))
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  apply max_le
  · rw [mul_comm] at hb
    exact hb.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg
      (zero_le_one.trans hA))
  exact (le_mul_of_one_le_left dist_nonneg hA).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hA))

/-- The reference shape constants range over a fixed finite list of
ordered bases. They are independent of both the start and the depth. -/
theorem slope_models (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (B : Fin t → AffineBasis (Fin (d+1)) ℝ (E d)) (ha : 0 < A) :
    ∃ C : ℝ, A ≤ C ∧ ∀ (m n : ℕ) (M : MappedMesh Ω) (i : Fin M.n),
      (∃ a : Fin t, ∃ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (M.T i).refCell = affineBasisHull
          (macroGridBases (B a) (2^n) (pow_pos (by norm_num) n) q)) →
      Scaled (M.T i).forward (M.T i).refCell (heightScale m) A →
      Sloped P Q (M.T i).forward (M.T i).refCell →
      Model M i C (heightScale (m+n)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨r,D,κ,hr,hD,hκ,hgrid⟩ := exists_macroGridCell_shape_bounds B
  obtain ⟨L,hL,hl⟩ := atlas_inverse P Q
  let b := max L (L*A*D)
  let J := ((Fintype.card (Fin (d+1)) : ℝ)*κ)/r
  let C := max A (max (J*A) ((curvature P Q : ℝ)*b^2))
  have hb : 0 < b := hL.trans_le (le_max_left _ _)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨C,le_max_left _ _,?_⟩
  rintro m n M i ⟨a,q,hq⟩ hs ⟨z,T,ht,ho,hf⟩
  have hn := heightScale_pos n
  have hm := heightScale_pos m
  have he : heightScale (m+n) = heightScale m * heightScale n := pow_add _ _ _
  have hn' : ((↑((2:ℕ)^n)) : ℝ)⁻¹ = heightScale n := by
    simp only [heightScale,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  have hgb := hgrid a (2^n) (pow_pos (by norm_num) _) q.val.1 q.val.2
  have hdiam : r*heightScale n ≤ diam (M.T i).refCell ∧
      diam (M.T i).refCell ≤ D*heightScale n ∧ 0 < physicalInradius (M.T i).refCell ∧
        diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ κ := by
    rw [hq,← hn']
    exact hgb.2.2
  let G := ∑ v, ‖coordDerivative (referenceBasis M i) v‖
  have hg : G * heightScale n ≤ J := by
    have hi := hdiam.2.2
    rw [← referenceBasis_hull M i] at hi
    have hj := sum_coordDerivative_mul_diam_le_of_shape (referenceBasis M i) hi.1 hi.2
    rw [referenceBasis_hull] at hj
    have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    refine (le_div_iff₀ hr).mpr ?_
    rw [mul_assoc,mul_comm (heightScale n)]
    exact (mul_le_mul_of_nonneg_left hdiam.1 hG).trans hj
  refine AtlasTile.model (P := P) (Q := Q) ?_ (heightScale_pos _)
  refine ⟨?_,z,T,ht,hf,b,hb,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  · intro x hx y hy
    have hi := (hs _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)).1
    rw [(M.T i).rightInverse hx,(M.T i).rightInverse hy] at hi
    let u := dist ((M.T i).inverse x) ((M.T i).inverse y)
    calc
      G * heightScale (m+n) * u = G * heightScale n * (heightScale m * u) := by rw [he]; ring
      _ ≤ J * (A * dist x y) := mul_le_mul hg hi (mul_nonneg hm.le dist_nonneg) hJ
      _ ≤ C * dist x y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
  intro x hx y hy
  have hxy := hl z _ (ht hx) (ho x hx) _ (ht hy) (ho y hy)
  have hfx : P.atlasMap Q z (T x) = (M.T i).forward x := hf hx
  have hfy : P.atlasMap Q z (T y) = (M.T i).forward y := hf hy
  rw [hfx,hfy] at hxy
  refine ⟨?_,hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
  have hdxy := (dist_le_diam_of_mem (show Bornology.IsBounded (M.T i).refCell by
    rw [← FixedChart.referenceBasis_hull]
    exact (affineBasisHull_isCompact _).isBounded) hx hy).trans hdiam.2.1
  calc
    dist (T x) (T y) ≤ L*(A*heightScale m*(D*heightScale n)) :=
      hxy.trans (mul_le_mul_of_nonneg_left ((hs x hx y hy).2.trans
        (mul_le_mul_of_nonneg_left hdxy (mul_pos ha hm).le)) hL.le)
    _ = L*A*D*heightScale (m+n) := by rw [he]; ring
    _ ≤ b*heightScale (m+n) := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (heightScale_pos _).le

end RitzPk.Completion.Public.Annular
