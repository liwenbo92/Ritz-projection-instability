import RitzPk.Completion.Public.LipschitzR64Fibres

/-!
# Affine flow times on the body and annuli

The product coordinates of the smooth atlas are redundant. On a body
cell fix the third slot to the positive upper height and use the second
slot for the affine normalized time. This allows zero physical time.
On a later annulus one can also keep the second slot at one.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry CompatibleNodal Set Metric
open scoped Classical NNReal Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

def BodySloped (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (f : E d → E d) (S : Set (E d)) : Prop :=
  ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
    MapsTo T S (P.atlasBox Q z) ∧ (∀ x ∈ S, (T x).2.2 = P.upper) ∧
      EqOn (P.atlasMap Q z ∘ T) f S

private def bodySlots (v : E d →ᵃ[ℝ] E d) (t : E d →ᵃ[ℝ] ℝ) (U : ℝ) :
    E d →ᵃ[ℝ] (E d × ℝ × ℝ) where
  toFun x := (v x,t x,U)
  linear := v.linear.prod (t.linear.prod 0)
  map_vadd' x w := Prod.ext (v.map_vadd x w)
    (Prod.ext (t.map_vadd x w) (by simp))

theorem body_sloped (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1)))
    (hs : (Q.mesh m).physicalFace i s ⊆ frontier (P.proxy : Set (E d)))
    (S : Set (E d)) (hne : S.Nonempty) (f : E d → E d)
    (v : E d →ᵃ[ℝ] E d) (hv : MapsTo v S ((Q.mesh m).referenceFace i s))
    (a : E d →ᵃ[ℝ] ℝ) (ha : MapsTo a S (Icc 0 P.upper))
    (he : ∀ x ∈ S, f x = P.flow (((Q.mesh m).T i).forward (v x),a x)) :
    BodySloped P Q f S := by
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨k,t,hs',A,hA,hg⟩ := Q.macro_owner m i s hs ⟨v x₀,hv hx₀⟩
  let z : Q.Flag := ⟨(k,t),hs'⟩
  have hu := P.lower_pos.trans_le P.lower_upper
  let b := P.upper⁻¹ • a
  have hb (x : E d) : b x = a x / P.upper := by
    change P.upper⁻¹ * a x = _
    rw [div_eq_mul_inv,mul_comm]
  refine ⟨z,bodySlots (A.comp v) b P.upper,?_,fun _ _ => rfl,?_⟩
  · intro x hx
    have h : b x ∈ Icc (0:ℝ) 1 := by
      rw [hb]
      exact ⟨div_nonneg (ha hx).1 hu.le,(div_le_one hu).mpr (ha hx).2⟩
    exact ⟨hA (hv hx),h,(half_le_self P.lower_pos.le).trans P.lower_upper,le_rfl⟩
  intro x hx
  change P.atlasMap Q z (A (v x),b x,P.upper) = f x
  have h : (Q.initial.mesh.T z.val.1).forward (A (v x)) =
      ((Q.mesh m).T i).forward (v x) := hg (hv hx)
  rw [P.atlas_eval Q z _ (hA (hv hx)),hb,div_mul_cancel₀ _ hu.ne',h,he x hx]

/-- The inverse time factor is the reciprocal of a fixed positive
constant, independent of the minimum time on the body cell. -/
theorem body_atlas_inverse (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Q.Flag, ∀ x ∈ P.atlasBox Q z, x.2.2 = P.upper →
      ∀ y ∈ P.atlasBox Q z, y.2.2 = P.upper →
        dist x y ≤ L * dist (P.atlasMap Q z x) (P.atlasMap Q z y) := by
  let R := Q.initial.toFixedRealization
  let B := FixedChart.commonChartBound R
  let A := max B P.upper⁻¹
  have hu := P.lower_pos.trans_le P.lower_upper
  have hB : 0 < B := FixedChart.commonChartBound_pos R
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  refine ⟨A*P.metricConstant,mul_pos hA P.metricConstant_pos,?_⟩
  rintro z ⟨x,s,u⟩ hx hs ⟨y,t,v⟩ hy ht
  change u = P.upper at hs
  change v = P.upper at ht
  subst u v
  have hx' : x ∈ Q.patch z := hx.1
  have hy' : y ∈ Q.patch z := hy.1
  let g := (Q.initial.mesh.T z.val.1).forward
  have hm (w) (hw : w ∈ Q.patch z) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      (g w,r*P.upper) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R :=
    P.strip_subset_tube ⟨z.property ⟨w,hw,rfl⟩,mul_nonneg hr.1 hu.le,
      mul_le_of_le_one_left hu.le hr.2⟩
  have hmetric := (div_le_iff₀ P.metricConstant_pos).mp
    (P.metric _ (hm x hx' s hx.2.1) _ (hm y hy' t hy.2.1)).1
  have hb : dist x y ≤ dist (g x) (g y)*B :=
    (div_le_iff₀ hB).mp ((FixedChart.common_biLipschitz R z.val.1).2 x
      (FixedChart.referenceFace_subset _ _ _ hx') y
      (FixedChart.referenceFace_subset _ _ _ hy')).1
  have ht' : dist s t = P.upper⁻¹ * dist (s*P.upper) (t*P.upper) := by
    rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos hu]
    field_simp [hu.ne'] <;> ring
  rw [P.atlas_eval Q z x hx',P.atlas_eval Q z y hy',mul_assoc]
  rw [mul_comm _ P.metricConstant] at hmetric
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmetric hA.le)
  simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  apply max_le
  · rw [mul_comm] at hb
    exact hb.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg hA.le)
  rw [ht']
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg hA.le

private theorem common_inverse (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : E d → E d) (S : Set (E d)),
      Sloped P Q f S ∨ BodySloped P Q f S →
      ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
        MapsTo T S (P.atlasBox Q z) ∧ EqOn (P.atlasMap Q z ∘ T) f S ∧
          ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ L * dist (f x) (f y) := by
  obtain ⟨L,hL,h⟩ := atlas_inverse P Q
  obtain ⟨J,_,g⟩ := body_atlas_inverse P Q
  refine ⟨max L J,hL.trans_le (le_max_left _ _),?_⟩
  intro f S hs
  rcases hs with ⟨z,T,ht,ho,hf⟩ | ⟨z,T,ht,ho,hf⟩
  · refine ⟨z,T,ht,hf,?_⟩
    intro x hx y hy
    rw [← hf hx,← hf hy]
    exact (h z _ (ht hx) (ho x hx) _ (ht hy) (ho y hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · refine ⟨z,T,ht,hf,?_⟩
    intro x hx y hy
    rw [← hf hx,← hf hy]
    exact (g z _ (ht hx) (ho x hx) _ (ht hy) (ho y hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- On a raw mesh the reference diameter already has the physical
scale. Both forms of affine lift give the same uniform model. -/
theorem raw_slope_models (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    {r D κ A : ℝ} (hr : 0 < r) (hD : 0 < D) (hκ : 0 < κ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ (M : MappedMesh Ω) (i : Fin M.n),
      r*h ≤ diam (M.T i).refCell → diam (M.T i).refCell ≤ D*h →
      0 < physicalInradius (M.T i).refCell →
      diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ κ →
      Scaled (M.T i).forward (M.T i).refCell 1 A →
      Sloped P Q (M.T i).forward (M.T i).refCell ∨
        BodySloped P Q (M.T i).forward (M.T i).refCell → Model M i C h := by
  obtain ⟨L,hL,hl⟩ := common_inverse P Q
  let b := max L (L*A*D)
  let J := ((Fintype.card (Fin (d+1)) : ℝ)*κ)/r
  let C := max A (max (J*A) ((curvature P Q : ℝ)*b^2))
  have hb : 0 < b := hL.trans_le (le_max_left _ _)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨C,ha.trans_le (le_max_left _ _),?_⟩
  intro h hh M i hlow hup hin hshape hs hkind
  obtain ⟨z,T,ht,hf,hw⟩ := hl _ _ hkind
  let G := ∑ v, ‖coordDerivative (referenceBasis M i) v‖
  have hg : G * h ≤ J := by
    rw [← referenceBasis_hull M i] at hin hshape
    have hj := sum_coordDerivative_mul_diam_le_of_shape (referenceBasis M i) hin hshape
    rw [referenceBasis_hull] at hj
    have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    refine (le_div_iff₀ hr).mpr ?_
    rw [mul_assoc,mul_comm h]
    exact (mul_le_mul_of_nonneg_left hlow hG).trans hj
  refine AtlasTile.model (P := P) (Q := Q) ?_ hh
  refine ⟨?_,z,T,ht,hf,b,hb,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  · intro x hx y hy
    have hi := (hs _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)).1
    rw [one_mul,(M.T i).rightInverse hx,(M.T i).rightInverse hy] at hi
    refine (mul_le_mul hg hi dist_nonneg hJ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
  intro x hx y hy
  have hxy := hw x hx y hy
  refine ⟨?_,hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
  have hd := (dist_le_diam_of_mem (M.T i).boundedRef hx hy).trans hup
  have hs' := (hs x hx y hy).2
  rw [mul_one] at hs'
  calc
    dist (T x) (T y) ≤ L*(A*(D*h)) :=
      hxy.trans (mul_le_mul_of_nonneg_left (hs'.trans
        (mul_le_mul_of_nonneg_left hd ha.le)) hL.le)
    _ = L*A*D*h := by ring
    _ ≤ b*h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le

end RitzPk.Completion.Public.Annular
