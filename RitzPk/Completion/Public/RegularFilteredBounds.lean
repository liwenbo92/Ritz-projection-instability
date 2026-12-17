import RitzPk.Completion.Public.RegularFilteredAnchor
import RitzPk.Completion.Public.RegularFilteredTransfer
import RitzPk.Completion.Public.RegularSecondProjection
import RitzPk.Completion.Public.PolynomialAffineError

/-! One correction with estimates on the actual chosen representative.
Constants are selected before the raw mesh, grading and active depth. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open RegularPhysical PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open Set Metric Filter
open scoped Classical BigOperators NNReal Topology

variable {d q n m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g : E d → V} {S : Set (E d)}

theorem closed_eq (hd : S ⊆ closure (interior S))
    (hf : ∀ x ∈ S, ContDiffAt ℝ n f x) (hg : ∀ x ∈ S, ContDiffAt ℝ n g x)
    (he : EqOn f g S) (x : E d) (hx : x ∈ S) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  induction n generalizing V with
  | zero => simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,he hx]
  | succ n ih =>
    have hf' (z : E d) (hz : z ∈ S) := HigherHolder.low (hf z hz)
    have hg' (z : E d) (hz : z ∈ S) := HigherHolder.low (hg z hz)
    have hd' : EqOn (fderiv ℝ f) (fderiv ℝ g) S := by
      intro z hz
      have hc : ‖fderiv ℝ (fun t => f t - g t) z‖ ≤ 0 := by
        refine derivative_closed hd (fun y hy => (hf' y hy).sub (hg' y hy)) le_rfl ?_ hz
        intro y hy w hw
        simp only [he hy,he hw,sub_self,dist_self,zero_mul,le_refl]
      erw [(((hf' z hz).differentiableAt one_ne_zero).hasFDerivAt.sub
        ((hg' z hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv] at hc
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))
    have h := ih (fun y hy => HigherHolder.derivative (hf y hy))
      (fun y hy => HigherHolder.derivative (hg y hy)) hd'
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,h]

def AtOrder (r : ℕ) (S : Set (E d)) (B : ℝ) (u : E d → E d) : Prop :=
  (∀ x ∈ S, ContDiffAt ℝ r u x) ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ r u x‖ ≤ B

variable {u v : E d → E d} {B H K L κ : ℝ}

theorem AtOrder.sub (hu : AtOrder n S B u) (hv : AtOrder n S H v) :
    AtOrder n S (B+H) (fun x => u x - v x) := by
  refine ⟨fun x hx => (hu.1 x hx).sub (hv.1 x hx),?_⟩
  intro x hx
  rw [jet_sub (hu.1 x hx) (hv.1 x hx),JetEstimate.gap]
  exact (norm_sub_le _ _).trans (add_le_add (hu.2 x hx) (hv.2 x hx))

theorem AtOrder.pull {T : Set (E d)} (hu : AtOrder n S B u) (A : E d →ᵃ[ℝ] E d)
    (h : MapsTo A T S) (hk : 0 ≤ K) (hA : ∀ x y, dist (A x) (A y) ≤ K*dist x y) :
    AtOrder n T (K^n*B) (fun x => u (A x)) := by
  refine ⟨fun x hx => (hu.1 _ (h hx)).comp x
    ((FaceJet.affine_smooth A).of_le le_top).contDiffAt,?_⟩
  intro x hx
  have hl : LipschitzOnWith ⟨K,hk⟩ A univ :=
    LipschitzOnWith.of_dist_le_mul (fun x _ y _ => hA x y)
  have hd : ‖A.linear.toContinuousLinearMap‖ ≤ K :=
    (Osc.affine_deriv A 0).le_of_lipschitzOn univ_mem hl
  have hh := jet_linear (x := x) A (ContinuousLinearMap.id ℝ (E d)) zero_le_one hk
    (fun t => by rw [one_mul] <;> exact le_rfl) hd (hu.1 _ (h hx))
  rw [one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hu.2 _ (h hx)) (pow_nonneg hk _))

theorem at_sum {ι : Type} (s : Finset ι) (w : ι → E d → E d)
    (hw : ∀ i ∈ s, AtOrder (q+1) S B (w i)) :
    AtOrder (q+1) S (s.card * B) (fun x => ∑ i ∈ s, w i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨fun _ _ => contDiffAt_const,?_⟩
    intro x _
    have hz := VectorPolynomial.next_zero (r := q) (p := (0 : E d → E d)) (zero_degree q) x
    change ‖iteratedFDeriv ℝ (q+1) (0 : E d → E d) x‖ ≤ 0
    rw [hz,norm_zero] <;> exact le_rfl
  | @insert i s hi ih =>
    have a := hw i (Finset.mem_insert_self _ _)
    have b := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine ⟨fun x hx => (a.1 x hx).add (b.1 x hx),?_⟩
    intro x hx
    exact (jet_add (a.1 x hx) (b.1 x hx)).trans
      ((add_le_add (a.2 x hx) (b.2 x hx)).trans_eq (by ring))

variable (P : ClosedFaces Ω m)

theorem old_bounds :
    ∃ H : ℝ, 0 < H ∧ ∀ a r, r ≤ m →
      AtOrder r (P.realization.mesh.referenceFace (P.cell a) (P.face a)) H (P.extension a).map := by
  let U (a : Fin P.count) := P.realization.mesh.referenceFace (P.cell a) (P.face a)
  have reg (a : Fin P.count) (x : E d) (hx : x ∈ U a) : ContDiffAt ℝ m (P.extension a).map x :=
    (P.extension a).regular.contDiffAt
      ((P.extension a).neighborhood_open.mem_nhds ((P.extension a).contains hx))
  have hc (a : Fin P.count) : IsCompact (U a) :=
    ((P.face a).finite_toSet.image (P.realization.mesh.vertices (P.cell a))).isCompact_convexHull ℝ
  choose C hC h using fun a => JetEstimate.compact_bound (hc a) _ (reg a)
  have hsum : 0 ≤ ∑ a, C a := Finset.sum_nonneg (fun a _ => hC a)
  refine ⟨1+∑ a, C a,add_pos_of_pos_of_nonneg zero_lt_one hsum,?_⟩
  intro a r hr
  refine ⟨fun x hx => (reg a x hx).of_le (by exact_mod_cast hr),?_⟩
  intro x hx
  exact (h a r hr x hx).trans ((Finset.single_le_sum (fun b _ => hC b)
    (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one))

def BoundStep (κ B C : ℝ) (r : ℕ) : Prop :=
  ∀ (T : RawSubdivision P.realization), RefShape T.mesh κ →
    ∀ (a : Fin P.count) (i : Fin T.mesh.n)
      (e : Fin T.mesh.n → E d → E d) (u v : E d → E d),
    AtOrder r (T.mesh.T i).refCell B u → Regular P T i v →
    (∀ x ∈ (T.mesh.T i).refCell, u x = (T.mesh.T i).forward x + e i x) →
    (∀ x ∈ (T.mesh.T i).refCell, v x = (T.mesh.T i).forward x +
      clearFace T.mesh (wall P a) e m i x) →
    AtOrder r (T.mesh.T i).refCell C v

/-- The order of the face polynomial filter need not coincide with the
order of the original presentation. Only the requested derivative
bound on each old face and regularity of the output at this order
enter the argument. -/
def FilterStep (κ B C : ℝ) (n r : ℕ) : Prop :=
  ∀ (T : RawSubdivision P.realization), RefShape T.mesh κ →
    ∀ (a : Fin P.count) (i : Fin T.mesh.n)
      (e : Fin T.mesh.n → E d → E d) (u v : E d → E d),
    AtOrder r (T.mesh.T i).refCell B u →
    (∀ x ∈ (T.mesh.T i).refCell, ContDiffAt ℝ r v x) →
    (∀ x ∈ (T.mesh.T i).refCell, u x = (T.mesh.T i).forward x + e i x) →
    (∀ x ∈ (T.mesh.T i).refCell, v x = (T.mesh.T i).forward x +
      clearFace T.mesh (wall P a) e n i x) →
    AtOrder r (T.mesh.T i).refCell C v

set_option maxHeartbeats 4200000 in
theorem filter_step (hd : 0 < d) (hk : 0 < κ) (hb : 0 < B)
    (hq : 0 < q) (hn : q ≤ n)
    (old : ∃ H : ℝ, 0 < H ∧ ∀ a,
      AtOrder (q+1) (P.realization.mesh.referenceFace (P.cell a) (P.face a)) H
        (P.extension a).map) :
    ∃ C : ℝ, 0 < C ∧ FilterStep P κ B C n (q+1) := by
  let K := ((d+1:ℕ):ℝ) * κ
  let D := FixedChart.commonChartBound P.realization
  have hD : 0 < D := FixedChart.commonChartBound_pos _
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨L,hL,hN⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  obtain ⟨H,hH,hface⟩ := old
  let A := K^(q+1)*B + (D*(D*K))^(q+1)*H
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,hanchor⟩ := anchor_estimate d n hq hn hL hA hK.le
  obtain ⟨W,hW,hpoly⟩ := partial_uniform d n hq hn hL hA
  refine ⟨B+W+((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro T hs a i e u v hu hv he hv'
  let M := T.mesh
  let S := (M.T i).refCell
  let U := wall P a
  let F := marked M U i
  let b := referenceBasis M i
  let π := project M U i
  let t := partialLift M U e n i
  obtain ⟨_,J,hJ,hJe⟩ := raw_contact P T a i
  have hs1 : 0 < physicalInradius (affineBasisHull b) := by
    rw [show affineBasisHull b = S from referenceBasis_hull M i]
    exact (hs i).1
  have hs2 : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ := by
    rw [show affineBasisHull b = S from referenceBasis_hull M i]
    exact (hs i).2
  have hnorm := hN b hs1 hs2
  have hδ := (AffineSimplexNormalization.physical_ball_of_shape hd b hk hs1 hs2).1
  rw [show affineBasisHull b = S from referenceBasis_hull M i] at hnorm hδ
  have hweight : (∑ j, ‖coordDerivative b j‖) * diam S ≤ K := by
    rw [← show affineBasisHull b = S from referenceBasis_hull M i]
    simpa only [Fintype.card_fin,K] using! sum_coordDerivative_mul_diam_le_of_shape b hs1 hs2
  have hconv : Convex ℝ S := by
    unfold S
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  let r := fun j x => u (π j x) - (P.extension a).map (J (π j x))
  have hr (j : Fin (d+1)) (hj : j ∈ F) :
      AtOrder (q+1) S A (r j) ∧ ∀ x ∈ S, r j x = e i (π j x) := by
    obtain ⟨hp,hπ,hJπ⟩ := projected_contact_metric P T a i J hJ hJe hK.le hweight j hj
    refine ⟨(hu.pull (π j) (fun _ hx => (hp hx).1) hK.le hπ).sub
      ((hface a).pull (J.comp (π j)) (hJ.comp hp)
      (by positivity : 0 ≤ D*(D*K)) hJπ),?_⟩
    intro x hx
    have hz : (P.extension a).map (J (π j x)) = (M.T i).forward (π j x) := hJe (hp hx)
    unfold r
    rw [hz,he _ (hp hx).1,add_sub_cancel_left]
  have ht : VectorPolynomial n t := degree_partial M U e n i
  have htm : AtOrder (q+1) S W t := by
    refine ⟨fun _ _ => (ht.smooth.of_le le_top).contDiffAt,?_⟩
    by_cases hne : F.Nonempty
    · obtain ⟨j,hj⟩ := hne
      obtain ⟨p,hp,hp',_⟩ := trace_model hconv (M.T i).boundedRef
        ⟨_,reference_vertex_mem M i j⟩ hA.le (hr j hj).1.1 (hr j hj).1.2
      apply hpoly M U i e p hδ hnorm hp
      intro y hy
      have hyn := referenceFace_subset M i _ hy
      have hvy : r j y = e i y := by
        rw [(hr j hj).2 y hyn]
        exact congrArg (e i) (project_fixed M U i j hy)
      rw [← hvy]
      exact hp' y hyn
    · apply hpoly M U i e 0 hδ hnorm (zero_degree q)
      intro y hy
      have h0 : marked M U i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [h0] at hy
      simp [MappedMesh.referenceFace] at hy
  let w := fun j x => b.coord j x • (r j x - t (π j x))
  have hw (j : Fin (d+1)) (hj : j ∈ F) : AtOrder (q+1) S C (w j) := by
    obtain ⟨hu',he'⟩ := hr j hj
    refine ⟨?_,?_⟩
    · intro x hx
      have hl : ContDiff ℝ (↑(q+1:ℕ)) (fun z => b.coord j z) :=
        (FaceJet.affine_smooth _).of_le le_top
      have hp : ContDiff ℝ (↑(q+1:ℕ)) (fun z => π j z) := (FaceJet.affine_smooth _).of_le le_top
      exact hl.contDiffAt.smul ((hu'.1 x hx).sub
        (((ht.smooth.of_le le_top).comp hp).contDiffAt))
    · intro x hx
      have hgrad : ‖(b.coord j).linear.toContinuousLinearMap‖ * diam S ≤ K :=
        le_trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun a _ => norm_nonneg (coordDerivative b a))
            (Finset.mem_univ j)) diam_nonneg) hweight
      refine hanchor M U i e j hj (r j) he' hu'.1 hu'.2 hδ hnorm (b.coord j) hgrad x hx ?_
      · have hx' : x ∈ convexHull ℝ (range b) := (referenceBasis_hull M i).symm.subset hx
        rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg b hx' j)]
        change b.coord j x ≤ 1
        rw [← b.sum_coord_apply_eq_one x]
        exact Finset.single_le_sum (fun c _ => coord_nonneg b hx' c) (Finset.mem_univ j)
  have hR := (hu.sub htm).sub (at_sum F w hw)
  have heq : EqOn v (fun x => u x - t x - ∑ j ∈ F, w j x) S := by
    intro x hx
    have hc : correction M U (e - partialLift M U e n) i x = ∑ j ∈ F, w j x := by
      rw [correction_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold w
      rw [(hr j hj).2 x hx] <;> rfl
    dsimp only
    rw [hv' x hx,residual_shift,shift,he x hx]
    change (M.T i).forward x + (e i x - t x - correction M U (e - partialLift M U e n) i x) =
      (M.T i).forward x + e i x - t x - ∑ j ∈ F, w j x
    rw [hc]
    abel
  refine ⟨hv,?_⟩
  intro x hx
  rw [closed_eq (FixedHost.referenceOpen_closure M i).symm.subset hv hR.1 heq x hx]
  have hcard : (F.card : ℝ) ≤ ((d+1:ℕ):ℝ) := by
    exact_mod_cast (show F.card ≤ d+1 by simpa using Finset.card_le_univ F)
  exact (hR.2 x hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hC.le))

set_option maxHeartbeats 4200000 in
theorem bound_step (hd : 0 < d) (hk : 0 < κ) (hb : 0 < B)
    (hq : 0 < q) (hm : q+1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ BoundStep P κ B C (q+1) := by
  obtain ⟨H,hH,h⟩ := old_bounds P
  obtain ⟨C,hC,step⟩ := filter_step P hd hk hb hq (show q ≤ m by omega)
    ⟨H,hH,fun a => h a _ hm⟩
  refine ⟨C,hC,?_⟩
  intro T hs a i e u v hu hv he he'
  exact step T hs a i e u v hu
    (fun x hx => (hv.1 x hx).of_le (by exact_mod_cast hm)) he he'

end RitzPk.Completion.Public.FilteredLift
