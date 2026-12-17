import RitzPk.Completion.Public.RegularSecondOscillation

/-!
# C¹,α estimates for the weighted projection from old boundary data

Each residual is evaluated after an affine collapse onto the marked face.
Every vertex of the raw simplex maps to a raw vertex. This yields the
small factor needed for the derivative of the weight without asking for
a Hölder derivative of the original volume map.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical

open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (RefShape)
open scoped Classical BigOperators NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α H K κ : ℝ}

theorem face_osc_second (P : ClosedFaces Ω q) (hq : 2 ≤ q) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ a, Osc (P.realization.mesh.referenceFace (P.cell a) (P.face a))
      1 H (P.extension a).map := by
  have hw (a : Fin P.count) : ∃ C : ℝ, 0 ≤ C ∧
      Osc (P.realization.mesh.referenceFace (P.cell a) (P.face a)) 1 C (P.extension a).map := by
    let U := P.realization.mesh.referenceFace (P.cell a) (P.face a)
    let f := P.extension a
    have hc : IsCompact U := ((P.face a).finite_toSet.image
      (P.realization.mesh.vertices (P.cell a))).isCompact_convexHull ℝ
    have hd (x : E d) (hx : x ∈ U) : ContDiffAt ℝ (↑(1+1:ℕ)) f.map x :=
      (f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hx))).of_le
        (by exact_mod_cast hq)
    have he : ContDiffOn ℝ 1 (fderiv ℝ f.map) U :=
      fun x hx => (show ContDiffAt ℝ 1 (fderiv ℝ f.map) x by
        simpa using HigherHolder.derivative (n := 1) (hd x hx)).contDiffWithinAt
    obtain ⟨L,hL⟩ := he.exists_lipschitzOnWith one_ne_zero (convex_convexHull ℝ _) hc
    refine ⟨L,L.coe_nonneg,fun x hx => (hd x hx).of_le (by norm_num),?_⟩
    intro x hx y hy
    rw [← dist_eq_norm,Real.rpow_one]
    exact hL.dist_le_mul x hx y hy
  choose C hC hc using hw
  exact ⟨∑ a, C a,Finset.sum_nonneg (fun a _ => hC a),fun a =>
    (hc a).enlarge (Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ a))⟩

private def WeightBound (M : MappedMesh Ω) (i : Fin M.n) (K : ℝ) :=
  (∑ j, ‖coordDerivative (referenceBasis M i) j‖) * diam (M.T i).refCell ≤ K

/-- An affine transition is controlled only after the collapse. Its
values off the contact set do not enter this global affine estimate. -/
private theorem extend_affine (M : MappedMesh Ω) (i : Fin M.n)
    (A : E d →ᵃ[ℝ] E d) (hk : 0 ≤ K)
    (hl : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (A x) (A y) ≤ K * dist x y) :
    ∀ x y, dist (A x) (A y) ≤ K * dist x y := by
  let D := A.linear.toContinuousLinearMap
  have hd : ‖D‖ ≤ K := by
    have hu := derivative_closed (FixedHost.referenceOpen_closure M i).symm.subset
      (F := fun z => A z) (fun _ _ => ((FaceJet.affine_smooth A).of_le le_top).contDiffAt)
      hk hl (reference_vertex_mem M i 0)
    rw [(Osc.affine_deriv A _).fderiv] at hu
    exact hu
  intro x y
  have he : D (x-y) = A x - A y := A.linearMap_vsub x y
  rw [dist_eq_norm,dist_eq_norm,← he]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

private theorem zero_vertex_lip (M : MappedMesh Ω) (i : Fin M.n)
    (hk : 0 ≤ K) (hs : WeightBound M i K) (ha : 0 ≤ α) (hH : 0 ≤ H)
    {u : E d → E d} (hu : Osc (M.T i).refCell α H u)
    (hz : ∀ j, u (M.vertices i j) = 0) :
    ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (u x) (u y) ≤ K*H*diam (M.T i).refCell^α*dist x y := by
  let a := H * diam (M.T i).refCell ^ α
  have ha' : 0 ≤ a := mul_nonneg hH (Real.rpow_nonneg diam_nonneg _)
  have hc : Convex ℝ (M.T i).refCell := by rw [M.refSimplex]; exact convex_convexHull ℝ _
  have hbound (z : E d) (hz' : z ∈ (M.T i).refCell) :
      ‖fderiv ℝ u z‖ ≤ K*H*diam (M.T i).refCell^α := by
    let D := fderiv ℝ u z
    let p := firstOrderAffine z (u z) D
    have hr (j : Fin (d+1)) :
        dist (p (M.vertices i j)) 0 ≤ a * diam (M.T i).refCell := by
      have hder (w : E d) (hw : w ∈ (M.T i).refCell) :
          HasFDerivWithinAt (fun t => u t - p t) (fderiv ℝ u w-D) (M.T i).refCell w := by
        have hp : HasFDerivAt (fun t => p t) D w := by
          simpa only [p,firstOrderAffine_apply,map_sub] using
            ((D.hasFDerivAt (x := w)).sub_const (D z)).const_add (u z)
        exact ((hu.diff hw).hasFDerivAt.sub hp).hasFDerivWithinAt
      have ho (w : E d) (hw : w ∈ (M.T i).refCell) : ‖fderiv ℝ u w - D‖ ≤ a :=
        (hu.bound w hw z hz').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem (M.T i).boundedRef hw hz') ha) hH)
      have hv := reference_vertex_mem M i j
      have hm := (hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hder ho hz' hv).trans
        (mul_le_mul_of_nonneg_left
          (show ‖M.vertices i j - z‖ ≤ diam (M.T i).refCell by
            rw [← dist_eq_norm]
            exact dist_le_diam_of_mem (M.T i).boundedRef hv hz') ha')
      have hpz : p z = u z := by simp [p]
      simpa only [hz j,hpz,sub_self,sub_zero,zero_sub,norm_neg,dist_zero_right] using hm
    have he : p = nodal (referenceBasis M i) (fun j => p (M.vertices i j)) := by
      apply nodal_unique
      intro j
      rfl
    rw [mul_assoc]
    apply D.opNorm_le_bound (mul_nonneg hk ha')
    intro v
    have h := nodal_dist M i hs ha' (fun j => p (M.vertices i j)) 0 hr (z+v) z
    rw [← he,dist_eq_norm,dist_eq_norm] at h
    simpa only [p,firstOrderAffine_apply,add_sub_cancel_left,add_sub_cancel_right,
      sub_self,map_zero,add_zero] using h
  intro x hx y hy
  simpa only [dist_eq_norm] using hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ hz => (hu.diff hz).hasFDerivAt.hasFDerivWithinAt) hbound hy hx

private def residueCost (K D α B H : ℝ) :=
  B * K^α * K + H * (D * (D * K))^α * (D * (D * K))

private def termCost (K D α B H : ℝ) :=
  residueCost K D α B H + 2*K*(K*residueCost K D α B H)

private def iterateCost (d : ℕ) (K D α H : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => iterateCost d K D α H n +
      ((d+1:ℕ):ℝ) * termCost K D α (iterateCost d K D α H n) H

def projectionOscCost (P : ClosedFaces Ω q) (κ α H : ℝ) : ℝ :=
  iterateCost d (((d+1:ℕ):ℝ)*κ) (FixedChart.commonChartBound P.realization) α H P.count

private theorem iterate_nonneg (d : ℕ) {D : ℝ} (hk : 0 ≤ K) (hD : 0 ≤ D)
    (α : ℝ) (hH : 0 ≤ H) (n : ℕ) : 0 ≤ iterateCost d K D α H n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterateCost]
    unfold termCost residueCost
    positivity

theorem projectionOscCost_nonneg (P : ClosedFaces Ω q) (hk : 0 < κ)
    (ha : 0 < α) (hH : 0 ≤ H) : 0 ≤ projectionOscCost P κ α H :=
  iterate_nonneg d (show 0 ≤ ((d+1:ℕ):ℝ)*κ by positivity)
    (FixedChart.commonChartBound_pos P.realization).le α hH P.count

variable (P : ClosedFaces Ω q) (S : RawSubdivision P.realization)

theorem projected_contact_metric (a : Fin P.count) (i : Fin S.mesh.n)
    (A : E d →ᵃ[ℝ] E d)
    (hA : MapsTo A (contact P S a i) (P.realization.mesh.referenceFace (P.cell a) (P.face a)))
    (he : EqOn ((P.extension a).map ∘ A) (S.mesh.T i).forward (contact P S a i))
    (hk : 0 ≤ K) (hs : (∑ j, ‖coordDerivative (referenceBasis S.mesh i) j‖) *
      diam (S.mesh.T i).refCell ≤ K)
    (j : Fin (d+1)) (hj : j ∈ marked S.mesh (wall P a) i) :
    let π := project S.mesh (wall P a) i j
    let D := FixedChart.commonChartBound P.realization
    MapsTo π (S.mesh.T i).refCell (contact P S a i) ∧
    (∀ x y, dist (π x) (π y) ≤ K * dist x y) ∧
    ∀ x y, dist (A (π x)) (A (π y)) ≤ D*(D*K) * dist x y := by
  let π := project S.mesh (wall P a) i j
  let D := FixedChart.commonChartBound P.realization
  have hD : 0 < D := FixedChart.commonChartBound_pos P.realization
  have hp : MapsTo π (S.mesh.T i).refCell (contact P S a i) := by
    rw [wall_contact]
    exact into_marked S.mesh (wall P a) i hj
  have hπ (x y : E d) : dist (π x) (π y) ≤ K * dist x y := by
    let b := fun c => if c ∈ marked S.mesh (wall P a) i then S.mesh.vertices i c
                        else S.mesh.vertices i j
    have ht (c : Fin (d+1)) :
        dist (b c) (S.mesh.vertices i j) ≤ 1 * diam (S.mesh.T i).refCell := by
      rw [one_mul]
      refine dist_le_diam_of_mem (S.mesh.T i).boundedRef ?_ (reference_vertex_mem S.mesh i j)
      unfold b
      split <;> exact reference_vertex_mem S.mesh i _
    simpa only [mul_one] using! nodal_dist S.mesh i hs zero_le_one b (S.mesh.vertices i j) ht x y
  have hAπ (x y : E d) : dist (A (π x)) (A (π y)) ≤ D*(D*K) * dist x y := by
    refine extend_affine S.mesh i (A.comp π) (by positivity : 0 ≤ D*(D*K)) ?_ x y
    intro z hz w hw
    have hz' := hp hz
    have hw' := hp hw
    have hu := (FixedChart.common_biLipschitz P.realization (P.cell a)).2 _
      (FixedChart.referenceFace_subset _ _ _ (hA hz')) _
      (FixedChart.referenceFace_subset _ _ _ (hA hw'))
    have hmap {u : E d} (hu : u ∈ contact P S a i) :
        (P.realization.mesh.T (P.cell a)).forward (A u) = (S.mesh.T i).forward u :=
      ((P.extension a).agrees (hA hu)).symm.trans (he hu)
    have hm := (div_le_iff₀ hD).mp hu.1
    rw [hmap hz',hmap hw'] at hm
    have ht : dist ((S.mesh.T i).forward (π z)) ((S.mesh.T i).forward (π w)) ≤
        D * (K * dist z w) := ((S.common_biLipschitz i).2 _ hz'.1 _ hw'.1).2.trans
      (mul_le_mul_of_nonneg_left (hπ z w) hD.le)
    exact hm.trans ((mul_le_mul_of_nonneg_right ht hD.le).trans_eq (by ring))
  exact ⟨hp,hπ,hAπ⟩

set_option maxHeartbeats 3000000 in
private theorem one_weight (a : Fin P.count) (i : Fin S.mesh.n)
    (A : E d →ᵃ[ℝ] E d)
    (hA : MapsTo A (contact P S a i) (P.realization.mesh.referenceFace (P.cell a) (P.face a)))
    (he : EqOn ((P.extension a).map ∘ A) (S.mesh.T i).forward (contact P S a i))
    (hk : 0 ≤ K) (hs : WeightBound S.mesh i K) (ha : 0 < α) (ha' : α ≤ 1)
    (hH : 0 ≤ H) (ho : Osc (P.realization.mesh.referenceFace (P.cell a) (P.face a))
      α H (P.extension a).map)
    {B : ℝ} (hb : 0 ≤ B) {L : E d → E d} (hL : Osc (S.mesh.T i).refCell α B L)
    (hv : ∀ j, L (S.mesh.vertices i j) = (S.mesh.T i).forward (S.mesh.vertices i j))
    (j : Fin (d+1)) (hj : j ∈ marked S.mesh (wall P a) i) :
    Osc (S.mesh.T i).refCell α (termCost K (FixedChart.commonChartBound P.realization) α B H)
      (fun x => (referenceBasis S.mesh i).coord j x •
        (L (project S.mesh (wall P a) i j x) -
          (P.extension a).map (A (project S.mesh (wall P a) i j x)))) := by
  let π := project S.mesh (wall P a) i j
  let D := FixedChart.commonChartBound P.realization
  have hD : 0 < D := FixedChart.commonChartBound_pos P.realization
  obtain ⟨hp,hπ,hAπ⟩ := projected_contact_metric P S a i A hA he hk hs j hj
  let r := fun x => L (π x) - (P.extension a).map (A (π x))
  have hr : Osc (S.mesh.T i).refCell α (residueCost K D α B H) r :=
    (hL.pull ha.le hb hk π (fun _ hx => (hp hx).1) hπ).sub
      (ho.pull ha.le hH (by positivity : 0 ≤ D*(D*K)) (A.comp π) (hA.comp hp) hAπ)
  have hz (c : Fin (d+1)) : r (S.mesh.vertices i c) = 0 := by
    have hc : (P.extension a).map (A (π (S.mesh.vertices i c))) =
        (S.mesh.T i).forward (π (S.mesh.vertices i c)) :=
      he (hp (reference_vertex_mem S.mesh i c))
    unfold r
    rw [hc]
    unfold π
    rw [project_vertex]
    split <;> rw [hv,sub_self]
  have hC : 0 ≤ residueCost K D α B H := by unfold residueCost; positivity
  refine hr.weighted ha ha' (mul_nonneg hk hC)
    (FixedHost.referenceOpen_closure S.mesh i).symm.subset (S.mesh.T i).boundedRef
    (zero_vertex_lip S.mesh i hk hs ha.le hC hr hz) ((referenceBasis S.mesh i).coord j) ?_ ?_
  · intro x hx
    let b := referenceBasis S.mesh i
    have hx' : x ∈ convexHull ℝ (range b) := (referenceBasis_hull S.mesh i).symm.subset hx
    rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg b hx' j)]
    change b.coord j x ≤ 1
    rw [← b.sum_coord_apply_eq_one x]
    exact Finset.single_le_sum (fun c _ => coord_nonneg b hx' c) (Finset.mem_univ j)
  · change ‖coordDerivative (referenceBasis S.mesh i) j‖ * diam (S.mesh.T i).refCell ≤ K
    refine le_trans ?_ (show (∑ a, ‖coordDerivative (referenceBasis S.mesh i) a‖) *
      diam (S.mesh.T i).refCell ≤ K from hs)
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) diam_nonneg

set_option maxHeartbeats 3500000 in
theorem project_osc (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ h α H : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ)
    (hh : 0 < h) (hm : S.mesh.maxDiameter ≤ h) (small : P.rate κ h ≤ 1/2)
    (hq : 1 ≤ q) (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H)
    (ho : ∀ a, Osc (P.realization.mesh.referenceFace (P.cell a) (P.face a))
      α H (P.extension a).map) :
    ∃ X : ProjectionAt P S (P.rate κ h), ∀ i,
      Osc (S.mesh.T i).refCell α (projectionOscCost P κ α H) (X.g i) := by
  let D := FixedChart.commonChartBound P.realization
  let K := ((d+1:ℕ):ℝ)*κ
  have hD : 0 < D := FixedChart.commonChartBound_pos P.realization
  have hK : 0 ≤ K := by unfold K; positivity
  let b := iterateCost d K D α H
  let B (n : ℕ) (i : Fin S.mesh.n) (L : E d → E d) :=
    Regular P S i L ∧ Osc (S.mesh.T i).refCell α (b n) L
  have base (i : Fin S.mesh.n) : B 0 i (Prism.referenceSecant S.mesh i) :=
    ⟨regular_base P S i,Osc.affine _ α (Prism.referenceSecant S.mesh i)⟩
  have step : AdvancesIndexed P S B := by
    intro n a i e L hL hv h
    obtain ⟨g,hg,hg'⟩ := regular_step P S a i e L hL.1 h
    refine ⟨g,⟨hg,?_⟩,hg'⟩
    obtain ⟨_,A,hA,he⟩ := raw_contact P S a i
    have hw : WeightBound S.mesh i K := by
      have hir := (hs i).1
      have hshape := (hs i).2
      unfold WeightBound
      rw [← referenceBasis_hull S.mesh i] at hir hshape ⊢
      simpa only [Fintype.card_fin,K] using
        sum_coordDerivative_mul_diam_le_of_shape (referenceBasis S.mesh i) hir hshape
    have hz (j : Fin (d+1)) : L (S.mesh.vertices i j) =
        (S.mesh.T i).forward (S.mesh.vertices i j) := by
      rw [h _ (reference_vertex_mem S.mesh i j),hv i j,add_zero]
    have hb : 0 ≤ b n := iterate_nonneg d hK hD.le α hH n
    let U := wall P a
    let F := marked S.mesh U i
    let π := project S.mesh U i
    let r (j : Fin (d+1)) (x : E d) :=
      (referenceBasis S.mesh i).coord j x • (L (π j x) - (P.extension a).map (A (π j x)))
    have hr (j : Fin (d+1)) (hj : j ∈ F) :
        Osc (S.mesh.T i).refCell α (termCost K D α (b n) H) (r j) :=
      one_weight P S a i A hA he hK hw ha ha' hH (ho a) hb hL.2 hz j hj
    have hc : 0 ≤ termCost K D α (b n) H := by unfold termCost residueCost; positivity
    have hcard : (F.card:ℝ) ≤ ((d+1:ℕ):ℝ) := by
      exact_mod_cast (show F.card ≤ d+1 by simpa using Finset.card_le_univ F)
    have hu : Osc (S.mesh.T i).refCell α (b (n+1)) (fun x => L x - ∑ j ∈ F, r j x) :=
      (hL.2.sub (Osc.sum F r hr)).enlarge
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hc))
    refine hu.transfer (FixedHost.referenceOpen_closure S.mesh i).symm.subset
      (fun x hx => (hg.1 x hx).of_le (by exact_mod_cast hq)) ?_
    intro x hx
    have hsum : BoundaryProjection.correction S.mesh U e i x = ∑ j ∈ F, r j x := by
      rw [correction_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hp : π j x ∈ contact P S a i := by
        rw [wall_contact]
        exact into_marked S.mesh U i hj hx
      have he' : (P.extension a).map (A (π j x)) = (S.mesh.T i).forward (π j x) := he hp
      have ht : L (π j x) - (P.extension a).map (A (π j x)) = e i (π j x) := by
        rw [he',h _ hp.1,add_sub_cancel_left]
      exact congrArg (fun z : E d => (referenceBasis S.mesh i).coord j x • z) ht.symm
    change g x = L x - ∑ j ∈ F, r j x
    rw [hg' x hx,shift,hsum,h x hx]
    abel
  obtain ⟨X,hX⟩ := project_at_indexed P S B (fun _ _ _ h => h.1)
    base step reg hk hs hh hm small
  exact ⟨X,fun i => (hX i).2⟩

end RitzPk.Completion.Public.RegularPhysical
