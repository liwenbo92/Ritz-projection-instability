import RitzPk.Completion.Public.RegularSmoothStep

/-!
For derivative orders strictly above the degree of the full polynomial
part of the correction, even the extra barycentric weight cannot rescue
any polynomial term. Only the two incoming orders and the same wall
orders remain. This case uses a lower diameter on marked cells.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open RegularPhysical PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open Set Metric
open scoped Classical BigOperators NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem AtOrder.above_sub {n r : ℕ} {S : Set (E d)} {B : ℝ} {u t : E d → E d}
    (hu : AtOrder r S B u) (ht : VectorPolynomial n t) (hr : n < r) :
    AtOrder r S B (fun x => u x - t x) := by
  cases r with
  | zero => omega
  | succ j =>
    have hp : VectorPolynomial j t := fun a => totalDegreeSpace_mono (by omega : n ≤ j) (ht a)
    have h (x : E d) : ContDiffAt ℝ (↑(j+1:ℕ)) t x :=
      (ht.smooth.of_le le_top).contDiffAt
    refine ⟨fun x hx => (hu.1 x hx).sub (h x),?_⟩
    intro x hx
    rw [jet_sub (hu.1 x hx) (h x),JetEstimate.gap,hp.next_zero x,sub_zero]
    exact hu.2 x hx

set_option maxHeartbeats 3800000 in
theorem smooth_high (P : ClosedFaces Ω 1) (hg : P.GlobalSmooth) (hd : 0 < d)
    {κ δ B D : ℝ} (hk : 0 < κ) (hδ : 0 < δ) {n r : ℕ} (hn : 2 ≤ n)
    (hr : n+1 < r) (hb : 0 < B) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ SmoothStep P κ n r B D C (Ici δ) (r-1) := by
  cases r with
  | zero => omega
  | succ q =>
    rw [Nat.succ_sub_one]
    let K := ((d+1:ℕ):ℝ) * κ
    let L := FixedChart.commonChartBound P.realization
    have hL : 0 < L := FixedChart.commonChartBound_pos _
    have hK : 0 < K := by unfold K; positivity
    obtain ⟨H,hH,hface⟩ := smooth_old P hg (q+1)
    obtain ⟨R,hR,hprev⟩ := smooth_old P hg q
    let A := K^(q+1)*B + (L*(L*K))^(q+1)*H
    let A' := K^q*D + (L*(L*K))^q*R
    have hA : 0 < A := by unfold A; positivity
    have hA' : 0 < A' := by unfold A'; positivity
    let C := A + ((q+1:ℕ):ℝ)*K*(A'/δ)
    have hC : 0 < C := by unfold C; positivity
    refine ⟨B+((d+1:ℕ):ℝ)*C,by positivity,?_⟩
    intro T hs a i e u v _ hsize hu hu' _ hv he hv'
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
    have hweight : (∑ j, ‖coordDerivative b j‖) * diam S ≤ K := by
      rw [← show affineBasisHull b = S from referenceBasis_hull M i]
      simpa only [Fintype.card_fin,K] using! sum_coordDerivative_mul_diam_le_of_shape b hs1 hs2
    let f := fun j x => u (π j x) - (P.extension a).map (J (π j x))
    have hf (j : Fin (d+1)) (hj : j ∈ F) : AtOrder (q+1) S A (f j) ∧
        AtOrder q S A' (f j) ∧ ∀ x ∈ S, f j x = e i (π j x) := by
      obtain ⟨hp,hπ,hJπ⟩ := projected_contact_metric P T a i J hJ hJe hK.le hweight j hj
      refine ⟨(hu.pull (π j) (fun _ hx => (hp hx).1) hK.le hπ).sub
        ((hface a).pull (J.comp (π j)) (hJ.comp hp) (by positivity : 0 ≤ L*(L*K)) hJπ),
        (hu'.pull (π j) (fun _ hx => (hp hx).1) hK.le hπ).sub
        ((hprev a).pull (J.comp (π j)) (hJ.comp hp) (by positivity : 0 ≤ L*(L*K)) hJπ),?_⟩
      intro x hx
      have hz : (P.extension a).map (J (π j x)) = (M.T i).forward (π j x) := hJe (hp hx)
      unfold f
      rw [hz,he _ (hp hx).1,add_sub_cancel_left]
    have ht : VectorPolynomial n t := degree_partial M U e n i
    let w := fun j x => b.coord j x • (f j x - t (π j x))
    have hw (j : Fin (d+1)) (hj : j ∈ F) : AtOrder (q+1) S C (w j) := by
      have hp : VectorPolynomial n (fun x => t (π j x)) :=
        fun l => totalDegree_comp_affine (ht l) (π j)
      have hi := (hf j hj).1.above_sub hp (by omega)
      have lo := (hf j hj).2.1.above_sub hp (by omega)
      have hl : ContDiff ℝ (↑(q+1:ℕ)) (fun z => b.coord j z) :=
        (FaceJet.affine_smooth _).of_le le_top
      refine ⟨fun x hx => hl.contDiffAt.smul (hi.1 x hx),?_⟩
      intro x hx
      have hc : ‖b.coord j x‖ ≤ 1 := by
        have hx' : x ∈ convexHull ℝ (range b) := (referenceBasis_hull M i).symm.subset hx
        rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg b hx' j)]
        change b.coord j x ≤ 1
        rw [← b.sum_coord_apply_eq_one x]
        exact Finset.single_le_sum (fun c _ => coord_nonneg b hx' c) (Finset.mem_univ j)
      have hgrad : ‖(b.coord j).linear.toContinuousLinearMap‖ * δ ≤ K :=
        (mul_le_mul_of_nonneg_left (show δ ≤ diam S from hsize) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun l _ => norm_nonneg (coordDerivative b l))
              (Finset.mem_univ j)) diam_nonneg).trans hweight)
      apply weight_bound (b.coord j) (hi.1 x hx) (div_nonneg hA'.le hδ.le) hc hgrad (hi.2 x hx)
      rw [div_mul_cancel₀ _ hδ.ne']
      exact lo.2 x hx
    have hh := (hu.above_sub ht (by omega)).sub (at_sum F w hw)
    have heq : EqOn v (fun x => u x - t x - ∑ j ∈ F, w j x) S := by
      intro x hx
      have hc : correction M U (e - partialLift M U e n) i x = ∑ j ∈ F, w j x := by
        rw [correction_sum]
        apply Finset.sum_congr rfl
        intro j hj
        unfold w
        rw [(hf j hj).2.2 x hx] <;> rfl
      dsimp only
      rw [hv' x hx,residual_shift,shift,he x hx]
      change (M.T i).forward x + (e i x - t x - correction M U (e - partialLift M U e n) i x) =
        (M.T i).forward x + e i x - t x - ∑ j ∈ F, w j x
      rw [hc]
      abel
    have hvq (x : E d) (_ : x ∈ S) : ContDiffAt ℝ (↑(q+1:ℕ)) v x :=
      ((hv.2 hg).of_le (WithTop.coe_le_coe.mpr (le_top : ((q+1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
    refine ⟨hvq,?_⟩
    intro x hx
    rw [closed_eq (FixedHost.referenceOpen_closure M i).symm.subset hvq hh.1 heq x hx]
    have hcard : (F.card : ℝ) ≤ ((d+1:ℕ):ℝ) := by
      exact_mod_cast (show F.card ≤ d+1 by simpa using Finset.card_le_univ F)
    exact (hh.2 x hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hC.le))

end RitzPk.Completion.Public.FilteredLift
