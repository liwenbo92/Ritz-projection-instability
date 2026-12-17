import RitzPk.TubeV9Join
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A) [NeZero d]

open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {U : FixedRealization (innerDomain X.B)} {Y : Stage U 1}

theorem join_small {δ : ℝ} (hd : 0 ≤ δ) (ha : δ ≤ 1/2) (hb : δ * price X ≤ 1/2)
    (he : ∀ x, dist (Y.home x) x ≤ δ)
    (hl : ∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ δ * dist x y) : Nonempty (Join X Y) := by
  have h := cheap X (fun y => Y.home y-y) hd hb
    (fun x => by rw [← dist_eq_norm]; exact he x) hl
  obtain ⟨T,hT,h1,h2⟩ := Collar.exists_halfLipschitz_ambientHomeomorph h
  refine ⟨⟨T,h1,h2,hT,?_,fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right ha dist_nonneg)⟩⟩
  intro x y
  rw [hT,hT,add_sub_cancel_left,add_sub_cancel_left]
  simpa using h.dist_le_mul x y

theorem Join.bounds (J : Join X Y) (H : Height X K) :
    LipschitzWith ((1+1/2)*Height.bound X K) (J.full H) ∧
    LipschitzWith (Height.bound X K*2) (J.full H).symm :=
  ⟨J.lip.comp (show LipschitzWith (Height.bound X K) H.home from
    LipschitzWith.of_dist_le_mul fun x y => (H.both x y).1),
    (show LipschitzWith (Height.bound X K) H.home.symm from H.reverse).comp J.inv⟩

variable {n : ℕ} {D : TopologicalSpace.Opens (E (n+1))}

theorem fine_join (X : Base D) {O : TopologicalSpace.Opens (E (n+1))}
    (R : Row (innerDomain X.B) O 1) :
    ∀ᶠ i in atTop, Nonempty (Join X (R.Y i)) := by
  let δ := min ((1:ℝ)/2) (1/2 / price X)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (by norm_num) (price_pos X))
  filter_upwards [(R.vanish (1+1) (by decide)).eventually (gt_mem_nhds hd),
    (R.vanish 1 (by decide)).eventually (gt_mem_nhds hd)] with i hu hv
  exact join_small hd.le (min_le_left _ _) ((le_div_iff₀ (price_pos X)).mp (min_le_right _ _))
    (fun x => ((R.controlled i).value x).trans hu.le)
    (fun x y => ((R.controlled i).secant x y).trans (mul_le_mul_of_nonneg_right hv.le dist_nonneg))

theorem appendix_F1 (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i)),
      let Y := R.Y i
      Y.mesh.PolynomialGeometryOn 1 ∧ Y.mesh.FaceToFace ∧ Y.mesh.CompatibleMaps ∧
      Y.mesh.BoundaryFitted ∧
      J.full (actual X) '' (X.B.proxy : Set (E (n+1))) = (D : Set (E (n+1))) ∧
      (D : Set (E (n+1))) = (Y.domain : Set (E (n+1))) ∪ J.full (actual X) '' shell X.B ∧
      Disjoint (Y.domain : Set (E (n+1))) (J.full (actual X) '' shell X.B) ∧
      ∀ K : ℝ≥0, ∀ H : Height X K,
        LipschitzWith ((1+1/2)*Height.bound X K) (J.full H) ∧
        LipschitzWith (Height.bound X K*2) (J.full H).symm ∧
        (∀ p, X.B.g p = 0 → J.full H p = X.A.ray p (H.z p)) ∧
        J.full H '' (innerDomain X.B : Set (E (n+1))) = (Y.domain : Set (E (n+1))) := by
  obtain ⟨X⟩ := small_chart (by omega) hb hn hl
  obtain ⟨O,⟨R⟩⟩ := approximants hd hb hn X.B
  obtain ⟨i,⟨J⟩⟩ := (fine_join X R).exists
  obtain ⟨h1,h2,h3⟩ := (R.Y i).conforms
  have ha := J.assembly (actual X)
  rw [actual_image] at ha
  refine ⟨X,O,R,i,J,(R.Y i).polynomial,h1,h2,h3,
    (J.domain _).trans (actual_image X),ha.1,ha.2,?_⟩
  intro K H
  refine ⟨(J.bounds H).1,(J.bounds H).2,?_,?_⟩
  · intro p hp
    rw [Join.full,Homeomorph.trans_apply,H.at_zero hp]
    apply J.fixed_graph H
    rw [H.graph]
    exact ⟨p,hp,rfl⟩
  · refine Eq.trans (Set.image_congr ?_) J.core_image
    intro x hx
    exact congrArg J.T (fixed_cut X H (subset_closure hx))
end RitzPk.FitV9.Tube
end
