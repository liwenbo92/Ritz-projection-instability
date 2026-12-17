import RitzPk.FlowV9Flat
import RitzPk.PresentationSubordinate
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
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {q N : ℕ} {D : Data Ω q N}

structure Weld (X : Base Ω) (D : Data Ω q N) (Y : (projected X D).Flattening) where
  T : E d ≃ₜ E d
  lip : LipschitzWith (1+1/2 : ℝ≥0) T
  inv : LipschitzWith 2 T.symm
  value : ∀ x, T x = x + spread X (fun y => Y.F.symm y - y) x
  small : ∀ x y, dist (T x-x) (T y-y) ≤ 1/2 * dist x y
  polySmall : ∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ 1/2 * dist x y

namespace Weld
variable {Y : (projected X D).Flattening}
variable (J : Weld X D Y)

def full (H : Height X K) := H.home.trans J.T

theorem prism (H : Height X K) {p : E d} (hp : X.B.g p = 0) {s : ℝ} (hs : |s| ≤ X.B.T) :
    J.full H (X.A.ray p s) = X.A.ray p (H.v p s) +
      X.W.ζ (-s) • (Y.F.symm (cut X.B p) - cut X.B p) := by
  change J.T (H.lift _) = _
  rw [H.on_ray hp hs,J.value,formula_on X _ hp (H.stays hp hs),formula,invariant_neg X (Z := H) hp]

theorem inner_trace {p : E d} (hp : X.B.g p = 0) :
    J.T (cut X.B p) = Y.F.symm (cut X.B p) := by
  rw [J.value,cut_apply,formula_on X _ hp (halfTime X.B),formula,neg_neg,X.W.zeta,one_smul,
    cut_apply,add_sub_cancel]

theorem core_image : J.T '' (innerDomain X.B : Set (E d)) = (Y.D : Set (E d)) := by
  apply same_boundary_image (innerDomain X.B).isOpen J.T Y.F.symm J.small J.polySmall
  change EqOn _ _ (frontier (cut X.B '' (X.B.proxy : Set (E d))))
  rw [← Homeomorph.image_frontier]
  rintro _ ⟨p,hp,rfl⟩
  exact J.inner_trace ((X.B.proxy_edge _).mp hp)

theorem fixed_graph (H : Height X K) :
    EqOn J.T id (frontier (H.home '' (X.B.proxy : Set (E d)))) := by
  rw [H.graph]
  rintro _ ⟨p,hp,rfl⟩
  have hf := J.prism H hp (show |(0:ℝ)| ≤ X.B.T by rw [abs_zero]; exact X.B.time_pos.le)
  have he : H.v p 0 = H.z p := by
    rw [Height.v,vertical,X.W.chi 0 (by rw [abs_zero]; linarith [X.B.time_pos]),one_mul,zero_add]
  have hz : X.W.ζ (-0) = 0 := by
    by_contra hn
    have hu := X.W.strip (subset_tsupport _ hn)
    rw [mem_ball,Real.dist_eq,abs_lt] at hu
    linarith [X.B.time_pos]
  rw [hz,zero_smul,add_zero,X.A.ray_zero,he,full,Homeomorph.trans_apply,H.at_zero hp] at hf
  exact hf

theorem domain (H : Height X K) :
    J.full H '' (X.B.proxy : Set (E d)) = H.home '' (X.B.proxy : Set (E d)) := by
  change (J.T ∘ H.home) '' _ = _
  rw [Set.image_comp]
  have h := same_boundary_image (H.home.isOpenMap _ X.B.proxy.isOpen) J.T (Homeomorph.refl _)
    J.small (by intro x y; simp) (J.fixed_graph H)
  exact h.trans (Set.image_id _)

theorem assembly (H : Height X K) :
    H.home '' (X.B.proxy : Set (E d)) = (Y.D : Set (E d)) ∪ J.full H '' shell X.B ∧
      Disjoint (Y.D : Set (E d)) (J.full H '' shell X.B) := by
  have he : J.full H '' (innerDomain X.B : Set (E d)) = (Y.D : Set (E d)) := by
    refine Eq.trans (Set.image_congr ?_) J.core_image
    intro x hx
    exact congrArg J.T (fixed_cut X H (subset_closure hx))
  rw [← he]
  constructor
  · rw [← Set.image_union,← (partition X.B).1,J.domain]
  · exact Set.disjoint_image_of_injective (J.full H).injective (partition X.B).2

end Weld

variable {Y : (projected X D).Flattening}
theorem weld_small {δ : ℝ} (hd : 0 ≤ δ) (ha : δ ≤ 1/2) (hb : δ * price X ≤ 1/2)
    (he : ∀ x, dist (Y.F.symm x) x ≤ δ)
    (hl : ∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ δ * dist x y) : Nonempty (Weld X D Y) := by
  have h := cheap X (fun y => Y.F.symm y-y) hd hb
    (fun x => by rw [← dist_eq_norm]; exact he x) hl
  obtain ⟨T,hT,h1,h2⟩ := Collar.exists_halfLipschitz_ambientHomeomorph h
  refine ⟨⟨T,h1,h2,hT,?_,fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right ha dist_nonneg)⟩⟩
  intro x y
  rw [hT,hT,add_sub_cancel_left,add_sub_cancel_left]
  simpa using h.dist_le_mul x y

theorem Weld.bounds (J : Weld X D Y) (H : Height X K) :
    LipschitzWith ((1+1/2)*Height.bound X K) (J.full H) ∧
    LipschitzWith (Height.bound X K*2) (J.full H).symm :=
  ⟨J.lip.comp (show LipschitzWith (Height.bound X K) H.home from
    LipschitzWith.of_dist_le_mul fun x y => (H.both x y).1),
    (show LipschitzWith (Height.bound X K) H.home.symm from H.reverse).comp J.inv⟩

end RitzPk.FitV9.Tube
end
