import RitzPk.Completion.Public.FlowStrip
import RitzPk.Completion.Public.FlowWeights
import RitzPk.Completion.Public.FlowDerivative
import RitzPk.Completion.Public.FlowStepExtension

/-!
# Uniform ambient transport between two positive Lipschitz heights

On the proxy use the identity. On the upper strip rescale the actual
time variable in the flow, then extend the individual small motions.
The path is used only to construct a finite composition. Neither a
globally small final residual nor a tubular nearest-point projection
is needed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev Set Metric
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

/-- The two sets on which values are prescribed are disjoint. Outside
them the value is immaterial to the later Lipschitz extension. -/
def motion (h δ : E d → ℝ) (r : ℝ) (z : E d) : E d :=
  if hz : ∃ x ∈ P.strip h, P.flow x = z then
    P.flow (lowerPoint h δ r hz.choose)
  else z

namespace FibreData
variable {P} {h δ : E d → ℝ} {c L : ℝ} (V : P.FibreData h δ c L)

include V in
theorem fixed (r : ℝ) {y : E d} (hy : y ∈ (P.proxy : Set (E d))) :
    P.motion h δ r y = y := by
  unfold motion
  refine dif_neg ?_
  rintro ⟨x,hx,rfl⟩
  exact P.strip_outside x (V.cylinder hx) hy

include V in
theorem prescribed (r : ℝ) {x : E d × ℝ} (hx : x ∈ P.strip h) :
    P.motion h δ r (P.flow x) = P.flow (lowerPoint h δ r x) := by
  have hex : ∃ y ∈ P.strip h, P.flow y = P.flow x := ⟨x,hx,rfl⟩
  have heq : hex.choose = x :=
    P.strip_injective (V.cylinder hex.choose_spec.1) (V.cylinder hx) hex.choose_spec.2
  rw [motion,dif_pos hex,heq]

include V in
theorem image {r : ℝ} {u : E d → ℝ}
    (hu : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 < u p)
    (he : ∀ p ∈ frontier (P.proxy : Set (E d)), u p = h p-r*δ p) :
    P.motion h δ r '' P.subgraph h = P.subgraph u := by
  have hi : P.motion h δ r '' (P.proxy : Set (E d)) = (P.proxy : Set (E d)) := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      rwa [V.fixed r hy]
    · exact fun _ hy => ⟨_,hy,V.fixed r hy⟩
  rw [P.strip_eq h (fun _ hp => V.positive hp),P.strip_eq u hu,image_union,hi]
  apply congrArg (fun S : Set (E d) => (P.proxy : Set (E d)) ∪ S)
  change P.motion h δ r '' (P.flow '' P.strip h) = P.flow '' P.strip u
  rw [← V.onto hu he, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x hx
  exact V.prescribed r hx

include V in
theorem cost {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {x : E d × ℝ} (hx : x ∈ P.strip h) :
    dist (P.motion h δ r (P.flow x)) (P.flow x) ≤ P.metricConstant*(r*weight h δ x) := by
  obtain ⟨hw,hx',_⟩ := V.weight_bounds hx
  have ht := mul_nonneg hr hw
  have hs := (mul_le_of_le_one_left hw hr1).trans hx'
  have hm : lowerPoint h δ r x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper :=
    ⟨hx.1,sub_nonneg.mpr hs,(sub_le_self _ ht).trans (V.cylinder hx).2.2⟩
  rw [V.prescribed r hx]
  apply (P.metric _ (P.strip_subset_tube hm) _ (P.strip_subset_tube (V.cylinder hx))).2.trans
  apply mul_le_mul_of_nonneg_left _ P.metricConstant_pos.le
  rw [Prod.dist_eq]
  change max (dist x.1 x.1) (dist (x.2-r*weight h δ x) x.2) ≤ _
  rw [dist_self, Real.dist_eq,sub_right_comm, sub_self,zero_sub,abs_neg,abs_of_nonneg ht]
  exact max_le ht le_rfl

end FibreData

/-- The constant of the small-motion lemma is uniform in the two
heights, the deficit size, and the time partition. -/
theorem motion_bound (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h δ : E d → ℝ) (c r : ℝ),
      P.FibreData h δ c L → 0 ≤ c → 0 ≤ r → r ≤ 1 →
      (∀ x ∈ P.subgraph h, dist (P.motion h δ r x) x ≤ K*c) ∧
      (∀ x ∈ P.subgraph h, ∀ y ∈ P.subgraph h,
        dist (P.motion h δ r x-x) (P.motion h δ r y-y) ≤ K*r*dist x y) := by
  obtain ⟨A,hA,hderiv⟩ := P.cylinder_increment
  let B := P.metricConstant
  have hb : 0 < B := P.metricConstant_pos
  let U := P.upper
  let T := P.weightCost L
  have hu : 0 < U := P.lower_pos.trans_le P.lower_upper
  have ht : 0 ≤ T := P.weightCost_nonneg hL
  let K := max B (max (B*B) (A*(U+T)*B))
  have hk : B ≤ K := le_max_left _ _
  have hk₁ : B*B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₂ : A*(U+T)*B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := hb.trans_le hk
  refine ⟨K,hK,?_⟩
  intro h δ c r V hc hr hr1
  let F := P.motion h δ r
  have mixed (x : E d × ℝ) (hx : x ∈ P.strip h) (y : E d) (hy : y ∈ (P.proxy : Set (E d))) :
      dist (F (P.flow x)-P.flow x) (F y-y) ≤ K*r*dist (P.flow x) y := by
    have hw := (V.weight_bounds hx).2.1.trans (P.strip_separated x (V.cylinder hx) y hy)
    have he : F y = y := V.fixed r hy
    rw [he,sub_self,dist_zero_right,← dist_eq_norm]
    calc
      _ ≤ B*(r*weight h δ x) := V.cost hr hr1 hx
      _ ≤ B*(r*(B*dist (P.flow x) y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hr) hb.le
      _ = B*B*r*dist (P.flow x) y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁ hr) dist_nonneg
  have hd (x : E d × ℝ) (hx : x ∈ P.strip h) :
      0 ≤ r*weight h δ x ∧ r*weight h δ x ≤ x.2 := by
    obtain ⟨hw,hx',_⟩ := V.weight_bounds hx
    exact ⟨mul_nonneg hr hw,(mul_le_of_le_one_left hw hr1).trans hx'⟩
  rw [P.strip_eq h (fun _ hp => V.positive hp)]
  constructor
  · rintro z (hz | ⟨x,hx,rfl⟩)
    · rw [V.fixed r hz,dist_self]
      exact mul_nonneg hK.le hc
    · have hw := V.weight_bounds hx
      exact (V.cost hr hr1 hx).trans (mul_le_mul hk
        ((mul_le_of_le_one_left hw.1 hr1).trans hw.2.2) (hd x hx).1 hK.le)
  · rintro z (hz | ⟨x,hx,rfl⟩) w (hw | ⟨y,hy,rfl⟩)
    · rw [V.fixed r hz,V.fixed r hw,sub_self,sub_self,dist_self]
      exact mul_nonneg (mul_nonneg hK.le hr) dist_nonneg
    · rw [dist_comm,dist_comm z]
      exact mixed y hy z hz
    · exact mixed x hx w hw
    · rw [V.prescribed r hx,V.prescribed r hy]
      have hxy : dist x y ≤ dist (P.flow x) (P.flow y)*B :=
        (div_le_iff₀ hb).mp (P.metric _ (P.strip_subset_tube (V.cylinder hx))
          _ (P.strip_subset_tube (V.cylinder hy))).1
      have hweight : weight h δ x ≤ U := (V.weight_bounds hx).2.1.trans (V.cylinder hx).2.2
      have hdw : dist (r*weight h δ x) (r*weight h δ y) ≤ r*(T*dist x y) := by
        rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hr,← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (V.weight_lipschitz hL hx hy) hr
      unfold lowerPoint
      apply (hderiv x y (V.cylinder hx) (V.cylinder hy) (r*weight h δ x) (r*weight h δ y)
        (hd x hx).1 (hd x hx).2 (hd y hy).1 (hd y hy).2).trans
      calc
        _ ≤ A*(r*U*dist x y + r*(T*dist x y)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hweight hr) dist_nonneg) hdw) hA.le
        _ = A*(U+T)*r*dist x y := by ring
        _ ≤ A*(U+T)*r*(dist (P.flow x) (P.flow y)*B) :=
          mul_le_mul_of_nonneg_left hxy (by positivity)
        _ = A*(U+T)*B*r*dist (P.flow x) (P.flow y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₂ hr) dist_nonneg

/-- The final ambient map can have a large Lipschitz residual. Only the
displacement goes to zero with the prescribed uniform height error. -/
theorem vertical_ambient (hd : 0 < d) (L : ℝ≥0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : E d → ℝ) (c : ℝ), 0 ≤ c → c ≤ P.lower/2 →
      LipschitzOnWith L u (frontier (P.proxy : Set (E d))) →
      (∀ x ∈ frontier (P.proxy : Set (E d)), 0 ≤ P.height x-u x ∧ P.height x-u x ≤ c) →
      ∃ W : E d ≃ₜ E d, W '' (Ω : Set (E d)) = P.subgraph u ∧
        (∀ x, dist (W x) x ≤ M*c) ∧
        (∀ x y, dist (W x) (W y) ≤ M*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ M*dist x y) := by
  let B := (P.heightLip : ℝ)
  let D := B+(L:ℝ)
  have hb : 0 ≤ B := P.heightLip.coe_nonneg
  have hD : 0 ≤ D := add_nonneg hb L.coe_nonneg
  obtain ⟨K,hK,hbound⟩ := P.motion_bound (B+D) (add_nonneg hb hD)
  obtain ⟨M,hM,hchain⟩ := P.chain_height_move hd K hK
  refine ⟨M,hM,?_⟩
  intro u c hc hc' hu hg
  let δ := fun p => P.height p-u p
  let v := fun (s : ℝ) p => P.height p-s*δ p
  have hδ (x) (hx : x ∈ frontier (P.proxy : Set (E d))) (y)
      (hy : y ∈ frontier (P.proxy : Set (E d))) : |δ x-δ y| ≤ D*dist x y := by
    have h₁ := P.heightLipschitz.dist_le_mul x hx y hy
    have h₂ := hu.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h₁ h₂
    rw [show δ x-δ y = (P.height x-P.height y)-(u x-u y) by unfold δ; ring]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (add_mul _ _ _).symm)
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : P.FibreData (v s) δ c (B+D) := by
    refine ⟨hc',?_,hg,?_,?_⟩
    · intro x hx
      have hn : 0 ≤ δ x := (hg x hx).1
      have hle := (mul_le_of_le_one_left hn hs.2).trans ((hg x hx).2.trans hc')
      unfold v
      exact ⟨by linarith only [hle,(P.heightRange x hx).1],
        (sub_le_self _ (mul_nonneg hs.1 hn)).trans (P.heightRange x hx).2⟩
    · intro x hx y hy
      have h := P.heightLipschitz.dist_le_mul x hx y hy
      rw [Real.dist_eq] at h
      rw [show v s x-v s y = (P.height x-P.height y)-s*(δ x-δ y) by unfold v; ring,add_mul]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg hs.1]
      exact add_le_add h ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hδ x hx y hy))
    · intro x hx y hy
      exact (hδ x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hb) dist_nonneg)
  have start : P.subgraph (v 0) = (Ω : Set (E d)) := by
    rw [show v 0 = P.height by funext p; simp [v]]
    exact P.domain_eq.symm
  have finish : v 1 = u := by funext p; simp [v,δ]
  rw [← start,← finish]
  apply hchain c hc v
  intro s hs t ht
  have hs' := hv s hs
  have ht' := hv t ⟨hs.1.trans ht.1,ht.2⟩
  refine ⟨P.motion (v s) δ (t-s),hs'.image (r := t-s) (u := v t)
      (fun _ hp => ht'.positive hp) ?_,
    hbound _ _ c (t-s) hs' hc (sub_nonneg.mpr ht.1) (by linarith [hs.1,ht.2])⟩
  intro p _
  unfold v
  ring

end RitzPk.Completion.Public.FixedFlowHeight
