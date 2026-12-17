import RitzPk.Completion.Public.LipschitzR64Frame

/-!
# Scalar tests for the unflattened outer collar

The following facts are local to the profile, before the assembly of
a finite mapped mesh. The time argument of the flow is scalar and is
not assumed differentiable at a seam.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry Set Metric
open scoped Classical Topology NNReal

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {Q : SurfaceP1Hierarchy P.proxy} {C K : ℝ}

local notation "Δ" => orderedUnitSimplex (Equiv.refl (Fin d))
local notation "I₀" => Icc (0:ℝ) 1

/-- The first argument is the physical proxy point. Decreasing depth
runs outwards. No derivative across a crease is part of the test. -/
structure Profile (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) where
  time : E d → ℝ → ℝ
  zero : ∀ p ∈ frontier (P.proxy : Set (E d)), time p 0 = P.height p
  dyadic : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ n,
    time p (heightScale n) = P.annularHeight Q (m+n) p
  order : ∀ p ∈ frontier (P.proxy : Set (E d)), AntitoneOn (time p) I₀

namespace Profile
variable (V : Profile P Q m)

def point (p : E d) (r : ℝ) : E d := P.flow (p,V.time p r)

theorem bounds (T : Tail P Q m C) {p : E d} (hp : p ∈ frontier (P.proxy : Set (E d)))
    {r : ℝ} (hr : r ∈ I₀) : V.time p r ∈ Icc (P.lower/2) P.upper := by
  obtain ⟨L,h⟩ := T.graph 0
  have hl := (h.range p hp).1
  rw [← V.dyadic p hp 0,show heightScale 0 = 1 by simp [heightScale]] at hl
  have hu := (P.heightRange p hp).2
  rw [← V.zero p hp] at hu
  exact ⟨hl.trans (V.order p hp hr ⟨zero_le_one,le_rfl⟩ hr.2),
    (V.order p hp ⟨le_rfl,zero_le_one⟩ hr hr.1).trans hu⟩

theorem tube (T : Tail P Q m C) {p : E d} (hp : p ∈ frontier (P.proxy : Set (E d)))
    {r : ℝ} (hr : r ∈ I₀) :
    (p,V.time p r) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper :=
  ⟨hp,(half_pos P.lower_pos).le.trans (V.bounds T hp hr).1,(V.bounds T hp hr).2⟩

theorem depth (T : Tail P Q m C)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin d)
    (p : (Fin d → ℝ) → E d) (f : E d → E d)
    (hp : MapsTo p Δ (frontier (P.proxy : Set (E d))))
    (he : ∀ x ∈ Δ, f (macroReferenceMap b x) = V.point (p x) (x j)) :
    Depth P Q m b f j := by
  have ht (n : ℕ) : heightScale n ∈ I₀ :=
    ⟨(heightScale_pos n).le,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩
  have hd (n : ℕ) : (2:ℝ)^n * heightScale n = 1 := by
    rw [heightScale,← mul_pow]
    norm_num
  constructor
  · intro x hx hz
    rw [he x hx,point,hz,V.zero _ (hp hx),P.boundary_eq]
    exact ⟨p x,hp hx,rfl⟩
  · intro n x hx h
    have hr := hx.1 j
    have hle : x j ≤ heightScale n :=
      le_of_mul_le_mul_left (h.trans_eq (hd n).symm) (by positivity)
    have hu := V.order _ (hp hx) hr (ht n) hle
    rw [V.dyadic _ (hp hx)] at hu
    obtain ⟨L,H⟩ := T.graph n
    rw [he x hx,point,domain,P.strip_eq _ H.pos]
    rintro (hprox | ⟨w,⟨hw,hs,hv⟩,hw'⟩)
    · exact P.strip_outside _ (V.tube T (hp hx) hr) hprox
    have hwx : w = (p x,V.time (p x) (x j)) := P.strip_injective
      ⟨hw,hs,hv.le.trans (H.range _ hw).2⟩ (V.tube T (hp hx) hr) hw'
    subst w
    exact hu.not_gt hv
  · intro n x hx h
    have hr := hx.1 j
    have hle : heightScale n ≤ x j :=
      le_of_mul_le_mul_left ((hd n).trans_le h) (by positivity)
    have hu := V.order _ (hp hx) (ht n) hr hle
    rw [V.dyadic _ (hp hx)] at hu
    obtain ⟨L,H⟩ := T.graph n
    rw [he x hx,point,domain,H.closure_eq]
    exact Or.inr ⟨(p x,V.time (p x) (x j)),⟨hp hx,(V.tube T (hp hx) hr).2.1,hu⟩,rfl⟩

private def slots (v : E d →ᵃ[ℝ] E d) (a : E d →ᵃ[ℝ] ℝ) :
    E d →ᵃ[ℝ] (E d × ℝ × ℝ) where
  toFun x := (v x,1,a x)
  linear := v.linear.prod ((0 : E d →ₗ[ℝ] ℝ).prod a.linear)
  map_vadd' x w := Prod.ext (v.map_vadd x w)
    (Prod.ext (by simp) (a.map_vadd x w))

/-- A fine proxy facet need not itself be an original atlas patch.
The inherited affine owner transports its angular coordinate. -/
theorem sloped (T : Tail P Q m C) (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1)))
    (hs : (Q.mesh m).physicalFace i s ⊆ frontier (P.proxy : Set (E d)))
    (S : Set (E d)) (hne : S.Nonempty) (f : E d → E d)
    (v : E d →ᵃ[ℝ] E d) (hv : MapsTo v S ((Q.mesh m).referenceFace i s))
    (r : E d → ℝ) (hr : MapsTo r S I₀)
    (a : E d →ᵃ[ℝ] ℝ)
    (ha : ∀ x ∈ S, V.time (((Q.mesh m).T i).forward (v x)) (r x) = a x)
    (he : ∀ x ∈ S, f x = V.point (((Q.mesh m).T i).forward (v x)) (r x)) :
    Sloped P Q f S := by
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨k,t,hs',A,hA,hg⟩ := Q.macro_owner m i s hs ⟨v x₀,hv hx₀⟩
  let z : Q.Flag := ⟨(k,t),hs'⟩
  refine ⟨z,slots (A.comp v) a,?_,fun _ _ => rfl,?_⟩
  · intro x hx
    have hp := hs ⟨v x,hv hx,rfl⟩
    have hb := V.bounds T hp (hr hx)
    rw [ha x hx] at hb
    exact ⟨hA (hv hx),⟨zero_le_one,le_rfl⟩,hb⟩
  intro x hx
  change P.atlasMap Q z (A (v x),1,a x) = f x
  have h : (Q.initial.mesh.T z.val.1).forward (A (v x)) =
      ((Q.mesh m).T i).forward (v x) := hg (hv hx)
  rw [P.atlas_eval Q z _ (hA (hv hx)),one_mul,h,he x hx,point,ha x hx]

/-- The gap between physical levels is comparable to H times the gap
between normalized depths. Lateral variation is in physical distance. -/
structure Rates (K : ℝ) : Prop where
  along : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ r ∈ I₀, ∀ s ∈ I₀,
    heightScale m * dist r s ≤ K * dist (V.time p r) (V.time p s) ∧
    dist (V.time p r) (V.time p s) ≤ K * (heightScale m * dist r s)
  across : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ q ∈ frontier (P.proxy : Set (E d)),
    ∀ r ∈ I₀, dist (V.time p r) (V.time q r) ≤ K * dist p q

def cost (P : FixedFlowHeight Ω) (K : ℝ) :=
  max 1 (K*(1+K)) * P.metricConstant + P.metricConstant * max 1 (K+K)

theorem cost_pos (P : FixedFlowHeight Ω) (K : ℝ) : 0 < cost P K :=
  add_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) P.metricConstant_pos)
    (mul_pos P.metricConstant_pos (zero_lt_one.trans_le (le_max_left _ _)))

/-- Cancellation in physical time is controlled by travelling laterally
at the second depth, then comparing on just one fibre. -/
theorem metric (T : Tail P Q m C) (hk : 0 < K) (H : V.Rates K)
    {p q : E d} (hp : p ∈ frontier (P.proxy : Set (E d)))
    (hq : q ∈ frontier (P.proxy : Set (E d))) {r s : ℝ} (hr : r ∈ I₀) (hs : s ∈ I₀) :
    let d₀ := max (dist p q) (heightScale m * dist r s)
    d₀ ≤ cost P K * dist (V.point p r) (V.point q s) ∧
      dist (V.point p r) (V.point q s) ≤ cost P K * d₀ := by
  let a := V.time p r
  let b := V.time q s
  let z := V.time p s
  let D := max (dist p q) (dist a b)
  let U := max (dist p q) (heightScale m * dist r s)
  have hd : 0 ≤ D := dist_nonneg.trans (le_max_left _ _)
  have hu : 0 ≤ U := dist_nonneg.trans (le_max_left _ _)
  have hw : dist z b ≤ K * dist p q := H.across p hp q hq s hs
  have ha : dist a z ≤ (K * (heightScale m * dist r s)) := (H.along p hp r hr s hs).2
  have h₁ : U ≤ max 1 (K*(1+K)) * D := by
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left hd (le_max_left _ _))
    have hx : dist a z ≤ (1+K)*D := by
      rw [add_mul,one_mul]
      have he : dist b z ≤ K * D := (dist_comm _ _).trans_le
        (hw.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le))
      exact (dist_triangle _ b _).trans (add_le_add (le_max_right _ _) he)
    apply (H.along p hp r hr s hs).1.trans
    exact (mul_le_mul_of_nonneg_left hx hk.le).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hd))
  have h₂ : D ≤ max 1 (K+K) * U := by
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left hu (le_max_left _ _))
    have hx : dist a b ≤ (K+K)*U := by
      rw [add_mul]
      exact (dist_triangle _ z _).trans (add_le_add
        (ha.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hk.le))
        (hw.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le)))
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)
  have h := P.metric _ (P.strip_subset_tube (V.tube T hp hr))
    _ (P.strip_subset_tube (V.tube T hq hs))
  rw [Prod.dist_eq] at h
  have hlow := (div_le_iff₀ P.metricConstant_pos).mp h.1
  rw [mul_comm _ P.metricConstant] at hlow
  have hm := P.metricConstant_pos
  have clo : max 1 (K*(1+K)) * P.metricConstant ≤ cost P K :=
    le_add_of_nonneg_right (mul_nonneg hm.le (zero_le_one.trans (le_max_left _ _)))
  have chi : P.metricConstant * max 1 (K+K) ≤ cost P K :=
    le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hm.le)
  constructor
  · apply h₁.trans
    apply (mul_le_mul_of_nonneg_left hlow (show 0 ≤ max 1 (K*(1+K)) by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right clo dist_nonneg
  · apply h.2.trans
    apply (mul_le_mul_of_nonneg_left h₂ hm.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right chi hu

/-- Transfer a product-simplex estimate to the whole physical collar
chart. The loss is independent of the depth and of the pivot. -/
theorem scaled (T : Tail P Q m C) (hk : 0 < K) (H : V.Rates K)
    {B : ℝ} (hb : 0 < B) (S : Set (E d)) (p : E d → E d) (r : E d → ℝ)
    (f : E d → E d) (hp : MapsTo p S (frontier (P.proxy : Set (E d))))
    (hr : MapsTo r S I₀) (he : ∀ x ∈ S, f x = V.point (p x) (r x))
    (hprod : ∀ x ∈ S, ∀ y ∈ S,
      let D := max (dist (p x) (p y)) (heightScale m * dist (r x) (r y))
      heightScale m * dist x y ≤ B * D ∧ D ≤ B * heightScale m * dist x y) :
    Scaled f S (heightScale m) (B * cost P K) := by
  intro x hx y hy
  rw [he x hx,he y hy]
  have hv := V.metric T hk H (hp hx) (hp hy) (hr hx) (hr hy)
  have hxy := hprod x hx y hy
  constructor
  · exact hxy.1.trans ((mul_le_mul_of_nonneg_left hv.1 hb.le).trans_eq (mul_assoc _ _ _).symm)
  exact hv.2.trans ((mul_le_mul_of_nonneg_left hxy.2 (cost_pos P K).le).trans_eq
    (by ring))

end Profile
end RitzPk.Completion.Public.Annular
