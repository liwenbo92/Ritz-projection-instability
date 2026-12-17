import V09Audit.NormalCorner
import V09Audit.NormalResidual

/-! Complete residual space for the ten retained cells. Only the two
prescribed traces are homogenized. Interior polynomial matching, radial
compatibility and the full receiver boundary range are retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

namespace RitzPk.Completion.Planar.Material
open RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

private def compatible (k : ℕ) (alpha : ℝ) (p : Parameters) : Submodule ℝ (TenControl k) where
  carrier := {u | SameOwner u ∧ Radial u ∧
    receiverSides k u ∈ LinearMap.range (receiverExteriorTrace k alpha p)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro u v hu hv
    refine ⟨?_,?_,?_⟩
    · intro e i j h
      change (u e).2.val i + (v e).2.val i = (u e).2.val j + (v e).2.val j
      rw [hu.1 e i j h,hv.1 e i j h]
    · intro j hj r hr
      exact congrArg₂ (· + ·) (hu.2.1 j hj r hr) (hv.2.1 j hj r hr)
    · rw [map_add]
      exact Submodule.add_mem _ hu.2.2 hv.2.2
  smul_mem' := by
    intro c u hu
    refine ⟨?_,?_,?_⟩
    · intro e i j h
      exact congrArg (c • ·) (hu.1 e i j h)
    · intro j hj r hr
      exact congrArg (c * ·) (hu.2.1 j hj r hr)
    · rw [map_smul]
      exact Submodule.smul_mem _ c hu.2.2

def admissible (k : ℕ) (alpha : ℝ) (p : Parameters) : Submodule ℝ (TenControl k) where
  carrier := {u | Residual u ∧ SameOwner u ∧ Radial u ∧
    receiverSides k u ∈ LinearMap.range (receiverExteriorTrace k alpha p)}
  zero_mem' := ⟨fun _ => ⟨rfl, (normalTop k).map_zero⟩, (compatible k alpha p).zero_mem⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨fun e => ⟨?_,?_⟩, (compatible k alpha p).add_mem hu.2 hv.2⟩
    · change (u e).1 + (v e).1 = 0
      rw [(hu.1 e).1,(hv.1 e).1,add_zero]
    · change normalTop k ((u e).2 + (v e).2) = 0
      rw [map_add,show normalTop k (u e).2 = 0 from (hu.1 e).2,
        show normalTop k (v e).2 = 0 from (hv.1 e).2,add_zero]
  smul_mem' := by
    intro c u hu
    refine ⟨fun e => ⟨?_,?_⟩, (compatible k alpha p).smul_mem c hu.2⟩
    · change c • (u e).1 = 0
      rw [(hu.1 e).1,smul_zero]
    · change normalTop k (c • (u e).2) = 0
      rw [map_smul,show normalTop k (u e).2 = 0 from (hu.1 e).2,smul_zero]

private theorem lift_range {X Y Z : Type*}
    [AddCommMonoid X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (T : Y →ₗ[ℝ] Z) (D : X →ₗ[ℝ] Z)
    (h : ∀ x, D x ∈ LinearMap.range T) :
    ∃ L : X →ₗ[ℝ] Y, ∀ x, T (L x) = D x := by
  let B := D.codRestrict (LinearMap.range T) h
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  refine ⟨g.comp B,fun r => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (B r))

private theorem exists_liftSides (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ∃ L : admissible k alpha p →ₗ[ℝ] ReceiverFields k alpha p, ∀ r : admissible k alpha p,
      receiverExteriorTrace k alpha p (L r) = receiverSides k r.val := by
  exact lift_range (X := ↥(admissible k alpha p)) (Y := ↥(ReceiverFields k alpha p))
    (Z := ReceiverExterior k) (receiverExteriorTrace k alpha p)
    ((receiverSides k).comp (admissible k alpha p).subtype) (fun r : admissible k alpha p => r.property.2.2.2)

/-- A linear choice of matched receiver representatives. The projection
depends only on their exterior traces. -/
def liftSides (k : ℕ) (alpha : ℝ) (p : Parameters) :
    admissible k alpha p →ₗ[ℝ] ReceiverFields k alpha p :=
  (exists_liftSides k alpha p).choose

theorem liftSides_trace (r : admissible k alpha p) :
    receiverExteriorTrace k alpha p (liftSides k alpha p r) = receiverSides k r.val :=
  (exists_liftSides k alpha p).choose_spec r

private theorem cancel_scalar {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : X) :
    x + (-1:ℝ) • x = 0 := by
  calc
    _ = (1:ℝ) • x + (-1:ℝ) • x := by rw [one_smul]
    _ = _ := by rw [← add_smul,add_neg_cancel,zero_smul]

private theorem shift_scalar {X : Type*} [AddCommMonoid X] [Module ℝ X] (x y : X) :
    x = y + (x + (-1:ℝ) • y) := by rw [add_left_comm,cancel_scalar,add_zero]

theorem admissible_iff (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (u : TenControl k) :
    ((∀ e, (u e).1 = literalCollarTrace hk x e) ∧
      (∀ e, (sourceRefinedRecovered (u e).2).top = linePolynomialOf (velocityLiteralEdge hk v c e)) ∧
      SameOwner u ∧ Radial u ∧ receiverSides k u ∈ LinearMap.range (receiverExteriorTrace k alpha p)) ↔
    ∃ r : admissible k alpha p, u = (fun e => normalLift hk alpha p e (x,v,c)) + r.val := by
  let z : TenControl k := fun e => normalLift hk alpha p e (x,v,c)
  have hz : z ∈ compatible k alpha p :=
    ⟨normalLift_sameOwner hk p (x,v,c), normalLift_radial hk p (x,v,c),
      cornerLift hk hsg (x,v,c),(normalLift_receiverSides hk hsg (x,v,c)).symm⟩
  have hx (e) : (z e).1 = literalCollarTrace hk x e := normalLift_root hk p e x v c
  have hv (e) : normalTop k (z e).2 = linePolynomialOf (velocityLiteralEdge hk v c e) :=
    normalLift_top hk p e x v c
  constructor
  · rintro ⟨ha,hb,hu⟩
    change u ∈ compatible k alpha p at hu
    have hcompat : u+(-1:ℝ) • z ∈ compatible k alpha p :=
      (compatible k alpha p).add_mem hu ((compatible k alpha p).smul_mem _ hz)
    have hr : u+(-1:ℝ) • z ∈ admissible k alpha p := by
      refine ⟨fun e => ⟨?_,?_⟩,hcompat⟩
      · change (u e).1 + (-1:ℝ) • (z e).1 = 0
        rw [ha,hx,cancel_scalar]
      · change normalTop k ((u e).2 + (-1:ℝ) • (z e).2) = 0
        rw [map_add,map_smul,hv,show normalTop k (u e).2 = _ from hb e,cancel_scalar]
    exact ⟨⟨_,hr⟩,shift_scalar u z⟩
  · rintro ⟨r,rfl⟩
    refine ⟨fun e => ?_,fun e => ?_,(compatible k alpha p).add_mem hz r.property.2⟩
    · change (z e).1 + (r.val e).1 = _
      rw [hx,(r.property.1 e).1,add_zero]
    · change normalTop k ((z e).2 + (r.val e).2) = _
      rw [map_add,hv,show normalTop k (r.val e).2 = 0 from (r.property.1 e).2,add_zero]

end RitzPk.Completion.Planar.Material
