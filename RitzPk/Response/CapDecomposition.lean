import RitzPk.Response.QuadraticMinimization

noncomputable section
set_option autoImplicit false

namespace RitzPk.FibreCap

variable {H X : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ H]

variable (a : RealAction H) (R : H →ₗ[ℝ] X) (s : X →ₗ[ℝ] H)

def lift (hk : actionPositive (kernelAction a R)) : X →ₗ[ℝ] H :=
  finiteFibreLift a R s hk

def response (hk : actionPositive (kernelAction a R)) : RealAction X :=
  pullAction a (lift a R s hk)

@[simp] theorem response_apply (hk : actionPositive (kernelAction a R)) (x y : X) :
    response a R s hk x y = a (lift a R s hk x) (lift a R s hk y) := rfl

theorem lift_trace (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (x : X) :
    R (lift a R s hk x) = x :=
  finiteFibreLift_trace a R s hs hk x

theorem lift_orthogonal (hk : actionPositive (kernelAction a R))
    (x : X) (b : LinearMap.ker R) :
    a (lift a R s hk x) (b : H) = 0 :=
  finiteFibreLift_stationary a R s hk x b b.property

/-- The full zero-trace residual.  It includes every cap bubble; its
definition does not restrict an arbitrary competitor to minimizing fields. -/
def kernelPart (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) : H →ₗ[ℝ] LinearMap.ker R where
  toFun v := ⟨v-lift a R s hk (R v),by
    rw [LinearMap.mem_ker,map_sub,lift_trace a R s hs hk,sub_self]⟩
  map_add' u v := by
    apply Subtype.ext
    change (u+v)-lift a R s hk (R (u+v)) =
      (u-lift a R s hk (R u))+(v-lift a R s hk (R v))
    simp only [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    change r • v-lift a R s hk (R (r • v)) =
      r • (v-lift a R s hk (R v))
    simp only [map_smul,smul_sub]

@[simp] theorem kernelPart_val (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (v : H) :
    (kernelPart a R s hs hk v : H) = v-lift a R s hk (R v) := rfl

def assemble (hk : actionPositive (kernelAction a R)) :
    (X × LinearMap.ker R) →ₗ[ℝ] H where
  toFun p := lift a R s hk p.1+(p.2 : H)
  map_add' p q := by
    change lift a R s hk (p.1+q.1)+((p.2 : H)+(q.2 : H)) =
      (lift a R s hk p.1+(p.2 : H))+(lift a R s hk q.1+(q.2 : H))
    rw [map_add]
    abel
  map_smul' r p := by
    change lift a R s hk (r • p.1)+r • (p.2 : H) =
      r • (lift a R s hk p.1+(p.2 : H))
    rw [map_smul,smul_add]

@[simp] theorem assemble_apply (hk : actionPositive (kernelAction a R))
    (x : X) (b : LinearMap.ker R) :
    assemble a R s hk (x,b) = lift a R s hk x+(b : H) := rfl

theorem reconstruct (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (v : H) :
    lift a R s hk (R v)+(kernelPart a R s hs hk v : H) = v := by
  rw [kernelPart_val]
  abel

/-- Complete linear cap coordinates.  The inverse retains every kernel
variable, so this is a full-field equivalence rather than condensation. -/
def splitEquiv (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) : H ≃ₗ[ℝ] X × LinearMap.ker R where
  toFun v := (R v,kernelPart a R s hs hk v)
  invFun := assemble a R s hk
  left_inv v := reconstruct a R s hs hk v
  right_inv p := by
    apply Prod.ext
    · change R (lift a R s hk p.1+(p.2 : H)) = p.1
      rw [map_add,lift_trace a R s hs hk,p.2.property,add_zero]
    · apply Subtype.ext
      change (lift a R s hk p.1+(p.2 : H))-
        lift a R s hk (R (lift a R s hk p.1+(p.2 : H))) = (p.2 : H)
      rw [map_add,lift_trace a R s hs hk,p.2.property,add_zero]
      abel
  map_add' u v := by
    apply Prod.ext <;> exact map_add _ _ _
  map_smul' r v := by
    apply Prod.ext <;> exact map_smul _ _ _

@[simp] theorem splitEquiv_apply (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (v : H) :
    splitEquiv a R s hs hk v = (R v,kernelPart a R s hs hk v) := rfl

@[simp] theorem splitEquiv_symm_apply (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (x : X) (b : LinearMap.ker R) :
    (splitEquiv a R s hs hk).symm (x,b) = lift a R s hk x+(b : H) := rfl

@[simp] theorem kernelPart_lift (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (x : X) :
    kernelPart a R s hs hk (lift a R s hk x) = 0 := by
  apply Subtype.ext
  change lift a R s hk x-lift a R s hk (R (lift a R s hk x)) = 0
  rw [lift_trace a R s hs hk,sub_self]

@[simp] theorem kernelPart_kernel (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (b : LinearMap.ker R) :
    kernelPart a R s hs hk (b : H) = b := by
  apply Subtype.ext
  change (b : H)-lift a R s hk (R (b : H)) = (b : H)
  rw [b.property,map_zero,sub_zero]

theorem assemble_pairing (ha : actionSymmetric a)
    (hk : actionPositive (kernelAction a R)) (x y : X) (b c : LinearMap.ker R) :
    a (lift a R s hk x+(b : H)) (lift a R s hk y+(c : H)) =
      response a R s hk x y+kernelAction a R b c := by
  have hxc := lift_orthogonal a R s hk x c
  have hby : a (b : H) (lift a R s hk y) = 0 :=
    (ha _ _).trans (lift_orthogonal a R s hk y b)
  simp only [map_add,LinearMap.add_apply,hxc,hby,add_zero,zero_add] <;> rfl

/-- The complete physical mixed-energy identity once a is identified with
the actual cap energy.  The kernel term cannot be omitted for free fields. -/
theorem mixed_energy (ha : actionSymmetric a) (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (u v : H) :
    a u v = response a R s hk (R u) (R v)+
      kernelAction a R (kernelPart a R s hs hk u) (kernelPart a R s hs hk v) := by
  simpa only [reconstruct a R s hs hk] using
    assemble_pairing a R s ha hk (R u) (R v)
      (kernelPart a R s hs hk u) (kernelPart a R s hs hk v)

/-- Every full probe is legal here.  Condensation loses no pairing only
because the first argument is the produced minimizing cap lift. -/
theorem lift_pairing (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) (x : X) (v : H) :
    a (lift a R s hk x) v = response a R s hk x (R v) :=
  response_pairing a R (lift a R s hk) (lift_trace a R s hs hk)
    (fun y w hw => finiteFibreLift_stationary a R s hk y w hw) x v

theorem response_symm (ha : actionSymmetric a)
    (hk : actionPositive (kernelAction a R)) : actionSymmetric (response a R s hk) :=
  pullAction_symm a ha _

theorem response_psd (hp : actionPSD a)
    (hk : actionPositive (kernelAction a R)) : actionPSD (response a R s hk) :=
  pullAction_psd a hp _

theorem response_positive (hp : actionPositive a) (hs : ∀ x, R (s x) = x)
    (hk : actionPositive (kernelAction a R)) : actionPositive (response a R s hk) := by
  intro x hx
  apply hp
  intro hz
  apply hx
  rw [← lift_trace a R s hs hk x,hz,map_zero]

theorem lift_minimizes (ha : actionSymmetric a) (hp : actionPSD a)
    (hs : ∀ x, R (s x) = x) (hk : actionPositive (kernelAction a R)) (x : X) :
    minimizesFibre a R x (lift a R s hk x) :=
  finiteFibreLift_minimizes a ha hp R s hs hk x

theorem minimizes_iff_kernelPart_zero (ha : actionSymmetric a) (hp : actionPSD a)
    (hs : ∀ x, R (s x) = x) (hk : actionPositive (kernelAction a R)) (v : H) :
    minimizesFibre a R (R v) v ↔ kernelPart a R s hs hk v = 0 := by
  constructor
  · intro hv
    have he : v = lift a R s hk (R v) := finiteFibreLift_unique a ha hp R s hs hk (R v) v hv
    calc
      kernelPart a R s hs hk v = kernelPart a R s hs hk (lift a R s hk (R v)) := congrArg _ he
      _ = 0 := kernelPart_lift a R s hs hk (R v)
  · intro hv
    have he : lift a R s hk (R v) = v := by
      simpa only [hv,Submodule.coe_zero,add_zero] using reconstruct a R s hs hk v
    exact (congrArg (minimizesFibre a R (R v)) he).mp (lift_minimizes a R s ha hp hs hk (R v))

/-- The produced cap lift is intrinsic: changing a full trace section
does not change the actual minimizer or its response. -/
theorem lift_independent_section (ha : actionSymmetric a) (hp : actionPSD a)
    (hs : ∀ x, R (s x) = x) (t : X →ₗ[ℝ] H) (ht : ∀ x, R (t x) = x)
    (hk : actionPositive (kernelAction a R)) : lift a R s hk = lift a R t hk := by
  ext x
  exact (finiteFibreLift_unique a ha hp R s hs hk x (lift a R t hk x)
    (lift_minimizes a R t ha hp ht hk x)).symm

end RitzPk.FibreCap
