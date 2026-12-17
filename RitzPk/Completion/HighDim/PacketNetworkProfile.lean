import RitzPk.Completion.HighDim.PacketTrialCompatibility
import RitzPk.Completion.HighDim.FiniteAffinePlateau

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzPk.Completion.HighDim
open scoped Classical BigOperators

variable {p M : ℕ}

def networkOwnerValue (a : Fin 3) : ℝ := (a.val : ℝ)/2

theorem networkOwnerValue_mem_unit (a : Fin 3) :
    networkOwnerValue a ∈ Icc (0 : ℝ) 1 := by
  have ha : a.val ≤ 2 := by omega
  have hr : (a.val : ℝ) ≤ 2 := by exact_mod_cast ha
  constructor
  · unfold networkOwnerValue; positivity
  · unfold networkOwnerValue; linarith

/-- Finite geometric choices whose existence is proved below.  Their
fields are intermediate patch facts, never a final material certificate. -/
structure NetworkTrialPatches (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) where
  expr : Fin 3 → Expr (Ambient p)
  flat : Fin 3 → Set (Z p)
  flat_open : ∀ a, IsOpen (flat a)
  hull_subset : ∀ a, routingSkeletonHull hp hlarge σ a ⊆ flat a
  fibre : ∀ a z s t, (expr a).eval (z,s)=(expr a).eval (z,t)
  range : ∀ a x, (expr a).eval x ∈ Icc (0 : ℝ) 1
  one_on_flat : ∀ a z, z ∈ flat a → ∀ s, (expr a).eval (z,s)=1
  supports_disjoint : ∀ a b, a ≠ b → ∀ z,
    0 < (expr a).eval (z,0) → (expr b).eval (z,0)=0
  prescribed_compatibility : ∀ a z, z ∈ trialPrescribedSet p M →
    0 < (expr a).eval (z,0) → slabTrialValue hp M σ z=networkOwnerValue a

theorem networkTrialPatches_exists (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) : Nonempty (NetworkTrialPatches hp hlarge σ) := by
  obtain ⟨U,hU,hKU,hdisj,hpres⟩ := routing_trial_safe_neighborhoods hp hlarge σ
  choose e V hopen hcover hfibre hrange hone hsupport using
    fun a => finite_affine_plateau_exists (routingSkeletonHull hp hlarge σ a) (U a)
      (routingSkeletonHull_compact hp hlarge σ a) (hU a) (hKU a)
  refine ⟨{
    expr := e
    flat := V
    flat_open := hopen
    hull_subset := hcover
    fibre := hfibre
    range := hrange
    one_on_flat := hone
    supports_disjoint := ?_
    prescribed_compatibility := ?_ }⟩
  · intro a b hab z ha
    apply le_antisymm _ (hrange b (z,0)).1
    by_contra! hb
    exact Set.disjoint_left.mp (hdisj hab) (hsupport a (z,0) ha) (hsupport b (z,0) hb)
  · intro a z hz ha
    exact hpres a z (hsupport a (z,0) ha) hz

namespace NetworkTrialPatches
variable {hp : 0 < p} {hlarge : 100*100^p < M}
  {σ : Fin (childCount p M) → Bool} (P : NetworkTrialPatches hp hlarge σ)

theorem flat_disjoint : Pairwise (fun a b => Disjoint (P.flat a) (P.flat b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z ha hb
  have hzero := P.supports_disjoint a b hab z
    (by rw [P.one_on_flat a z ha 0]; norm_num)
  rw [P.one_on_flat b z hb 0] at hzero
  norm_num at hzero

def profile (z : Z p) : ℝ := slabTrialValue hp M σ z + ∑ a : Fin 3,
  (intervalClip (slabTrialValue hp M σ z) (networkOwnerValue a)
    (1-(P.expr a).eval (z,0))-slabTrialValue hp M σ z)

def profileExpr : Expr (Ambient p) :=
  .add (slabTrialExpr hp M σ) (Expr.sum Finset.univ (fun a : Fin 3 =>
    ((slabTrialExpr hp M σ).intervalClip (.const (networkOwnerValue a))
      ((Expr.const 1).sub (P.expr a))).sub (slabTrialExpr hp M σ)))

@[simp] theorem profileExpr_eval (x : Ambient p) : P.profileExpr.eval x=P.profile x.1 := by
  simp only [profileExpr,Expr.eval,Expr.sum_eval,
    Expr.sub_eval,Expr.intervalClip_eval,Expr.const_eval,slabTrialExpr_eval,profile]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [P.fibre a x.1 x.2 0]

theorem profile_eq_base_of_zero {z : Z p}
    (hz : ∀ a, (P.expr a).eval (z,0)=0) : P.profile z=slabTrialValue hp M σ z := by
  unfold profile
  have hterm (a : Fin 3) : intervalClip (slabTrialValue hp M σ z)
      (networkOwnerValue a) (1-(P.expr a).eval (z,0))-slabTrialValue hp M σ z=0 := by
    rw [hz a,sub_zero,intervalClip_wide (slabTrialValue_mem_unit hp (by omega) σ z)
      (networkOwnerValue_mem_unit a) le_rfl,sub_self]
  simp only [hterm,Finset.sum_const_zero,add_zero]

theorem profile_eq_clip {a : Fin 3} {z : Z p} (ha : 0 < (P.expr a).eval (z,0)) :
    P.profile z=intervalClip (slabTrialValue hp M σ z) (networkOwnerValue a)
      (1-(P.expr a).eval (z,0)) := by
  unfold profile
  rw [Finset.sum_eq_single a]
  · ring
  · intro b _hb hba
    rw [P.supports_disjoint a b hba.symm z ha,sub_zero,
      intervalClip_wide (slabTrialValue_mem_unit hp (by omega) σ z)
        (networkOwnerValue_mem_unit b) le_rfl,sub_self]
  · simp

theorem profile_mem_unit (z : Z p) : P.profile z ∈ Icc (0 : ℝ) 1 := by
  by_cases he : ∃ a, 0 < (P.expr a).eval (z,0)
  · obtain ⟨a,ha⟩ := he
    rw [P.profile_eq_clip ha]
    exact intervalClip_mem_unit (slabTrialValue_mem_unit hp (by omega) σ z)
      (networkOwnerValue_mem_unit a) (sub_nonneg.mpr (P.range a (z,0)).2)
  · have hz (a : Fin 3) : (P.expr a).eval (z,0)=0 :=
      le_antisymm (le_of_not_gt (fun ha => he ⟨a,ha⟩)) (P.range a (z,0)).1
    rw [P.profile_eq_base_of_zero hz]
    exact slabTrialValue_mem_unit hp (by omega) σ z

/-- All prescribed projected root/child points are retained exactly. -/
theorem profile_on_prescribed {z : Z p} (hz : z ∈ trialPrescribedSet p M) :
    P.profile z=slabTrialValue hp M σ z := by
  unfold profile
  have hterm (a : Fin 3) : intervalClip (slabTrialValue hp M σ z)
      (networkOwnerValue a) (1-(P.expr a).eval (z,0))-slabTrialValue hp M σ z=0 := by
    by_cases ha : 0 < (P.expr a).eval (z,0)
    · rw [P.prescribed_compatibility a z hz ha,
        intervalClip_self _ _ (sub_nonneg.mpr (P.range a (z,0)).2),sub_self]
    · have he : (P.expr a).eval (z,0)=0 := le_antisymm (le_of_not_gt ha) (P.range a (z,0)).1
      rw [he,sub_zero,intervalClip_wide (slabTrialValue_mem_unit hp (by omega) σ z)
        (networkOwnerValue_mem_unit a) le_rfl,sub_self]
  simp only [hterm,Finset.sum_const_zero,add_zero]

theorem profile_on_flat (a : Fin 3) {z : Z p} (hz : z ∈ P.flat a) :
    P.profile z=networkOwnerValue a := by
  have hone := P.one_on_flat a z hz 0
  rw [P.profile_eq_clip (a := a) (by rw [hone]; norm_num),hone,sub_self,intervalClip_zero]

theorem profile_on_routing_hull (a : Fin 3) {z : Z p}
    (hz : z ∈ routingSkeletonHull hp hlarge σ a) :
    P.profile z=networkOwnerValue a := P.profile_on_flat a (P.hull_subset a hz)

theorem profile_on_root_projection {z : Z p} (hz : z ∈ rootSlabProjection p M) :
    P.profile z=PacketParameters.ridge (z 0) := by
  rw [P.profile_on_prescribed (Or.inl hz),slabTrialValue_on_root_projection hp hlarge σ hz]

theorem profile_on_child_box (i : Fin (childCount p M)) {z : Z p}
    (hz : z ∈ projectedBox p M i 0) : P.profile z=childTrialValue hp M (σ i) z := by
  rw [P.profile_on_prescribed (Or.inr (mem_iUnion.mpr ⟨i,hz⟩))]
  apply slabTrialValue_on_child_flat_box hp (by omega) σ i
  intro j
  exact (hz j).trans (by have ht := (scale_small_of_large hp hlarge).1; linarith)

end NetworkTrialPatches
end RitzPk.PacketPacking
