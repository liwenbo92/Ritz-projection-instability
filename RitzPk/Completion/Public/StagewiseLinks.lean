import RitzPk.Completion.Geometry.FaithfulLiftH01
import RitzPk.Completion.Geometry.Approximation
import RitzPk.Completion.Core.DenseSmoothTests

/-! Physical links between meshes on different open sets. Each new
chart is checked only on its own physical cell. Adjacent transitions
need not agree with the changes from the original domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialStagewise
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open Geometry.FaithfulLift
open scoped Topology Classical ENNReal NNReal Distributions

variable {d k : ℕ} {Ω D B : TopologicalSpace.Opens (E d)}

structure Link (M : MappedMesh Ω) (N : MappedMesh D) where
  e : E d ≃ₜ E d
  image : e '' (Ω : Set (E d)) = (D : Set (E d))
  L : ℝ≥0
  lip : LipschitzWith L e
  invLip : LipschitzWith L e.symm
  parent : Fin N.n → Fin M.n
  chart : Fin N.n → E d →ᵃ[ℝ] E d
  coordinates : ∀ i x, x ∈ (N.T i).cell →
    e.symm x ∈ (M.T (parent i)).cell ∧
    (M.T (parent i)).inverse (e.symm x) = chart i ((N.T i).inverse x)

namespace Link
variable {M : MappedMesh Ω} {N : MappedMesh D} (A : Link M N)

def transport (k : ℕ) : FullSpaceTransport M N k where
  forward := A.e
  inverse := A.e.symm
  forward_inverse := A.e.apply_symm_apply
  inverse_forward := A.e.symm_apply_apply
  map := pushCLM A.e A.image A.lip A.invLip
  representation := push_ae A.e A.image A.lip A.invLip
  full_inclusion := by
    intro u
    apply (mem_fullMappedP_iff D (fun _ => k) N.T _).mpr
    intro j
    obtain ⟨a,ha⟩ := (mem_fullMappedP_iff Ω (fun _ => k) M.T u.val).mp u.property (A.parent j)
    have hp : (fun y => evalPolynomial a (A.chart j y)) ∈ totalDegreeSpace d k :=
      totalDegree_comp_affine ⟨a,rfl⟩ (A.chart j)
    obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
    refine ⟨b,(ae_restrict_iff' (N.T j).compactCell.measurableSet).mpr ?_⟩
    have hc := (ae_restrict_iff' (M.T (A.parent j)).compactCell.measurableSet).mp ha
    filter_upwards [push_ae A.e A.image A.lip A.invLip u.val,ae_symm A.e A.lip hc]
      with x hx hxc
    intro hxj
    obtain ⟨hi,heq⟩ := A.coordinates j x hxj
    refine (hx.trans (hxc hi)).trans ?_
    change evalPolynomial a ((M.T (A.parent j)).inverse (A.e.symm x)) =
      evalPolynomial b ((N.T j).inverse x)
    rw [heq]
    exact (congrFun hb ((N.T j).inverse x)).symm

def back := pushCLM A.e.symm (image_symm A.e A.image) A.invLip A.lip

theorem left (k : ℕ) (u : H01 Ω) : A.back ((A.transport k).map u) = u :=
  push_inverse A.e A.image A.lip A.invLip (image_symm A.e A.image) u

theorem right (k : ℕ) (v : H01 D) : (A.transport k).map (A.back v) = v :=
  push_inverse A.e.symm (image_symm A.e A.image) A.invLip A.lip A.image v

theorem forwardBound (k : ℕ) (u : H01 Ω) :
    ‖(A.transport k).map u‖ ≤ graphCost d A.L * ‖u‖ :=
  (push_exists A.e A.image A.lip A.invLip u).choose_spec.2

theorem backwardBound (v : H01 D) :
    ‖A.back v‖ ≤ graphCost d A.L * ‖v‖ :=
  (push_exists A.e.symm (image_symm A.e A.image) A.invLip A.lip v).choose_spec.2

def next {V : TopologicalSpace.Opens (E d)} {H : MappedMesh V}
    (T : FullSpaceTransport H M k) : FullSpaceTransport H N k where
  map := (A.transport k).map.comp T.map
  forward := A.e ∘ T.forward
  inverse := T.inverse ∘ A.e.symm
  forward_inverse x := by simp only [Function.comp_apply,T.forward_inverse,A.e.apply_symm_apply]
  inverse_forward x := by simp only [Function.comp_apply,T.inverse_forward,A.e.symm_apply_apply]
  representation u := ((A.transport k).representation (T.map u)).trans
    (ae_symm A.e A.lip (T.representation u))
  full_inclusion u := (A.transport k).full_inclusion ⟨T.map u.val,T.full_inclusion u⟩

end Link

def stationary (M : MappedMesh Ω) (k : ℕ) : FullSpaceTransport M M k where
  map := ContinuousLinearMap.id ℝ (H01 Ω)
  forward := id
  inverse := id
  forward_inverse _ := rfl
  inverse_forward _ := rfl
  representation _ := Filter.EventuallyEq.rfl
  full_inclusion u := u.property

variable {U : ℕ → TopologicalSpace.Opens (E d)} {M : ∀ i, MappedMesh (U i)}
  (step : ∀ j, Link (M j) (M (j+1)))

def walk (step : ∀ j, Link (M j) (M (j+1))) (k i : ℕ) : ∀ j, i ≤ j → FullSpaceTransport (M i) (M j) k
  | 0,h => by
    have he : i = 0 := by omega
    subst i
    exact stationary (M 0) k
  | j+1,h => if hj : i ≤ j then (step j).next (walk step k i j hj)
      else by
        have he : i = j+1 := by omega
        subst i
        exact stationary (M (j+1)) k

theorem walk_same (k i : ℕ) :
    (walk step k i i le_rfl).map = ContinuousLinearMap.id ℝ (H01 (U i)) := by
  cases i with
  | zero => rfl
  | succ j => rw [walk,dif_neg (Nat.not_succ_le_self j)] <;> rfl

theorem walk_next (k i j : ℕ) (h : i ≤ j) :
    (walk step k i (j+1) (Nat.le_succ_of_le h)).map =
      ((step j).transport k).map.comp (walk step k i j h).map := by
  rw [walk,dif_pos h] <;> rfl

theorem walk_comp (k i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) :
    (walk step k i l (hij.trans hjl)).map =
      (walk step k j l hjl).map.comp (walk step k i j hij).map := by
  induction l,hjl using Nat.le_induction with
  | base =>
    rw [walk_same] <;> rfl
  | succ l h ih =>
    rw [walk_next step k i l (hij.trans h),walk_next step k j l h,ih] <;> rfl

end RitzPk.Completion.Public.PolynomialStagewise
