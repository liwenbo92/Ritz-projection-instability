import RitzMain.Analysis.L2WeakGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The graph of a simple scalar zero

Apply the inverse function theorem to the augmented map preserving
the first coordinate. The local inverse on the zero slice determines
a solution of the same order and every sufficiently close zero lies on that graph.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Filter
open scoped Topology

variable {d : ℕ}

/-- Augment the scalar equation by the unchanged base. The local inverse
has the same nonzero regularity order, including every finite order. -/
theorem scalar_implicit_graph_of_order {n : WithTop ℕ∞} (hn : n ≠ 0)
    (F : E d × ℝ → ℝ) (x : E d) (t : ℝ)
    (hF : ContDiffAt ℝ n F (x,t)) (h0 : F (x,t) = 0)
    (hder : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ g : E d → ℝ, ContDiffAt ℝ n g x ∧ g x = t ∧
      (∀ᶠ y in 𝓝 x, F (y,g y) = 0) ∧
      ∀ᶠ w : E d × ℝ in 𝓝 (x,t), F w = 0 → g w.1 = w.2 := by
  let v : E d × ℝ := (0,1)
  let A := fderiv ℝ F (x,t)
  have hA : HasFDerivAt F A (x,t) := (hF.differentiableAt hn).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (x,s)) v t := by
    have he : (fun s : ℝ => (x,s)) = (fun s : ℝ => (x,(0:ℝ)) + s • v) := by
      funext s
      apply Prod.ext <;> simp [v]
    rw [he]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (x,(0:ℝ))
  have hv : A v ≠ 0 := by
    have h : HasDerivAt (fun s => F (x,s)) (A v) t := hA.comp_hasDerivAt t hline
    rw [← h.deriv]
    exact hder
  let G : E d × ℝ → E d × ℝ := fun w => (w.1,F w)
  let D := (ContinuousLinearMap.fst ℝ (E d) ℝ).prod A
  have hker (w : E d × ℝ) (hw : D w = 0) : w = 0 := by
    have hw₁ : w.1 = 0 := congrArg Prod.fst hw
    have hw₂ : A w = 0 := congrArg Prod.snd hw
    have he : w = w.2 • v := by
      apply Prod.ext <;> simp [v,hw₁]
    have hm : w.2 * A v = 0 := by
      rw [he] at hw₂
      simpa only [map_smul,smul_eq_mul] using hw₂
    exact Prod.ext hw₁ ((mul_eq_zero.mp hm).resolve_right hv)
  have hinj : Function.Injective D.toLinearMap := by
    intro u w huw
    change D u = D w at huw
    exact sub_eq_zero.mp (hker (u-w) (by rw [map_sub,huw,sub_self]))
  let e : (E d × ℝ) ≃L[ℝ] (E d × ℝ) :=
    (LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj,LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  have hG : ContDiffAt ℝ n G (x,t) :=
    (ContinuousLinearMap.fst ℝ (E d) ℝ).contDiff.contDiffAt.prodMk hF
  have hD : HasFDerivAt G e.toContinuousLinearMap (x,t) := by
    exact (ContinuousLinearMap.fst ℝ (E d) ℝ).hasFDerivAt.prodMk hA
  let J := ContDiffAt.toOpenPartialHomeomorph G (f' := e) hG hD hn
  have hJ : (x,t) ∈ J.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (f' := e) hG hD hn
  have hbase : J (x,t) = (x,0) := Prod.ext rfl h0
  have hi : ContDiffAt ℝ n J.symm (x,0) := by
    rw [← hbase]
    exact ContDiffAt.to_localInverse (f' := e) hG hD hn
  let c : E d → E d × ℝ := fun y => (y,0)
  have hc : ContDiffAt ℝ n c x := contDiffAt_id.prodMk contDiffAt_const
  let g : E d → ℝ := fun y => (J.symm (c y)).2
  have hg : ContDiffAt ℝ n g x :=
    (ContinuousLinearMap.snd ℝ (E d) ℝ).contDiff.contDiffAt.comp x (hi.comp x hc)
  refine ⟨g,hg,?_,?_,?_⟩
  · have he : J.symm (x,0) = (x,t) := by rw [← hbase,J.left_inv hJ]
    exact congrArg Prod.snd he
  · have ht : c x ∈ J.target := by
      change (x,(0:ℝ)) ∈ J.target
      rw [← hbase]
      exact J.map_source hJ
    filter_upwards [hc.continuousAt (J.open_target.mem_nhds ht)] with y hy
    have he : G (J.symm (c y)) = (y,0) := J.right_inv hy
    have hp : (J.symm (c y)).1 = y := congrArg Prod.fst he
    have hf : F (J.symm (c y)) = 0 := congrArg Prod.snd he
    have he' : J.symm (c y) = (y,g y) := Prod.ext hp rfl
    rwa [he'] at hf
  · filter_upwards [J.open_source.mem_nhds hJ] with w hw
    intro hz
    have he : J w = c w.1 := Prod.ext rfl hz
    have hl : J.symm (c w.1) = w := by rw [← he,J.left_inv hw]
    exact congrArg Prod.snd hl

theorem scalar_implicit_graph (F : E d × ℝ → ℝ) (x : E d) (t : ℝ)
    (hF : ContDiffAt ℝ 1 F (x,t)) (h0 : F (x,t) = 0)
    (hder : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ g : E d → ℝ, ContDiffAt ℝ 1 g x ∧ g x = t ∧
      (∀ᶠ y in 𝓝 x, F (y,g y) = 0) ∧
      ∀ᶠ w : E d × ℝ in 𝓝 (x,t), F w = 0 → g w.1 = w.2 :=
  scalar_implicit_graph_of_order one_ne_zero F x t hF h0 hder

theorem scalar_implicit (F : E d × ℝ → ℝ) (x : E d) (t : ℝ)
    (hF : ContDiffAt ℝ 1 F (x,t)) (h0 : F (x,t) = 0)
    (hder : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ g : E d → ℝ, ContDiffAt ℝ 1 g x ∧
      ∀ᶠ w : E d × ℝ in 𝓝 (x,t), F w = 0 → g w.1 = w.2 := by
  obtain ⟨g,hg,_,_,hu⟩ := scalar_implicit_graph F x t hF h0 hder
  exact ⟨g,hg,hu⟩

end RitzPk.Completion.Geometry
