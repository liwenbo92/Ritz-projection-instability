import RitzPk.Completion.Geometry.HigherHolder
import RitzPk.Completion.Geometry.InverseRepresentatives
import RitzPk.Completion.Core.PolynomialGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.InversePatch
open RitzMain.Analysis.Sobolev Filter Set
open scoped Topology

variable {d m : ℕ} {α : ℝ}

private theorem end_inverse {A B : E d →L[ℝ] E d}
    (h : A.comp B = ContinuousLinearMap.id ℝ (E d)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n Ring.inverse A ∧ B = Ring.inverse A := by
  have hright (v : E d) : A (B v) = v :=
    congrArg (fun D : E d →L[ℝ] E d => D v) h
  have hs : Function.Surjective A.toLinearMap := fun v => ⟨B v,hright v⟩
  have hi : Function.Injective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hs
  have h' : B.comp A = ContinuousLinearMap.id ℝ (E d) := by
    apply ContinuousLinearMap.ext
    intro v
    exact hi (hright (A v))
  let u : (E d →L[ℝ] E d)ˣ := ⟨A,B,h,h'⟩
  exact ⟨contDiffAt_ringInverse ℝ u,(Ring.inverse_unit u).symm⟩

/-- An ambient right inverse of the same differentiability order inherits
the full pairwise exponent, including the Lipschitz endpoint. -/
theorem inverse_germ {f g : E d → E d} {y : E d}
    (hm : 1 ≤ m) (ha : 0 < α) (hb : α ≤ 1)
    (hf : HigherHolder m α f (g y)) (hg : ContDiffAt ℝ m g y)
    (he : ∀ᶠ z in 𝓝 y, f (g z) = z) :
    HigherHolder m α g y := by
  cases m with
  | zero => omega
  | succ l =>
    have hopen : ∀ᶠ z in 𝓝 y, z ∈ interior {w | f (g w) = w} :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr he)
    have hd : ∀ᶠ z in 𝓝 y,
        (fderiv ℝ f (g z)).comp (fderiv ℝ g z) = ContinuousLinearMap.id ℝ (E d) := by
      filter_upwards [hopen,HigherHolder.diff hg,
        hg.continuousAt.eventually (HigherHolder.diff hf.1)] with z hz hg' hf'
      have hfg : f ∘ g =ᶠ[𝓝 z] id := mem_interior_iff_mem_nhds.mp hz
      exact (hf'.hasFDerivAt.comp z hg'.hasFDerivAt).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq hfg)
    have hc := (end_inverse hd.self_of_nhds (↑(l+1 : ℕ))).1
    have hp := (HigherHolder.step.mp hf).2.pre (f := g) hg ha hb
    refine HigherHolder.step.mpr ⟨hg,?_⟩
    apply (hp.post (g := Ring.inverse) hc ha hb).congr
    filter_upwards [hd] with z hz
    exact (end_inverse hz 1).2

/-- The inverse is the measurable representative chosen in 'exists_data'.
Agreement only on the cell would not justify differentiating at its faces. -/
theorem Data.inverse_holder {T : MappedCell d} (D : Data T (m : WithTop ℕ∞))
    (hm : 1 ≤ m) (ha : 0 < α) (hb : α ≤ 1)
    (hf : ∀ x ∈ T.refCell, HigherHolder m α T.forward x) :
    TopDerivativeHolder m α D.g T.cell := by
  have hwithin : ContinuousOn (iteratedFDerivWithin ℝ m D.g D.V) D.V :=
    D.regular.continuousOn_iteratedFDerivWithin le_rfl D.op.uniqueDiffOn
  have hc : ContinuousOn (iteratedFDeriv ℝ m D.g) D.V :=
    hwithin.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := D.g) m D.op).symm
  apply HolderGerm.on_compact ha T.compactCell (hc.mono D.contains)
  intro y hy
  have hx : D.g y ∈ T.refCell := by rw [D.eqOn hy]; exact T.mapsInverse hy
  have hV := D.op.mem_nhds (D.contains hy)
  have hr : ∀ᶠ z in 𝓝 y, T.forward (D.g z) = z := by
    filter_upwards [hV] with z hz
    exact D.right z hz
  exact (inverse_germ hm ha hb (hf _ hx) (D.regular.contDiffAt hV) hr).2

end RitzPk.Completion.Geometry.InversePatch
