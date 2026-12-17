import V09Audit.SimplexExtGeom
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Interior derivatives continuous up to a closed face. The full-dimensional
coordinate domain is obtained by dropping one barycentric coordinate and
ignoring the unused labels. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology ENat
variable {N d q : ℕ}

/-- The order-zero jet records the prescribed values. All derivative
identities are imposed only in the interior, and all jet components
through order q are continuous up to the boundary. -/
def InteriorJets (q : ℕ) (f : E N → E d) (s : Set (E N)) : Prop :=
  ∃ p : E N → FormalMultilinearSeries ℝ (E N) (E d),
    (∀ x ∈ s, (p x 0).curry0 = f x) ∧
    HasFTaylorSeriesUpToOn q f p (interior s) ∧
    ∀ m : ℕ, m ≤ q → ContinuousOn (fun x => p x m) s

private theorem InteriorJets.contDiffOn {f : E N → E d} {s : Set (E N)}
    (h : InteriorJets q f s) (hc : Convex ℝ s) (hs : IsClosed s)
    (hi : (interior s).Nonempty) : ContDiffOn ℝ q f s := by
  obtain ⟨p,h₀,hp,ht⟩ := h
  have he := (hc.closure_interior_eq_closure_of_nonempty_interior hi).trans hs.closure_eq
  have H : HasFTaylorSeriesUpToOn (q : ℕ∞) f p s := by
    refine ⟨h₀,?_,fun m hm => ht m (by exact_mod_cast hm)⟩
    intro m hm x hx
    have hmq : m < q := by exact_mod_cast hm
    have hd := hp.fderivWithin m (by exact_mod_cast hmq)
    have hder : DifferentiableOn ℝ (fun y => p y m) (interior s) :=
      fun y hy => (hd y hy).differentiableWithinAt
    have hlim : ContinuousWithinAt (fun y => (p y m.succ).curryLeft) (interior s) x :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin m.succ => E N) (E d)).continuous
        |>.continuousAt.comp_continuousWithinAt ((ht m.succ hmq x hx).mono interior_subset)
    rw [← he]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv hder hc.interior isOpen_interior
    · rw [he]
      exact fun y hy => (ht m hmq.le y hy).mono interior_subset
    · apply hlim.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((hd y hy).hasFDerivAt (isOpen_interior.mem_nhds hy)).fderiv.symm
  exact H.contDiffOn

/-- In a barycentric chart, interior jets continuous up to the boundary
are equivalent to intrinsic finite-order smoothness on the closed face. -/
theorem face_interiorJets_iff {σ : Finset (Fin N)} {j : Fin N} (hj : j ∈ σ)
    (q : ℕ) (f : E N → E d) :
    InteriorJets q (f ∘ collapse σ j) (collapse σ j ⁻¹' face σ) ↔
    ContDiffOn ℝ q f (face σ) := by
  have hc := collapse_convex σ j
  have hi := collapse_interior σ hj
  constructor
  · intro h
    have ht := h.contDiffOn hc ((face_compact σ).isClosed.preimage
      (collapse_regular σ j q).continuous) hi
    have hm : face σ ⊆ collapse σ j ⁻¹' face σ := by
      intro x hx
      rwa [mem_preimage,collapse_fixed σ j hx]
    exact (ht.mono hm).congr fun x hx => (congrArg f (collapse_fixed σ j hx)).symm
  · intro h
    have ht : ContDiffOn ℝ q (f ∘ collapse σ j) (collapse σ j ⁻¹' face σ) :=
      h.comp (collapse_regular σ j q).contDiffOn (fun _ hx => hx)
    have hjet := ht.ftaylorSeriesWithin (uniqueDiffOn_convex hc hi)
    exact ⟨_,hjet.zero_eq,hjet.mono interior_subset,fun m hm => hjet.cont m (by exact_mod_cast hm)⟩

end RitzPk.Presentation
end
