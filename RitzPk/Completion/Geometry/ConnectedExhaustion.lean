import RitzPk.Completion.Geometry.ConnectedComponents
import RitzPk.Completion.Geometry.UnboundedClearanceHierarchy

/-!
# Compact exhaustion by the component containing one fixed seed

An increasing open exhaustion of a connected Euclidean open set retains
compact exhaustion after selecting the component containing a common
seed.  The proof is local and uses compact closed balls.  It applies to
unbounded domains and to the whole space without an ambient frontier,
a bounded containing domain, or an ambient Poincare inequality.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem openComponent_exhausts
    (hΩ : IsConnected (Ω : Set (E d)))
    (D : ℕ → TopologicalSpace.Opens (E d))
    (hDΩ : ∀ n, (D n : Set (E d)) ⊆ (Ω : Set (E d)))
    (hmono : Monotone (fun n => (D n : Set (E d))))
    (hex : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ n in atTop, K ⊆ (D n : Set (E d)))
    (p : E d) (hp : ∀ n, p ∈ (D n : Set (E d)))
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (openComponent (D n) p : Set (E d)) := by
  let C : ℕ → Set (E d) := fun n => (openComponent (D n) p : Set (E d))
  have hCopen (n : ℕ) : IsOpen (C n) := (openComponent (D n) p).isOpen
  have hCmono : Monotone C := fun i j hij => openComponent_mono p (hmono hij)
  let W : Set (E d) := ⋃ n, C n
  have hWopen : IsOpen W := isOpen_iUnion hCopen
  have hpW : p ∈ W := mem_iUnion.mpr ⟨0,mem_connectedComponentIn (hp 0)⟩
  have hrel : closure W ∩ (Ω : Set (E d)) ⊆ W := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
      (Ω.isOpen.mem_nhds hx.2)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hex (closedBall x r) (isCompact_closedBall _ _) hball)
    obtain ⟨y,hyball,hyW⟩ := mem_closure_iff.mp hx.1 (ball x r) isOpen_ball
      (mem_ball_self hr)
    obtain ⟨n,hyn⟩ := mem_iUnion.mp hyW
    let m := max n N
    have hym : y ∈ C m := hCmono (le_max_left _ _) hyn
    have heq := connectedComponentIn_eq hym
    have hballD : ball x r ⊆ (D m : Set (E d)) :=
      ball_subset_closedBall.trans (hN m (le_max_right _ _))
    have hxC : x ∈ C m := by
      change x ∈ connectedComponentIn (D m : Set (E d)) p
      rw [heq]
      exact (convex_ball x r).isPreconnected.subset_connectedComponentIn
        hyball hballD (mem_ball_self hr)
    exact mem_iUnion.mpr ⟨m,hxC⟩
  have hcover : (Ω : Set (E d)) ⊆ W :=
    hΩ.isPreconnected.subset_of_closure_inter_subset hWopen
      ⟨p,hDΩ 0 (hp 0),hpW⟩ hrel
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover C hCopen (hKΩ.trans hcover)
  refine eventually_atTop.mpr ⟨s.sup id,?_⟩
  intro n hn x hx
  obtain ⟨i,his,hxi⟩ := mem_iUnion₂.mp (hs hx)
  have hi : i ≤ s.sup id := Finset.le_sup (f := id) his
  exact hCmono (hi.trans hn) hxi

/-- The whole closure, and not just the open set, remains strictly
inside the next selected component. -/
theorem openComponent_family_strictNested
    (D : ℕ → TopologicalSpace.Opens (E d))
    (p : E d) (hp : ∀ n, p ∈ (D n : Set (E d)))
    (hnest : ∀ n, closure (D n : Set (E d)) ⊆ (D (n+1) : Set (E d))) :
    ∀ n, closure (openComponent (D n) p : Set (E d)) ⊆
      (openComponent (D (n+1)) p : Set (E d)) :=
  fun n => openComponent_strictNested (hp n) (hnest n)

end RitzPk.Completion.Geometry
