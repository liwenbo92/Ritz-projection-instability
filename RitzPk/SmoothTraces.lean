import RitzPk.CellwisePresentation
import RitzPk.Completion.Public.RegularProjection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Global smooth representatives from local boundary extensions

We use a cutoff separately on each old face. All new extensions agree
with the specified trace on that face. The supplied volume charts are
unchanged.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public PolynomialHistory
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Existence of an ambient smooth extension on a neighborhood. -/
def SmoothTraceOn (f : E d → E d) (S : Set (E d)) : Prop :=
  ∃ (g : E d → E d) (U : Set (E d)), IsOpen U ∧ S ⊆ U ∧
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) g U ∧ EqOn g f S

theorem SmoothTraceOn.global {f : E d → E d} {S : Set (E d)} (h : SmoothTraceOn f S)
    (hS : IsClosed S) : ∃ g : E d → E d, ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ EqOn g f S := by
  obtain ⟨g,U,hU,hsub,hg,he⟩ := h
  obtain ⟨V,hV,hSV,hVU⟩ := normal_exists_closure_subset hS hU hsub
  obtain ⟨χ,hχm,_,hχsupport,hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ (E d))
      (n := (⊤ : ℕ∞)) hV hS hSV
  have hχ := contMDiff_iff_contDiff.mp hχm
  refine ⟨fun x => χ x • g x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
    have hx' : x ∈ (closure V)ᶜ := fun h => hx (hVU h)
    have eq : (fun y => χ y • g y) =ᶠ[𝓝 x] (fun _ => (0 : E d)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have hz : χ y = 0 := Function.notMem_support.mp (by
        rw [hχsupport]
        exact fun h => hy (subset_closure h))
      rw [hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq eq
  · intro x hx
    change χ x • g x = f x
    rw [(hχone x).mp hx,one_smul,he hx]

def SmoothTraces (R : FixedRealization Ω) : Prop :=
  ∀ i s, R.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d)) →
    SmoothTraceOn (R.mesh.T i).forward (R.mesh.referenceFace i s)

theorem SmoothTraces.closedFaces {R : FixedRealization Ω} (h : SmoothTraces R) :
    ∃ P : ClosedFaces Ω 1, P.realization = R ∧ P.GlobalSmooth := by
  have aux (i : Fin R.mesh.n) (s : Finset (Fin (d+1)))
      (hs : R.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d))) :=
    (h i s hs).global (((s.finite_toSet.image (R.mesh.vertices i)).isCompact_convexHull ℝ).isClosed)
  choose g hg he using aux
  let reg (i : Fin R.mesh.n) (s : Finset (Fin (d+1)))
      (hs : R.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d))) :
      RegularFaceExtension (R.mesh.T i) (R.mesh.referenceFace i s) 1 :=
    ⟨g i s hs,univ,isOpen_univ,subset_univ _,
      ((hg i s hs).of_le (by simp)).contDiffOn,he i s hs⟩
  let P := ClosedFaces.ofBoundary R reg
  refine ⟨P,rfl,?_⟩
  intro t
  have hsub : R.mesh.physicalFace (P.cell t) (P.face t) ⊆ frontier (Ω : Set (E d)) :=
    (subset_iUnion (fun j => P.realization.mesh.physicalFace (P.cell j) (P.face j)) t).trans
      P.cover.subset
  exact hg (P.cell t) (P.face t) hsub

theorem SmoothTraces.ofVolume {R : FixedRealization Ω}
    (H : ∀ i, SmoothCellGeometry (R.mesh.T i)) : SmoothTraces R := by
  intro i s _
  let X := H i
  exact ⟨_,X.forward.neighborhood,X.forward.neighborhood_open,
    (CompatibleNodal.referenceFace_subset R.mesh i s).trans X.forward.contains,
    X.forwardSmooth,fun _ _ => rfl⟩

end RitzPk
