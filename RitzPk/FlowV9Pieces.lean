import RitzPk.FlowV9Coordinates
import RitzPk.PresentationDomain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation
variable [NeZero d] {q N : ℕ} (X : Base Ω) (D : Data Ω q N)

def toInner := (actual X).home.symm.trans (cut X.B)

theorem toInner_image :
    toInner X '' (Ω : Set (E d)) = (innerDomain X.B : Set (E d)) := by
  change (cut X.B ∘ (actual X).home.symm) '' _ = _
  rw [Set.image_comp,← actual_image X,← Set.image_comp (f := ⇑(actual X).home.symm),
    show ⇑(actual X).home.symm ∘ (actual X).home = id from funext (actual X).home.symm_apply_apply,
    image_id]
  rfl

def foot (x : E d) := cut X.B (decode X.B x).1

theorem foot_eq {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) :
    foot X x = toInner X x := by
  rw [foot,(on_boundary X hx).2.2.2.1]; rfl

theorem foot_regular {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) :
    ContDiffAt ℝ ∞ (foot X) x := by
  have h : ContDiff ℝ ∞ (cut X.B) := by
    rw [show ⇑(cut X.B) = (fun p => p + (-(X.B.T/2)) • X.A.V p) from funext (cut_apply X.B)]
    exact contDiff_id.add (X.A.smooth.const_smul _)
  exact h.contDiffAt.comp x (on_boundary X hx).1.fst

theorem foot_inverse : ∃ K : ℝ≥0, LipschitzWith K (toInner X).symm := by
  have lip : LipschitzWith (Height.bound X X.K) (actual X).home :=
    LipschitzWith.of_dist_le_mul fun x y => ((actual X).both x y).1
  have inv : LipschitzWith 2 (cut X.B).symm := X.B.inverse_lip _ _
  exact ⟨_,lip.comp inv⟩

omit [NeZero d] in
theorem edge {u : E N} (hu : u ∈ carrier D.facets) : D.β u ∈ frontier (Ω : Set (E d)) :=
  D.image ▸ mem_image_of_mem _ hu

theorem projected_patch {σ : Finset (Fin N)} (hσ : σ ∈ D.facets) :
    Nonempty (Patch (toInner X ∘ D.β) q σ) := by
  let P := D.patch σ hσ
  let g := foot X ∘ P.map
  let S := {x | ContDiffAt ℝ (q : WithTop ℕ∞) g x}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by simp)
  obtain ⟨K,hK⟩ := foot_inverse X
  obtain ⟨L,hL⟩ := P.lower
  refine ⟨⟨g,S,ho,?_,fun _ hx => ContDiffAt.contDiffWithinAt hx,?_,L*K,?_⟩⟩
  · intro x hx
    have ha := foot_regular X (edge D (face_subset hσ hx))
    rw [← P.agrees hx] at ha
    exact (ha.of_le (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).comp x
      (P.regular.contDiffAt (P.isOpen.mem_nhds (P.contains hx)))
  · intro x hx
    change foot X (P.map x) = _
    rw [P.agrees hx,foot_eq X (edge D (face_subset hσ hx))]; rfl
  intro x hx y hy
  have h := hK.dist_le_mul (toInner X (D.β x)) (toInner X (D.β y))
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at h
  rw [NNReal.coe_mul,mul_assoc]
  exact (hL x hx y hy).trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)

def projected : Data (innerDomain X.B) q N where
  bounded := (cut_lip X.B).isBounded_image (D.bounded.subset X.B.proxy_subset)
  nonempty := by rw [← toInner_image X]; exact D.nonempty.image _
  oneSided := regular_lipschitz (le_refl 1) (inner_regular X.B _ _ 1)
  facets := D.facets
  size := D.size
  β := toInner X ∘ D.β
  injective := (toInner X).injective.comp_injOn D.injective
  image := by rw [image_comp,D.image,Homeomorph.image_frontier,toInner_image]
  patch := fun _ h => Classical.choice (projected_patch X D h)
end RitzPk.FitV9.Tube
end
