import RitzPk.CatalogV9Finite
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.CatalogV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Geometry Geometry.PersistentFixed Geometry.FixedChart PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable {I : Type*} [Fintype I] (R : I → FixedRealization Ω)
  (index : ℕ → I) (S : ∀ i, RawSubdivision (R (index i)))

open Geometry.FixedGrid PositiveTests

/-- A single normalized catalogue, selected before k, works for either schedule. -/
theorem corollary_D5 (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ j, (S j).mesh.ShapeBound κ) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ B : MappedCatalogue Ω, B.GloballyNormalized ∧
      (∀ j, (B.realization j).mesh = normal (S j).mesh ∧
        Nonempty (FixedRefinement (S j).realization (B.realization j).mesh) ∧
        Nonempty (FixedRefinement (B.realization j) (S j).mesh) ∧
        ∀ k, ((B.realization j).mesh.pkStage k).V = ((S j).mesh.pkStage k).V) ∧
    ∀ k : ℕ, 1 ≤ k →
    (Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0) →
      ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ v : ((S j).mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε) ∧
    (
    ∃ (ℓ : ℝ) (C : StructuralConstants d Ω) (K : ℝ), 0 < ℓ ∧ 0 < K ∧
    ∀ requested : ℕ → ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ X : EveryMemberCompletion B k hd C ℓ Λ ν requested,
        X.family.Positive ∧ X.family.H01Converges ∧
        ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ ∀ i,
          let n := X.family.depth i
          let m := linearLevel X.offset X.slope n
          let Y := (X.completion i).finalMesh
          i+1 ≤ n ∧ requested i ≤ m ∧
          (X.completion i).prepared = dyadicMesh (B.realization i) m ∧
          (∀ p, ((S i).mesh.pkStage p).V ≤ (Y.pkStage p).V) ∧
          Y.MetricBounds K ∧
          c * Y.minDiameter ^ (-β) ≤ C.signal*C.growth^n ∧
          C.signal*C.growth^n ≤ X.family.output i ∧
          (3 ≤ d → ‖H01_gradient (X.family.stage i).trial.D
            (H01_test _ (X.family.source i))‖ ≤ C.sourceEnergy*(1/2 : ℝ)^(i+1))) ∧
    ∃ ell : ℝ, 0 < ell ∧
    ∃ C : StructuralConstants d Ω, ∃ A : Buffer C, ∃ K : ℝ, 0 < K ∧ ∀ requested : ℕ → ℕ,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .real C ell Λ ν,
      ∃ X : SelectedRefiningCompletion B F requested,
      ∃ G : StrongFamily Ω k hd .nonnegative A.constants ell Λ ν,
        G.stage = F.stage ∧ G.logConstant = F.logConstant ∧
        (∀ j, ((F.stage j).output hd (F.source j)).toReal / 5 ≤
          ((G.stage j).output hd (G.source j)).toReal) ∧
        (∀ j, (X.completion j).finalMesh.MetricBounds K ∧
          (X.completion j).prepared = dyadicMesh (B.realization (X.index j))
            (linearLevel X.offset X.slope j)) ∧
        ∃ w, MappedSequence G (fun j => (X.completion j).finalMesh) w := by
  obtain ⟨B,hB,he⟩ := finite_supply R index S hd hκ hs
  refine ⟨B,hB,he,?_⟩
  intro k hk
  refine ⟨fun hf => approximation R index S hd hκ hs hf k hk,?_,?_⟩
  · obtain ⟨ℓ,C,K,hℓ,hK,h⟩ := corollary_D4 hd k hk B hB hne
    refine ⟨ℓ,C,K,hℓ,hK,?_⟩
    intro req Λ ν hΛ hν
    obtain ⟨X,hp,hc,c,β,hc',hβ,hX⟩ := h req Λ ν hΛ hν
    refine ⟨X,hp,hc,c,β,hc',hβ,?_⟩
    intro i
    obtain ⟨hi,hm,hp',hr,hrest⟩ := hX i
    refine ⟨hi,hm,hp',?_,hrest⟩
    intro p
    rw [← (he i).2.2.2 p]
    exact hr p
  · obtain ⟨ℓ,hℓ,hsize⟩ := catalogue_size_v09 B
    exact ⟨ℓ,hℓ,consecutive_v09 hd k hk B hB hne ℓ hℓ hsize⟩

end RitzPk.Completion.Public.CatalogV09
