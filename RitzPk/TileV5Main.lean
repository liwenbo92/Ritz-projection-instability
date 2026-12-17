import RitzPk.TileV5AtScale
import Mathlib.Tactic
import RitzPk.ShellV5Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

open Completion.Inputs Completion.AffineInsertionScale
open scoped Distributions ContDiff

/-- The smooth family and the fixed datum use the very same cube meshes. -/
theorem appendix_A2_A4 (d : ℕ) (hd : 3 ≤ d) :
    ∃ (κ a b c W : ℝ) (f : TestFunction (box d) ℝ ⊤),
      0 < κ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < W ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (p k : ℕ) (D₀ : ℝ) (M : ℕ → BoundaryFittedMesh (box d)),
        1 ≤ p ∧ 4 < (k:ℝ)*(ν-1) ∧ 0 < D₀ ∧
        (∀ i : ℕ, 1 ≤ i →
          let u := source f (dyadic_pos (p+k*i)) (dyadic_le_one _)
          (∀ x, 0 ≤ u x) ∧ (∃ x, 0 < u x) ∧ UnitHessian u ∧
          (∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ W) ∧
          (M i).ShapeBound κ ∧
          a * dyadic (p+k*i) * (1/16)^i ≤ (M i).minDiameter ∧
          (M i).maxDiameter ≤ b * dyadic (p+k*i) ∧
          Λ * (M i).maxDiameter^ν ≤ (M i).minDiameter ∧
          logH (M i) ≤ D₀ * (1+(i:ℝ)) ∧
          c * (M i).maxDiameter^2 * (3/2:ℝ)^i ≤
            error (by omega) (box_bounded d) (M i) (BaireInput.ofTest u)) ∧
        Tendsto (fun i => (M i).maxDiameter) atTop (𝓝 0) ∧
        (∀ q : ℝ, Tendsto (fun i => error (by omega) (box_bounded d) (M i) (bundle f p k i) /
          ((M i).maxDiameter^2 * (logH (M i))^q)) atTop atTop) ∧
        FixedOn (by omega) M (bundle f p k) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = m+2 := ⟨d-2,by omega⟩
  obtain ⟨f,κ,a,b,c,hκ,ha,hb,hc,hn,hp,hu,_,hmesh⟩ := all_scales m (by omega)
  obtain ⟨W,hW,hw⟩ := source_estimates f hn hp hu
  refine ⟨κ,a,b,c,W,f,hκ,ha,hb,hc,hW,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨p,k,D₀,M,hp',hk,hD,hs,ht,hl,hdiv,hfix⟩ :=
    family_of_scales hd f hn hp hu ha hb hc hmesh hΛ hν
  refine ⟨p,k,D₀,M,hp',hk,hD,?_,ht,hdiv,hfix⟩
  intro i hi
  obtain ⟨h1,h2,h3,h4⟩ := hw _ (dyadic_pos (p+k*i)) (dyadic_le_one _)
  obtain ⟨h5,h6,h7,h8⟩ := hs i hi
  exact ⟨h1,h2,h3,h4,h5,h6,h7,(hl i hi).1,(hl i hi).2,h8⟩

end RitzPk.CornerV5.Placing
