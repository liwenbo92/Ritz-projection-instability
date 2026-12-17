import RitzPk.PreselectV9Data
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

open FaithfulLift

namespace Row
variable (X : Row Ω B q)

theorem push (hd : 2 ≤ n+1) (hq : 1 ≤ q) (hΩ : Ω ≤ B)
    (hb : Bornology.IsBounded (B : Set (E (n+1)))) (k : ℕ) (u : H01 Ω) :
    Tendsto (fun i => ‖H01_inclusion (X.controlled i).inside
      (((X.Y i).lift.transport k).map u) - H01_inclusion hΩ u‖) atTop (𝓝 0) := by
  let a (j i : ℕ) : ℝ≥0 := ⟨X.G.comparison * (X.Y i).mesh.maxDiameter ^ j,
    mul_nonneg X.G.comparison_pos.le (pow_nonneg
      (FixedChart.diameters_pos (by omega : 0 < n+1) (X.Y i).mesh).2.le j)⟩
  exact strong_chart_limit (X := fun i => (X.base i).mesh) (Y := fun i => (X.Y i).mesh)
    (e := fun i => Equiv.refl _) (fun i => (X.Y i).lift) k hd hΩ
    (fun i => (X.controlled i).inside) hb (a (q+1)) (a q)
    (X.vanish _ (by omega)) (X.vanish q hq)
    (fun i => (X.controlled i).value) (fun i => (X.controlled i).secant) u

variable {C : StructuralConstants (n+1) B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}

def Energy (hΩ : Ω ≤ B) (z : ℕ → ℕ) (k : ℕ) (hd : 2 ≤ n+1)
    (R : ∀ i, OneHostReplacement (X.Y (z i)).mesh) : Prop :=
  ∀ u : H01 Ω,
    let f := H01_inclusion hΩ u
    let T := fun i => ((R i).mesh.pkStage k)
    let v := fun i => ((X.Y (z i)).lift.transport k).map u
    let w : ∀ i, H01 (X.Y (z i)).domain := fun i => (T i).ritz hd (v i)
    Tendsto (fun i => ‖f - (T i).ambientRitz B (X.controlled (z i)).inside hd f‖) atTop (𝓝 0) ∧
    Tendsto (fun i => ‖H01_inclusion (X.controlled (z i)).inside (w i) - f‖) atTop (𝓝 0) ∧
    Tendsto (fun i => ‖((X.Y (z i)).lift.reverse.transport k).map (w i) - u‖) atTop (𝓝 0) ∧
    ∀ i (p : (T i).V), H01_dirichlet _ (w i) p.val = H01_dirichlet _ (v i) p.val

theorem energy (hq : 1 ≤ q) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (z : ℕ → ℕ) (hz : Tendsto z atTop atTop) (R : ∀ i, OneHostReplacement (X.Y (z i)).mesh)
    (he : ∀ i, F.stage i = .mapped (X.Y (z i)).domain (R i).mesh)
    (h : DomainV5.BothInputs hΩ F) : X.Energy hΩ z k hd R := by
  intro u f T v w
  let E := fun i => H01_inclusion (X.controlled (z i)).inside
  have ht : Tendsto (fun i => ‖E i (v i) - f‖) atTop (𝓝 0) :=
    (X.push hd hq hΩ hb k u).comp hz
  let limits (S : ℕ → PhysicalStage (n+1) k) (hS : ∀ i, (S i).trial.D ≤ B) : Prop :=
    Tendsto (fun i => ‖f - (S i).ambientOperator B (hS i) hd f‖) atTop (𝓝 0) ∧
    ∀ g : ∀ i, H01 (S i).trial.D,
      Tendsto (fun i => ‖H01_inclusion (hS i) (g i) - f‖) atTop (𝓝 0) →
      Tendsto (fun i => ‖H01_inclusion (hS i) ((S i).trial.ritz hd (g i)) - f‖) atTop (𝓝 0)
  have hl : ∀ S hS, F.stage = S → limits S hS := by
    rintro _ _ rfl
    exact h u
  have hs := hl (fun i => .mapped (X.Y (z i)).domain (R i).mesh) (fun i => (X.controlled (z i)).inside) (funext he)
  have hw : Tendsto (fun i => ‖E i (w i) - f‖) atTop (𝓝 0) := hs.2 v ht
  refine ⟨hs.1,hw,?_,fun i => (T i).ritz_variational hd (v i)⟩
  have ht' : Tendsto (fun i => ‖w i - v i‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show
        Tendsto (fun i => ‖E i (w i)-f‖+‖E i (v i)-f‖) atTop (𝓝 0) from
          by simpa only [add_zero] using! hw.add ht)
    intro i
    rw [← (E i).norm_map,map_sub]
    rw [show E i (w i) - E i (v i) = (E i (w i) - f) - (E i (v i) - f) by abel]
    exact norm_sub_le _ _
  apply squeeze_zero (fun _ => norm_nonneg _) _ (show
      Tendsto (fun i => graphCost (n+1) 2 * ‖w i - v i‖) atTop (𝓝 0) from
        by simpa only [mul_zero] using! ht'.const_mul (graphCost (n+1) 2))
  intro i
  have hl' : ((X.Y (z i)).lift.reverse.transport k).map (v i) = u :=
    DFunLike.congr_fun ((X.Y (z i)).lift.full k).leftInverse u
  have hu := (X.Y (z i)).lift.reverse.norm_bound k (w i - v i)
  rw [map_sub,hl'] at hu
  exact hu

end Row
end RitzPk.Completion.Public.PolynomialHistory.V09
