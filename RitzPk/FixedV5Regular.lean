import RitzPk.FixedV5Series
import RitzPk.FixedV5Origin
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem fixed_regular {v : ℕ → BaireInput Ω}
    {e : ℕ → BaireInput Ω → ℝ} {H h : ℕ → ℝ} (hfix : FixedResult e v H h)
    (ho : (0 : E d) ∈ frontier (Ω : Set (E d)))
    (hs : ∀ i, ContDiff ℝ ∞ ((v i).representative : E d → ℝ))
    (hp : ∀ i x, 0 ≤ (v i).representative x) (hn : ∀ i, ∃ x, 0 < (v i).representative x)
    (hi : ∀ i, tsupport ((v i).representative : E d → ℝ) ⊆ (Ω : Set (E d)))
    (ht : Shrinks (fun i x => (v i).representative x))
    {C : ℝ} (hb : ∀ i k, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k ((v i).representative : E d → ℝ) x‖ ≤ C) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ) (u : BaireInput Ω), StrictMono n ∧
      (∀ i, a i = weight i ∨ a i = 2 * weight i) ∧
      HasSum (fun i => a i • v (n i)) u ∧
      ContDiff ℝ 2 (u.representative : E d → ℝ) ∧
      (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (u.representative : E d → ℝ) x) ∧
      (∀ x, 0 ≤ u.representative x) ∧
      tsupport (u.representative : E d → ℝ) ∩ frontier (Ω : Set (E d)) = {0} ∧
      ∀ p : ℝ, Tendsto (fun j => e (n j) u /
        (H (n j)^2 * (1+|Real.log (h (n j))|)^p)) atTop atTop := by
  obtain ⟨n,a,hmono,ha,hsum,hdiv⟩ := hfix
  let u := ∑' i, a i • v (n i)
  let f : ℕ → E d → ℝ := fun i x => (v (n i)).representative x
  have hf (i) : ContDiff ℝ ∞ (f i) := hs (n i)
  have hsub : Shrinks f := fun ε hε => hmono.tendsto_atTop.eventually (ht ε hε)
  have he (x : E d) : HasSum (fun i => a i * f i x) (u.representative x) :=
    evaluate_graph (v:=fun i => v (n i)) (a:=a) hsum x
  have hu : (u.representative : E d → ℝ) = fun x => ∑' i, a i * f i x :=
    funext fun x => (he x).tsum_eq.symm
  have hh := support_boundary (f:=f) (fun i => (weight_bounds ha i).1)
    (fun x => (he x).summable) (fun i => hp (n i)) (fun i => hn (n i))
    (fun i => hi (n i)) hsub ho
  refine ⟨n,a,u,hmono,ha,hsum.hasSum,?_,?_,?_,?_,hdiv⟩
  · rw [hu]
    exact (smooth_series ha hf (C:=C) (fun i => hb (n i))).1
  · rw [hu]
    exact fun _ hx => away hf hsub a hx
  · rw [hu]
    exact hh.1
  · rw [hu]
    exact hh.2

end RitzPk.CornerV5
