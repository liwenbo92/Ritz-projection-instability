import RitzPk.Completion.Geometry.P18FiniteAtlas
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ}

def signed (Ω : TopologicalSpace.Opens (E d)) (x : E d) : ℝ :=
  infDist x (Ω : Set (E d)) - infDist x (Ω : Set (E d))ᶜ

structure RoughGauge (Ω : TopologicalSpace.Opens (E d)) where
  f : E d → ℝ
  lip : LipschitzWith 2 f
  inside : ∀ x, x ∈ (Ω : Set (E d)) ↔ f x < 0
  edge : ∀ x, x ∈ frontier (Ω : Set (E d)) ↔ f x = 0
  V : E d → E d
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) V
  L : ℝ≥0
  L_one : 1 ≤ (L : ℝ)
  vector_lip : LipschitzWith L V
  size : ∀ x, ‖V x‖ ≤ (L : ℝ)
  c : ℝ
  c_pos : 0 < c
  c_le : c ≤ 1
  r : ℝ
  r_pos : 0 < r
  increase : ∀ x, |f x| ≤ r → ∀ y, dist y x ≤ r → ∀ t : ℝ, 0 ≤ t → t ≤ r →
    c*t ≤ f (y + t • V x) - f y

end RitzPk.Completion.Geometry.P18
