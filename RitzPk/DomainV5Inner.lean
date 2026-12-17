import RitzPk.Completion.Public.IntrinsicFlowCases

noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open Completion Completion.Public Completion.Geometry
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {P : FixedFlowHeight Ω} {B : FaithfulGeometryBounds}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {err : ℕ → ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

def Position (X : FaithfulInnerExtras P err B k hd C ell Λ ν F) (j : ℕ) (r : ℝ) :=
  (∀ x, dist (X.homeomorphism j x) x ≤ r ∧ dist ((X.homeomorphism j).symm x) x ≤ r) ∧
  hausdorffDist (frontier ((F.stage j).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ≤ r ∧
  deepInterior (Ω : Set (E d)) r ⊆ (F.stage j).trial.D

def OwnScale (X : FaithfulInnerExtras P err B k hd C ell Λ ν F) (r : ℝ → ℝ) :=
  F.H01Converges ∧ (∀ i j, i < j →
    closure ((F.stage i).trial.D : Set (E d)) ⊆ ((F.stage j).trial.D : Set (E d))) ∧
  ∀ j, Position X j (r (F.stage j).maximum) ∧
    ∀ s : simplicialTopCells (X.mesh j).complex,
      (simplicialTopCellHull (X.mesh j).complex s ∩
        frontier ((F.stage j).trial.D : Set (E d))).Nonempty →
      (F.stage j).maximum ≤ B.b/B.a * diam (simplicialTopCellHull (X.mesh j).complex s) ∧
      Position X j (r (diam (simplicialTopCellHull (X.mesh j).complex s)))

theorem ownScale (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (X : FaithfulInnerExtras P err B k hd C ell Λ ν F) (hm : StrictMono X.level)
    {r : ℝ → ℝ} (he : ∀ m t, B.a * heightScale m ≤ t → B.rate * err m ≤ r t) :
    OwnScale X r := by
  have aux (j : ℕ) (t : ℝ) (ht : B.a * heightScale (X.level j) ≤ t) :
      Position X j (r t) := by
    have h := he _ _ ht
    exact ⟨fun x => ⟨(X.displacement j x).trans h,(X.inverseDisplacement j x).trans h⟩,
      (X.hausdorff j).trans h,fun _ hx => X.coreInclusion j ⟨hx.1,h.trans_lt hx.2⟩⟩
  refine ⟨X.actual_H01_convergence hΩ,fun i j h => X.strictWhenAdvanced i j (hm h),
    fun j => ⟨aux j _ (X.scale j).1,?_⟩⟩
  intro s hs
  have h := X.boundaryCellsCoarse j s hs
  refine ⟨(X.scale j).2.trans ?_,aux j _ h⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ B.a_pos]
  exact (mul_right_comm _ _ _).le.trans (by
    rw [mul_assoc,mul_comm _ (heightScale _)]
    exact mul_le_mul_of_nonneg_left (by rwa [mul_comm]) B.b_pos.le)

theorem own_linear (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F) (hm : StrictMono X.level) :
    OwnScale X (fun t => B.rate/B.a*t) := by
  apply ownScale hΩ X hm
  intro m t ht
  rw [div_mul_eq_mul_div,le_div_iff₀ B.a_pos,mul_assoc,mul_comm _ B.a]
  exact mul_le_mul_of_nonneg_left ht B.rate_pos.le

theorem own_holder (hΩ : Bornology.IsBounded (Ω : Set (E d))) {α : ℝ} (ha : 0 < α)
    (X : FaithfulInnerExtras P (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F)
    (hm : StrictMono X.level) :
    OwnScale X (fun t => B.rate/B.a^(1+α)*t^(1+α)) := by
  apply ownScale hΩ X hm
  intro m t ht
  have hp := B.a_pos
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < B.a^(1+α)),mul_assoc,
    mul_comm _ (B.a^(1+α)),← Real.mul_rpow hp.le (heightScale_pos m).le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_pos hp (heightScale_pos m)).le ht (by positivity)) B.rate_pos.le

theorem own_C1 (hΩ : Bornology.IsBounded (Ω : Set (E d))) {ω : ℝ → ℝ}
    (hw : Monotone ω) (hl : ∀ t, 0 < t → t ≤ ω t)
    (X : FaithfulInnerExtras P (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F)
    (hm : StrictMono X.level) :
    OwnScale X (fun t => B.rate * (t/B.a) * ω (t/B.a)) := by
  apply ownScale hΩ X hm
  intro m t ht
  have h := (le_div_iff₀ B.a_pos).mpr (by rwa [mul_comm] : heightScale m * B.a ≤ t)
  have hp := heightScale_pos m
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h (hw h)
    (hp.le.trans (hl _ hp)) (hp.le.trans h)) B.rate_pos.le

end RitzPk.DomainV5
