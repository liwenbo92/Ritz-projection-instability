import RitzPk.CornerV5Rate
noncomputable section
set_option autoImplicit false
namespace RitzPk.CornerV5
open Filter Finset
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def FixedResult (e : ℕ → X → ℝ) (x : ℕ → X) (H h : ℕ → ℝ) : Prop :=
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), StrictMono n ∧
      (∀ j, a j = weight j ∨ a j = 2*weight j) ∧
      Summable (fun i => a i • x (n i)) ∧
      ∀ p : ℝ, Tendsto (fun j => e (n j) (∑' i, a i • x (n i)) /
        (H (n j)^2 * (1+|Real.log (h (n j))|)^p)) atTop atTop

theorem diagonal_of_norm [CompleteSpace X] (T : ℕ → X →L[ℝ] Y) (e : ℕ → X → ℝ)
    (hnorm : ∀ i w, ‖T i w‖ = e i w) (x : ℕ → X) (H h : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hh : ∀ i, 0 < H i) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hl : ∀ i : ℕ, 1 ≤ i → 1+|Real.log (h i)| ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*H i^2*(3/2:ℝ)^i ≤ e i (x i)) :
    FixedResult e x H h := by
  have hg := gain_rate hc hD hh hl (e:=fun i => ‖T i (x i)‖)
    (fun i hi => (he i hi).trans_eq (hnorm _ _).symm)
  obtain ⟨n,a,hn,ha,hs,hp⟩ := diagonal T x H (fun i => 1+|Real.log (h i)|) hx hh
    (fun _ => le_add_of_nonneg_right (abs_nonneg _)) hg
  simp_rw [hnorm] at hp
  exact ⟨n,a,hn,ha,hs,hp⟩

def Realized (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : ℕ → X → ℝ) : Prop :=
  ∃ T : ℕ → X →L[ℝ] Y, ∀ i w, ‖T i w‖ = e i w

theorem fixed_of_realized [CompleteSpace X] (e : ℕ → X → ℝ)
    (hT : Realized Y e) (x : ℕ → X) (H h : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hh : ∀ i, 0 < H i) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hl : ∀ i : ℕ, 1 ≤ i → 1+|Real.log (h i)| ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*H i^2*(3/2:ℝ)^i ≤ e i (x i)) :
    FixedResult e x H h := by
  obtain ⟨T,hT⟩ := hT
  exact diagonal_of_norm T e hT x H h hx hh hc hD hl he

end RitzPk.CornerV5
