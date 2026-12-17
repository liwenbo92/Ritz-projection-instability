import RitzPk.TubeV9Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

structure Base (Ω : TopologicalSpace.Opens (E d)) where
  A : RoughGauge Ω
  B : GaugeLevel A
  W : Cutoffs (B.T/2)
  b : E d → ℝ
  K : ℝ≥0
  lip : LipschitzOnWith K b {p | B.g p = 0}
  small : ∀ p, B.g p = 0 → 0 < b p ∧ b p ≤ B.T/2 ∧ (W.L : ℝ)*|b p| ≤ 1/2
  side : ∀ p, B.g p = 0 → ∀ t : ℝ, |t| ≤ B.T →
    (A.ray p t ∈ (Ω : Set (E d)) ↔ t < b p) ∧
    (A.ray p t ∈ frontier (Ω : Set (E d)) ↔ t = b p)

theorem small_chart (hd : 0 < d) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty)
    (hl : Completion.HasOneSidedLipschitzBoundary (Ω : Set (E d))) : Nonempty (Base Ω) := by
  obtain ⟨A⟩ := roughGauge_exists hd hb hn hl
  obtain ⟨C,hC,h⟩ := windows
  let u := A.c / (C+1)
  have hu : 0 < u := div_pos A.c_pos (by positivity)
  have hu' : u ≤ A.c := div_le_self A.c_pos.le (by linarith)
  let D : RoughGauge Ω := { A with
    c := u, c_pos := hu, c_le := hu'.trans A.c_le
    increase := fun x hx y hy t ht h' =>
      (mul_le_mul_of_nonneg_right hu' ht).trans (A.increase x hx y hy t ht h') }
  obtain ⟨B⟩ := D.level_exists
  obtain ⟨W,hW⟩ := h _ (half_pos B.time_pos)
  obtain ⟨b,l,K,hp,_,hk,hs⟩ := B.height_exists
  refine ⟨⟨D,B,W,b,K,hk,?_,?_⟩⟩
  · intro p hg
    obtain ⟨⟨h1,h2⟩,he⟩ := hs p hg
    have h0 := hp.trans_le h1
    refine ⟨h0,h2,?_⟩
    have ht : b p ≤ A.r := by
      change b p ≤ D.r
      linarith only [B.travel,B.short,B.time_pos,h2]
    have h3 := A.increase p (B.near_zero hg) p
      (by rw [dist_self]; exact A.r_pos.le) (b p) h0.le ht
    have hz := (he (b p) (by rw [abs_of_pos h0]; linarith [B.time_pos])).2.mpr rfl
    change A.f (p + b p • A.V p) = 0 at hz
    have ha := (B.offset p).2
    rw [hg] at ha
    change 0 - A.f p ≤ u * B.T / 4 at ha
    have hb' : b p * (C+1) ≤ B.T / 4 := by
      have h4 : A.c * b p ≤ A.c/(C+1)*B.T/4 := by change _ ≤ u * _ / 4; linarith
      apply le_of_mul_le_mul_left _ A.c_pos
      have he' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ C+1 by positivity)
      field_simp at he' ⊢
      nlinarith
    rw [abs_of_pos h0]
    apply le_of_mul_le_mul_right _ (half_pos B.time_pos)
    nlinarith [mul_le_mul_of_nonneg_right hW h0.le]
  · intro p hg t ht
    rw [D.inside,D.edge]
    exact (hs p hg).2 t ht

end RitzPk.FitV9.Tube
end
