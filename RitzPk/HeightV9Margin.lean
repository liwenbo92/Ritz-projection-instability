import RitzPk.MassV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

def Margin (X : Base Ω) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p, X.B.g p = 0 →
    |X.b p|+δ ≤ X.B.T/2 ∧ (X.W.L : ℝ)*(|X.b p|+δ) ≤ 1/2

theorem room (hd : 0 < d) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty)
    (hl : Completion.HasOneSidedLipschitzBoundary (Ω : Set (E d))) : ∃ X : Base Ω, Margin X := by
  obtain ⟨A⟩ := roughGauge_exists hd hb hn hl
  obtain ⟨C,hC,h⟩ := windows
  let u := A.c / (2*C+2)
  have hu : 0 < u := div_pos A.c_pos (by positivity)
  have hu' : u ≤ A.c := div_le_self A.c_pos.le (by linarith)
  let D : RoughGauge Ω := { A with
    c := u, c_pos := hu, c_le := hu'.trans A.c_le
    increase := fun x hx y hy t ht h' =>
      (mul_le_mul_of_nonneg_right hu' ht).trans (A.increase x hx y hy t ht h') }
  obtain ⟨B⟩ := D.level_exists
  obtain ⟨W,hW⟩ := h _ (half_pos B.time_pos)
  obtain ⟨b,l,K,hp,_,hk,hs⟩ := B.height_exists
  have hbound (p : E d) (hg : B.g p = 0) :
      0 < b p ∧ b p * (2*C+2) ≤ B.T/4 := by
    obtain ⟨⟨h1,h2⟩,he⟩ := hs p hg
    have h0 := hp.trans_le h1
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
    have hb' : b p * (2*C+2) ≤ B.T / 4 := by
      have h4 : A.c * b p ≤ A.c/(2*C+2)*B.T/4 := by change _ ≤ u * _ / 4; linarith
      apply le_of_mul_le_mul_left _ A.c_pos
      have he' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2*C+2 by positivity)
      field_simp at he' ⊢
      nlinarith
    exact ⟨h0,hb'⟩
  let δ := B.T / (4*(2*C+2))
  have hδ : 0 < δ := div_pos B.time_pos (by positivity)
  have aux (p : E d) (hg : B.g p = 0) :
      |b p|+δ ≤ B.T/2 ∧ (W.L : ℝ)*(|b p|+δ) ≤ 1/2 := by
    obtain ⟨hp',he⟩ := hbound p hg
    have he' : δ*(2*C+2) = B.T/4 := by unfold δ; field_simp
    rw [abs_of_pos hp']
    constructor
    · nlinarith
    apply le_of_mul_le_mul_right _ (half_pos B.time_pos)
    nlinarith [mul_le_mul_of_nonneg_right hW (add_pos hp' hδ).le]
  refine ⟨⟨D,B,W,b,K,hk,?_,?_⟩,δ,hδ,aux⟩
  · intro p hg
    obtain ⟨hl,hr⟩ := aux p hg
    exact ⟨(hbound p hg).1,by linarith [le_abs_self (b p)],
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) W.L.coe_nonneg).trans hr⟩
  · intro p hg t ht
    rw [D.inside,D.edge]
    exact (hs p hg).2 t ht

end RitzPk.FitV9.Tube
end
