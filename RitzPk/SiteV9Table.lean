import RitzPk.SiteV9Row
import RitzPk.SiteV9Thin
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Twin RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

variable {K : AffineRealizationReservoir P.realization}
    {C : StructuralConstants (n+1) Ω} {G : RegularGeometryConstants} {a b : ℝ} {r : ℕ}

def SiteRow.read (X : SiteRow (P := P) I K k hd C G a b ell Λ ν r) :
    Twin.Reading I hd r :=
  ⟨Ω,le_rfl,k,C,ell,Λ,ν,X.F,X.chart,X.level,X.high,X.address_eq,X.V,X.contained,X.probe⟩

theorem pick (X : SiteRow (P := P) I K k hd C G a b ell Λ ν r) (hb : 0 < b)
    (u : H01 Ω) (win : X.read.Wins u) {Λ' ν' : ℝ}
    (hΛ : 0 < Λ') (hl : Λ' ≤ Λ) (hν : 1 < ν) (hn : ν ≤ ν') :
    ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ' ν', FixedInputGrowth F u ∧
      ∃ Q : LocalReconstruction P.realization m F G a b, Q.Preserves K := by
  obtain ⟨p,hp⟩ := win
  obtain ⟨l,hg,hlp⟩ := ((grade (P := P) X.Q hΛ hl hν hn).and (eventually_ge_atTop p)).exists
  have hu : H01_inclusion (le_refl Ω) u = u := by rfl
  have hs : ThinSignal X.F (H01_inclusion (le_refl Ω) u) l := hp l hlp
  rw [hu] at hs
  exact ⟨thinFamily X.F hg,thin_growth hg u hs,skip (P := P) X.Q hb X.keep hg⟩

theorem common (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (he : 0 < ell) {e : ℝ} (he' : 0 < e) :
    ∃ u : CommonInput Ω (e/3), tsupport u.value ⊆ K.reservoir ∧
      ∀ k : ℕ, 1 ≤ k → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants (n+1) Ω, tsupport u.value ⊆ C.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν, FixedInputGrowth F u.u ∧
      ∃ Q : LocalReconstruction P.realization m F G a b, Q.Preserves K := by
  obtain ⟨I,hI,haff⟩ := Active.choose_initial (by omega) P.realization K
  choose a b ha hb G C hC rows using fun s : ℕ => site_rows hd hm P reg K I hI haff (s+1) (by omega)
  let R (r : ℕ) := Classical.choice (rows (Nat.unpair r).1 r ell (demand (Nat.unpair r).2)
    (slope (Nat.unpair r).2) he (demand_pos _) (slope_gt_one _))
  let L : Collection I hd := ⟨fun r => (R r).read⟩
  let u := L.datum hd3 he'
  have hu : tsupport u.value ⊆ I.support := L.datum_support hd3 he'
  refine ⟨u,hu.trans hI,?_⟩
  rintro (_|s) hk
  · omega
  refine ⟨a s,b s,ha s,hb s,G s,C s,by rw [hC]; exact hu,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := Twin.cofinal (Λ := Λ) hν
  have h := pick (R (Nat.pair s t)) (hb _) u.u (L.signal_tail hd3 he' _) hΛ
    (by rw [Nat.unpair_pair]; exact hl) (slope_gt_one _) (ν' := ν)
    (by rw [Nat.unpair_pair]; exact hn)
  rw [Nat.unpair_pair] at h
  exact h
end RitzPk.PreparedV09
