import RitzPk.PolynomialSeriesSupply

/-!
# Retaining lifts and physical series for several schedules

The two choices of P10 use the same calibration. The universal
reference clock can be fixed before the solution degree. Its floor
still pays the loss for every retained generation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

variable {core : Set (E (n+1))}

theorem single_dilation (R : FixedRealization Ω) (q : ℕ) :
    dilated R q 1 = fullVolumeModulus R q := by
  ext t
  simp only [dilated,one_mul]

theorem unscaled_supply {P : BoundaryPresentation Ω q} (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (J : P.MixedJoins q) (Y : ProjectedCatalogue hd P)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : NodalImage.Buffer Ω B)
    (hk : 1 ≤ k) :
    Nonempty (SeriesSupply hd Y.T.realization Y.T.core J.selected B q k
      (fullVolumeModulus Y.T.realization q)) := by
  rw [← single_dilation]
  exact series_supply hd hq J Y hΩ hb hB hk

theorem bind_universal {C : StructuralConstants (n+1) B}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν} (X : Reading R seams q G H F)
    (K : UniversalReferenceClock R q)
    {N M : ℕ} (hs : H.minimumClockGap ≤ M)
    (hm : X.persistent.coarseLevel = coarse N M)
    (hr : X.persistent.boundaryLevel = K.clock.level ∘ X.persistent.coarseLevel)
    (hu : X.persistent.scaleUnit = K.scaleUnit) :
    Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ K)) := by
  have aux {D : FixedRealization Ω} (L : UniversalReferenceClock D q)
      (he : X.motion.original = D)
      (hl : X.persistent.boundaryLevel = L.clock.level ∘ X.persistent.coarseLevel)
      (hsu : X.persistent.scaleUnit = L.scaleUnit) :
      Nonempty (PersistentUniversalClock X.persistent (he.symm ▸ L)) := by
    subst D
    exact ⟨⟨N,M,hs,fun j => congrFun hm j,fun j => congrFun hl j,hsu⟩⟩
  exact aux K X.original hr hu

namespace SeriesSupply
variable (Z : SeriesSupply hd R core seams B q k (fullVolumeModulus R q))

theorem from_dilated (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (hW : ∃ W : Levels q (polynomialInterpolationError q (dilated R q 1)) Z.first Z.gap,
      W.Paid (charge Z.H Λ ν) ν Z.H.rho) :
    ∃ F : StrongFamily B k hd .nonnegative Z.C ell Λ ν, Nonempty (Reading R seams q Z.G Z.H F) := by
  rw [single_dilation] at hW
  obtain ⟨V,hV⟩ := hW
  obtain ⟨F,X,_⟩ := Z.make hell hΛ hν V hV
  exact ⟨F,⟨X⟩⟩

theorem power (L : UniversalPolynomialClock q (fullVolumeModulus R q) 1)
    (hw : SubpowerModulus (fullVolumeModulus R q))
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (F : StrongFamily B k hd .nonnegative Z.C ell Λ ν) (X : Reading R seams q Z.G Z.H F),
      Nonempty (PersistentPowerClock X.persistent) := by
  obtain ⟨V,hpaid,t,ht,htv,N,M,hM,hm,hr,hbirth⟩ :=
    power_levels L hw (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos hν Z.first Z.gap
  obtain ⟨F,X,hc,hb,_,hcs,hbs⟩ := Z.make hell hΛ hν V hpaid
  refine ⟨F,X,⟨⟨t,ht,htv,N,M,Z.separated.trans hM,fun j => congrFun (hc.trans hm) j,?_,?_⟩⟩⟩
  · intro j
    rw [hb,hc]
    simpa only [Function.comp_apply,shifted,sub_zero] using congrFun hr j
  · intro j
    rw [hbs,hcs]
    exact hbirth j

theorem universal (K : UniversalReferenceClock R q) (hK : K.scaleUnit = 1)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (F : StrongFamily B k hd .nonnegative Z.C ell Λ ν) (X : Reading R seams q Z.G Z.H F),
      Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ K)) := by
  rcases K with ⟨u,hu,reg,hw,L⟩
  change u = 1 at hK
  subst u
  obtain ⟨V,hpaid,N,M,hM,hm,hr⟩ :=
    universal_levels L (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos Z.H.rho_lt_one.le hν Z.first Z.gap
  obtain ⟨F,X,hc,hb,hs,_⟩ := Z.make hell hΛ hν V hpaid
  refine ⟨F,X,bind_universal X _ (Z.separated.trans hM) (hc.trans hm) ?_ hs⟩
  rw [hb,hc]
  exact hr

end SeriesSupply
end RitzPk.Completion.Public.PolynomialHistory
