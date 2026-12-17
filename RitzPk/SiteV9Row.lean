import RitzPk.SiteV9Clock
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

open SuppliedNormalized PersistentCommonInput

theorem move_probe {C : StructuralConstants (n+1) Ω}
    {F U : StrongFamily Ω k hd .nonnegative C ell Λ ν} {j : ℕ}
    {V : TopologicalSpace.Opens (E (n+1))} (Z : Probe F j V)
    (he : (U.stage j).ambientSpace Ω (U.inner j) = (F.stage j).ambientSpace Ω (F.inner j)) :
    Nonempty (Probe U j V) := by
  let z : (U.stage j).ambientSpace Ω (U.inner j) :=
    ⟨Z.dual.val,he.ge Z.dual.property⟩
  exact ⟨⟨Z.inside,Z.profile,Z.bounds,Z.peak,Z.energy,z,Z.supported,Z.reaction,
    Z.reaction_pos,fun v => Z.allProbe ⟨v.val,he.le v.property⟩,Z.signal⟩⟩

structure SiteRow (I : Grid.InitialReservoir P.realization)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) Ω) (G : RegularGeometryConstants)
    (a b ell Λ ν : ℝ) (r : ℕ) where
  F : StrongFamily Ω k hd .nonnegative C ell Λ ν
  Q : LocalReconstruction P.realization m F G a b
  keep : Q.Preserves K
  chart : SeedGrid.Chart I
  level : ℕ → ℕ
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j, level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  V : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ hostAt chart (level j)
  probe : ∀ j, Probe F j (V j)

set_option maxHeartbeats 5200000 in
theorem site_rows (hd : 2 ≤ n+1) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (I : Grid.InitialReservoir P.realization)
    (hI : I.support ⊆ K.reservoir) (haff : P.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants (n+1) Ω, C.support = I.support ∧
      ∀ (r : ℕ) (ell Λ ν : ℝ), 0 < ell → 0 < Λ → 1 < ν →
      Nonempty (SiteRow (P := P) I K k hd C G a b ell Λ ν r) := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U⟩ := sites P I haff hd hk seed
  obtain ⟨B,hB,rule⟩ := FilteredLift.order_rule P (by omega) reg
  obtain ⟨t,ht,make⟩ := rule.available U.κ U.shape_pos
  obtain ⟨f,_,hsmall⟩ := rate_start P reg t U.H.coarseUpper
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H) (max (max U.first f) (n+1+5))
  have ha := ProjectionAt.multiplier_pos P ht
  obtain ⟨G,hG⟩ := finite_package hd hm ha U.shape_pos (Moving.bound_pos P.realization) (hB U.κ).le
  refine ⟨_,U.H.boundaryLower/U.H.coarseUpper,ha,div_pos U.H.boundaryLower_pos U.H.coarseUpper_pos,
    G,U.A.structural,U.support,?_⟩
  intro r ell Λ ν hell hΛ hν
  obtain ⟨W,paid,he,haddr⟩ := site_clock (charge_pos (ν := ν) U.H hΛ)
    U.H.rho_pos U.H.rho_lt_one.le hν r s g
  have hr (j : ℕ) := hs.trans (W.ready.trans (W.m_mono (Nat.zero_le j)))
  obtain ⟨X,sz,hhost⟩ := U.place (by omega) S.separated W
  have hj (j : ℕ) := (FixedChart.diameters_pos (by omega : 0 < n+1) (X.raw j).mesh).2
  have hu (j : ℕ) : (X.raw j).mesh.maxDiameter ≤ U.H.coarseUpper * dyadic (W.m j) := by
    linarith only [(sz.maximum j).2,hj j]
  choose Z hz using fun j => make (X.raw j) (sz.shape j) (hj j)
    (hsmall (W.m j) (by have := hr j; omega) _ (hj j) (hu j))
  obtain ⟨F,Q,hQ,hK,_⟩ := assembleAt (P := P) (W := W) ht hd hm reg K
    (U.support.subset.trans hI) U.shape_pos he X sz Z S hell hΛ hν paid
  obtain ⟨V,Y,hY,hM⟩ := hG Q (fun j => by rw [hQ j]; exact sz.shape j)
    (fun j => by
      rw [hQ j]
      exact fun i => ((Z j).image hd).tile_bound i ((X.raw j).common_biLipschitz i))
    (fun j => by rw [hQ j]; exact fun i l hl hlm => (hz j i l hl hlm).2)
  let J := Active.runAt (t := t) (W := W) (P := P) hd hm U.shape_pos X sz Z
  refine ⟨⟨V,Y,⟨hK.support,by rw [hY]; exact hK.fixed⟩,U.chart,W.m,
    fun j => (le_max_right _ _).trans (hr j),haddr,fun j => localOpen (J.patch j),?_,?_⟩⟩
  · intro j x hx
    exact hhost j (Set.image_mono subset_closure hx)
  intro j
  apply Classical.choice
  apply move_probe (Classical.choice (probe_at J S hd hell hΛ hν paid j))
  have aux (T : PhysicalStage (n+1) k) (e : T = .mapped Ω (Y.mesh j)) (h : T.trial.D ≤ Ω) :
      T.ambientSpace Ω h = extendedTrial Ω Ω le_rfl ((Y.mesh j).pkStage k).V := by
    subst T
    rfl
  rw [aux _ (Y.stage j),hM]
  change extendedTrial Ω Ω le_rfl ((NodalImage.normal (Q.mesh j)).pkStage k).V =
    extendedTrial Ω Ω le_rfl ((J.mesh j).pkStage k).V
  rw [← normal_space_eq,hQ j]
  rfl

end RitzPk.PreparedV09
