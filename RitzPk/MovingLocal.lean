import RitzPk.MovingAligned
import RitzPk.SuppliedSmooth
import RitzPk.Completion.Core.AllDegree

/-!
# Joint local reconstruction and physical tests

Both finite and all-order output are obtained from a C¹ volume atlas.
No affine cell or interior affine subdivision of this atlas is imposed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Direct
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference RitzPk.Completion.Geometry.PersistentFrozen
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d n k m j p : ℕ}
  {Ω : TopologicalSpace.Opens (E (n+1))} {P : ClosedFaces Ω m}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U} {Q : MappedCell (n+1) → Prop}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk}
  {A : Supply W I}

open NodalImage (normal)
open FilteredLift

theorem Locations.on_normal {M N : ℕ → MappedMesh Ω} {Λ ν : ℝ}
    (C : RitzPk.Completion.PersistentFixed.Clock (costs D K A) Λ ν p)
    (L : Locations K A C.level M) (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1) (h : S.SourceRate hk I)
    (hdly : C.slope ≤ C.offset) (he : N = fun j => normal (M j)) (hf : ∀ j, (N j).FaceToFace) :
    ∃ V : MovingPlacement k (costs D K A).structural hd N,
      V.plan = ⟨S,hk,I,h,A.lower,A.upper⟩ := by
  subst N
  exact L.normalize.place C hd hd3 h hdly hf

set_option maxHeartbeats 3500000 in
theorem finite_local (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1)
    (P : ClosedFaces Ω m) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants (n+1) Ω)
      (J : SourcePlan (n+1) k),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : LocalReconstruction P.realization m F G a b)
        (V : MovingPlacement k C hd X.mesh),
        V.plan = J ∧ EveryGrade X.mesh Λ ν ∧
        (∀ j, (F.source j : E (n+1) → ℝ) = (V.packet.family.source j : E (n+1) → ℝ)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) := by
  let U := Grid.initialReservoir (by omega : 0 < n+1) P.realization
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨I,hrate⟩ := seed.canonicalInputs_with_rate hk hd3
  obtain ⟨W,⟨A⟩⟩ := supply_exists hd U I
  obtain ⟨B⟩ := birthBudget_exists (by omega) U W
  obtain ⟨D⟩ := bounds_exist (by omega) B
  obtain ⟨K⟩ := buffer_exists U
  obtain ⟨H,hH,h⟩ := order_rule P (by omega) reg
  obtain ⟨T⟩ := of_rule hd hm reg h D K
  have ha := multiplier_pos P T.cost_pos
  obtain ⟨G,hG⟩ := finite_package hd hm ha D.hκ (bound_pos P.realization) (hH D.κ).le
  refine ⟨multiplier P T.cost,D.fraction,D.fraction_pos,G,(costs D K A).structural,
    ⟨seed,hk,I,hrate,A.lower,A.upper⟩,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨C₀⟩ := RitzPk.Completion.PersistentFixed.clock_exists (costs D K A) Λ ν hΛ hν T.start
  let C := C₀.delayed
  have hdly : C.slope ≤ C.offset := Nat.le_add_left _ _
  obtain ⟨F,Y,hs,hbi,hraw,hgr,⟨L⟩⟩ := T.run A C hell hΛ hν
  obtain ⟨_,X,_,hx⟩ := hG Y hs hbi (fun j i r hr hrm => (hraw j i r hr hrm).2)
  have hsize (j : ℕ) : (X.mesh j).maxDiameter ≤ 1 := by
    rw [hx]
    exact Y.small j
  have hgrX : EveryGrade X.mesh Λ ν := by
    rw [hx]
    exact ⟨hgr.positive,hgr.grading⟩
  obtain ⟨V,hV⟩ := L.on_normal C hd hd3 hrate hdly hx (fun j => (X.compatible j).1)
  exact ⟨V.aligned _ X.stage,MovingPlacement.align_reconstruction X V,V,hV,hgrX,fun _ => rfl,hsize⟩

set_option maxHeartbeats 3500000 in
theorem smooth_local (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1)
    (P : ClosedFaces Ω 1) (hg : P.GlobalSmooth)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants (n+1) Ω)
      (J : SourcePlan (n+1) k),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : LocalReconstruction P.realization 1 F G a b)
        (V : MovingPlacement k C hd X.mesh),
        V.plan = J ∧ EveryGrade X.mesh Λ ν ∧
        (∀ j, (F.source j : E (n+1) → ℝ) = (V.packet.family.source j : E (n+1) → ℝ)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧
        (∀ j i, Nonempty (SmoothCellGeometry ((X.mesh j).T i))) ∧
        (∀ q, Nonempty (NormalizedRegularMaps X.mesh q G)) := by
  let U := Grid.initialReservoir (by omega : 0 < n+1) P.realization
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨I,hrate⟩ := seed.canonicalInputs_with_rate hk hd3
  obtain ⟨W,⟨A⟩⟩ := supply_exists hd U I
  obtain ⟨B⟩ := birthBudget_exists (by omega) U W
  obtain ⟨D⟩ := bounds_exist (by omega) B
  obtain ⟨K⟩ := buffer_exists U
  obtain ⟨H,hH,⟨T⟩⟩ := of_smooth hd hg reg D K
  have ha := multiplier_pos P T.cost_pos
  obtain ⟨G,hG⟩ := smooth_package hd ha D.hκ (bound_pos P.realization)
    (H := H) (fun r => (hH r).le)
  refine ⟨multiplier P T.cost,D.fraction,D.fraction_pos,G,(costs D K A).structural,
    ⟨seed,hk,I,hrate,A.lower,A.upper⟩,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨C₀⟩ := RitzPk.Completion.PersistentFixed.clock_exists (costs D K A) Λ ν hΛ hν T.start
  let C := C₀.delayed
  have hdly : C.slope ≤ C.offset := Nat.le_add_left _ _
  obtain ⟨F,Y,hs,hbi,hraw,hgr,⟨L⟩⟩ := T.run A C hell hΛ hν
  obtain ⟨_,X,_,hx,hsize,hy,hz⟩ := hG Y hs hbi (fun j i => (hraw j i).2)
    (fun j i => (hraw j i).1)
  have hgrX : EveryGrade X.mesh Λ ν := by
    rw [hx]
    exact ⟨hgr.positive,hgr.grading⟩
  obtain ⟨V,hV⟩ := L.on_normal C hd hd3 hrate hdly hx (fun j => (X.compatible j).1)
  exact ⟨V.aligned _ X.stage,MovingPlacement.align_reconstruction X V,V,hV,hgrX,fun _ => rfl,hsize,hy,hz⟩

set_option maxHeartbeats 3500000 in
theorem holder_local {α H : ℝ} (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1)
    (P : ClosedFaces Ω m) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H) (ht : FaceVariation P α H)
    (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants (n+1) Ω)
      (J : SourcePlan (n+1) k),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : LocalReconstruction P.realization m F G a b)
        (V : MovingPlacement k C hd X.mesh),
        V.plan = J ∧ EveryGrade X.mesh Λ ν ∧
        (∀ j, (F.source j : E (n+1) → ℝ) = (V.packet.family.source j : E (n+1) → ℝ)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧ Nonempty (NormalizedHolderMaps X.mesh m α G) := by
  let U := Grid.initialReservoir (by omega : 0 < n+1) P.realization
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨I,hrate⟩ := seed.canonicalInputs_with_rate hk hd3
  obtain ⟨W,⟨A⟩⟩ := supply_exists hd U I
  obtain ⟨B⟩ := birthBudget_exists (by omega) U W
  obtain ⟨D⟩ := bounds_exist (by omega) B
  obtain ⟨K⟩ := buffer_exists U
  obtain ⟨q,U₁,U₂,hq,hest⟩ := SuppliedHolder.rule (by omega) hm P reg ha ha' hH ht
  obtain ⟨T⟩ := of_rule hd hm reg hq D K
  obtain ⟨hB,hW,h⟩ := hest D.κ D.hκ
  have hA := multiplier_pos P T.cost_pos
  obtain ⟨G,hG⟩ := holder_package hd hm hA D.hκ (bound_pos P.realization) hB ha ha' hW
  refine ⟨multiplier P T.cost,D.fraction,D.fraction_pos,G,(costs D K A).structural,
    ⟨seed,hk,I,hrate,A.lower,A.upper⟩,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨C₀⟩ := RitzPk.Completion.PersistentFixed.clock_exists (costs D K A) Λ ν hΛ hν T.start
  let C := C₀.delayed
  have hdly : C.slope ≤ C.offset := Nat.le_add_left _ _
  obtain ⟨F,Y,hs,hbi,hraw,hgr,⟨L⟩⟩ := T.run A C hell hΛ hν
  obtain ⟨_,X,_,hx,hsize,hholder⟩ := hG Y hs hbi
    (fun j i r hr hrm => ((h _ _ (hraw j i)).1 r hr hrm).2)
    (fun j i => (h _ _ (hraw j i)).2.bound)
  have hgrX : EveryGrade X.mesh Λ ν := by
    rw [hx]
    exact ⟨hgr.positive,hgr.grading⟩
  obtain ⟨V,hV⟩ := L.on_normal C hd hd3 hrate hdly hx (fun j => (X.compatible j).1)
  exact ⟨V.aligned _ X.stage,MovingPlacement.align_reconstruction X V,V,hV,hgrX,fun _ => rfl,hsize,hholder⟩

end RitzPk.Completion.Public.RegularPhysical.Moving.Direct
