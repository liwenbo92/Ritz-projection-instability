import RitzPk.EveryV9Rows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Match
open Inner
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

open QualitativeFlow.OriginalTiles
def Certificate (q : ℕ) (K L : ℝ≥0) (C F A : ℝ) (j : ℕ) (P : E (n+1) ≃ₜ E (n+1)) :=
    ∃ (Z : Height X K)
      (e : Repair (stage S.order j).realization q (move J.T Z) A j L),
      Sampled S.order q j Z ∧ (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ F * dyadic j) ∧
      Exact J S Z q j ∧ CellComparison (stage S.order j).realization q (move J.T Z) C (dyadic j) ∧
      P = (move J.T Z).trans e.map

theorem every_layer (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (R : FixedRealization (innerDomain X.B))
      (Y : Stage R 1) (J : Join X Y)
      (H : AffineHierarchy Y.domain (Plain.core Y)),
      Margin X ∧ SameTopCells Y.mesh (Plain.core Y) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D Y.domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions ∧ Foot.Projected Y ∧
          Foot.AllNodes Y ∧ ∀ q : ℕ, 0 < q → ∃ T : Target D q, Tied J Y q T ∧
            ∃ (K L : ℝ≥0) (C F A : ℝ), 0 < C ∧ 0 < F ∧ 0 < A ∧
            (∀ᶠ j in atTop, Certificate J Y q K L C F A j (T.P j)) ∧
            Certified (Certificate J Y q K L C F A) T hd := by
  obtain ⟨X,hX⟩ := room (by omega) hb hn hl
  obtain ⟨R,Y,hr,⟨J⟩⟩ := select hd hb hn X
  have ha : Bornology.IsBounded (Y.domain : Set (E (n+1))) :=
    Y.lip.isBounded_image ((cut_lip X.B).isBounded_image (hb.subset X.B.proxy_subset))
  have hne : (Y.domain : Set (E (n+1))).Nonempty :=
    ((X.B.proxy_nonempty (by omega) hb hn).image (cut X.B)).image Y.home
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.domain ha hne (Plain.core Y)
  have a := Plain.assemble J H hne
  refine ⟨X,R,Y,J,H,hX,Plain.same Y,a,?_⟩
  filter_upwards [a.protected_cells] with m hm
  obtain ⟨C,hC,hb'⟩ := Plain.uniform J X.K
  have he := Plain.ends J (actual X)
  rw [actual_image] at he
  let L : Layer D Y.domain (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular hl,by
      have hw := (a.physical _ (actual X) m).2.1
      rwa [actual_image] at hw,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Plain.interface J (actual X) hx hy).1,
      Plain.core_meet J (actual X),((X.B.proxy_nonempty (by omega) hb hn).image
        (cut X.B)).image Y.home⟩
  obtain ⟨A,⟨S⟩⟩ := L.begin_grid (by omega) hm
  refine ⟨hm,L,rfl,rfl,A,S,S.insertions hd,Foot.projected_grid S,Foot.all_nodes S,?_⟩
  intro q hq
  have hw := Inner.realize J S hd hq hb hn hl hX rfl rfl (pieces Y H hr m)
  obtain ⟨T,hT⟩ := tied J S hq hb rfl hw
  refine ⟨T,hT,?_⟩
  obtain ⟨_,_,_,K,L₁,C,F,A₁,hC,hF,hA,hj⟩ := hT
  exact ⟨K,L₁,C,F,A₁,hC,hF,hA,hj,certified _ T hd hq hb hj⟩

end Match
end RitzPk.FitV9.Tube.Fold
end
