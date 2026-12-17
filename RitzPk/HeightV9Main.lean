import RitzPk.HeightV9Global
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open Inter
theorem drift {X : Base D} {K : ℝ≥0} {Z : Height X K}
    {U : FixedRealization (innerDomain X.B)} {Y : Stage U 1}
    (J : Join X Y) {δ : ℝ} (h : ∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ δ)
    (x : E (n+1)) (hx : x ∈ frontier (Y.domain : Set (E (n+1))))
    (s : ℝ) (hs : |s| ≤ X.B.T) :
    dist (J.prismMap Z (x,s)) (J.prismMap (actual X) (x,s)) ≤ δ * X.A.L := by
  have hp := Join.base_label hx
  unfold Join.prismMap
  dsimp only
  rw [J.prism Z hp hs,J.prism (actual X) hp hs,dist_add_right]
  apply (X.A.ray_dist_time _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ X.A.L_pos.le
  let p := Join.base Y x
  change |s + X.W.χ s * Z.z p - (s + X.W.χ s * X.b p)| ≤ δ
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (X.W.range s)).trans (h p hp)

theorem sampled_lifted (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (Plain.core (R.Y i))),
      Margin X ∧ SameTopCells (R.Y i).mesh (Plain.core (R.Y i)) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D (R.Y i).domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions ∧ Foot.Projected Y ∧
          Foot.AllNodes Y ∧ ∀ q : ℕ, 0 < q → ∃ (C : ℝ) (U : ℝ≥0), 0 < C ∧
            ∀ᶠ j in atTop, ∃ Z : Height X U, Sampled Y.order q j Z ∧
              (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ C * dyadic j) ∧
              (∀ x ∈ frontier ((R.Y i).domain : Set (E (n+1))), ∀ s : ℝ, |s| ≤ X.B.T →
                dist (J.prismMap Z (x,s)) (J.prismMap (actual X) (x,s)) ≤
                  C * dyadic j * X.A.L) ∧
              Lifted Y Z (move J.T Z) (J.prismMap Z) := by
  obtain ⟨X,hX⟩ := room (by omega) hb hn hl
  obtain ⟨O,⟨R⟩⟩ := approximants hd hb hn X.B
  obtain ⟨i,⟨J⟩⟩ := (fine_join X R).exists
  let Y := R.Y i
  have ha : Bornology.IsBounded (Y.domain : Set (E (n+1))) :=
    Y.lip.isBounded_image ((cut_lip X.B).isBounded_image (hb.subset X.B.proxy_subset))
  have hne : (Y.domain : Set (E (n+1))).Nonempty :=
    ((X.B.proxy_nonempty (by omega) hb hn).image (cut X.B)).image Y.home
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.domain ha hne (Plain.core Y)
  have a := Plain.assemble J H hne
  refine ⟨X,O,R,i,J,H,hX,Plain.same Y,a,?_⟩
  filter_upwards [a.protected_cells] with m hm
  obtain ⟨C,hC,hb'⟩ := Plain.uniform J X.K
  have he := Plain.ends J (actual X)
  rw [actual_image] at he
  let L : Layer D (R.Y i).domain (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular hl,by
      have hw := (a.physical _ (actual X) m).2.1
      rwa [actual_image] at hw,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Plain.interface J (actual X) hx hy).1,
      Plain.core_meet J (actual X),((X.B.proxy_nonempty (by omega) hb hn).image
        (cut X.B)).image (R.Y i).home⟩
  obtain ⟨A,⟨S⟩⟩ := L.begin_grid (by omega) hm
  refine ⟨hm,L,rfl,rfl,A,S,S.insertions hd,Foot.projected_grid S,Foot.all_nodes S,?_⟩
  intro q hq
  obtain ⟨C,U,hC,h⟩ := heights S.order hd hq hl hX
  refine ⟨C,U,hC,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨Z,hs,he⟩ := hj
  exact ⟨Z,hs,he,drift J he,lifted (join_motion J S rfl Z)⟩

end RitzPk.FitV9.Tube.Fold
end
