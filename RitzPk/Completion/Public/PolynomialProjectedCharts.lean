import RitzPk.Completion.Public.RegularProjection
import RitzPk.Completion.Public.PolynomialFaceJet
import RitzPk.Completion.Public.PolynomialRawContact
import RitzPk.Completion.Geometry.BoundaryProjectionEstimates

/-!
# Process the original facets in a finite sequence

A step extends the current residual on the contact face of one
original piece. It kills that residual while preserving every earlier
zero face. Repeated and lower-dimensional contacts are allowed. The
ambient representative is built from the previous regular chart and
the particular original face extension. The old forward map is only
used on the actual contact.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.FaceJet
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open NodalImage (RefShape)
open scoped Classical BigOperators NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : BoundaryPresentation Ω q)
  (S : RawSubdivision P.realization.toRegularRealization.toFixedRealization)

def wall (a : Fin P.count) := P.realization.mesh.physicalFace (P.cell a) (P.face a)

theorem wall_subset (a : Fin P.count) : wall P a ⊆ frontier (Ω : Set (E d)) := by
  rw [← P.cover]
  intro x hx
  exact mem_iUnion.mpr ⟨a,hx⟩

theorem wall_contact (a : Fin P.count) (i : Fin S.mesh.n) :
    contact P S a i = S.mesh.referenceFace i (marked S.mesh (wall P a) i) :=
  contact_eq P S a i

theorem marked_physical_subset (a : Fin P.count) (i : Fin S.mesh.n) :
    S.mesh.physicalFace i (marked S.mesh (wall P a) i) ⊆ wall P a := by
  rintro _ ⟨x,hx,rfl⟩
  have hcontact : x ∈ contact P S a i := (wall_contact P S a i).symm.subset hx
  exact hcontact.2

set_option maxHeartbeats 1200000 in
theorem projected_cell (a : Fin P.count) (i : Fin S.mesh.n)
    (e : Fin S.mesh.n → E d → E d) (L : E d → E d) (hL : Good P q (S.mesh.T i).refCell L)
    (h : ∀ x ∈ (S.mesh.T i).refCell, L x = (S.mesh.T i).forward x + e i x) :
    ∃ g : E d → E d, Good P q (S.mesh.T i).refCell g ∧
      ∀ x ∈ (S.mesh.T i).refCell, g x = (S.mesh.T i).forward x + shift S.mesh (wall P a) e i x := by
  have hS := Host.chart_ref_compact (S.mesh.T i)
  have hc := hL.convex
  obtain ⟨_,A,hA,he⟩ := raw_contact P S a i
  let π := project S.mesh (wall P a) i
  let F := marked S.mesh (wall P a) i
  have hp (j : Fin (d+1)) (hj : j ∈ F) : MapsTo (π j) (S.mesh.T i).refCell (contact P S a i) := by
    rw [wall_contact]
    exact into_marked S.mesh (wall P a) i hj
  let r (j : Fin (d+1)) (x : E d) :=
    (referenceBasis S.mesh i).coord j x • (L (π j x) - (P.extension a).map (A (π j x)))
  have hr (j : Fin (d+1)) (hj : j ∈ F) : Good P q (S.mesh.T i).refCell (r j) := by
    have hv := FaceJet.piece P a hS hc (A.comp (π j)) (fun _ hx => hA (hp j hj hx))
    have hl := hL.pre (affine_smooth (π j)) hS hc (fun _ hx => (hp j hj hx).1)
    exact (affine P q hS hc ((referenceBasis S.mesh i).coord j)).smul (hl.sub hv hS) hS
  have hs := FaceJet.sum F r hS hc hr
  refine ⟨fun x => L x - ∑ j ∈ F, r j x,hL.sub hs hS,?_⟩
  intro x hx
  have heq : BoundaryProjection.correction S.mesh (wall P a) e i x = ∑ j ∈ F, r j x := by
    rw [correction_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hsub : L (π j x) - (P.extension a).map (A (π j x)) = e i (π j x) := by
      have hj' : (P.extension a).map (A (π j x)) = (S.mesh.T i).forward (π j x) :=
        he (hp j hj hx)
      rw [hj',h (π j x) (hp j hj hx).1,add_sub_cancel_left]
    exact congrArg (fun z : E d => (referenceBasis S.mesh i).coord j x • z) hsub.symm
  rw [shift,heq]
  dsimp only
  rw [h x hx]
  abel

structure Progress (s : Finset (Fin P.count)) (L : ℝ) (e : Fin S.mesh.n → E d → E d) : Prop where
  coherent : Coherent S.mesh e
  vertices : ∀ i j, e i (S.mesh.vertices i j) = 0
  fixed : ∀ a ∈ s, ∀ i, ∀ x ∈ contact P S a i, e i x = 0
  interior : ∀ i, Disjoint (S.mesh.T i).cell (frontier (Ω : Set (E d))) →
    ∀ x ∈ (S.mesh.T i).refCell, e i x = error S.mesh i x
  charts : ∀ i, ∃ g : E d → E d, Good P q (S.mesh.T i).refCell g ∧
    ∀ x ∈ (S.mesh.T i).refCell, g x = (S.mesh.T i).forward x + e i x
  secants : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
    dist (e i x) (e i y) ≤ L * dist x y

set_option maxHeartbeats 1500000 in
theorem projected_charts {κ ε : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ) (hε : 0 < ε)
    (he : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
      dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y)
    (s : Finset (Fin P.count)) :
    ∃ e, Progress P S s ((1+2*(((d+1 : ℕ) : ℝ)*κ))^s.card*ε) e := by
  let V := ClosedFaces.ofPresentation P
  let Q := fun (i : Fin S.mesh.n) (f : E d → E d) => Good P q (S.mesh.T i).refCell f
  have hbase (i : Fin S.mesh.n) : Q i (Prism.referenceSecant S.mesh i) := by
    have hc : Convex ℝ (S.mesh.T i).refCell := by rw [S.mesh.refSimplex]; exact convex_convexHull ℝ _
    exact affine P q (Host.chart_ref_compact (S.mesh.T i)) hc (Prism.referenceSecant S.mesh i)
  have hstep : ClosedFaces.Advances V S Q := fun a i e g hg h => projected_cell P S a i e g hg h
  obtain ⟨e,H⟩ := ClosedFaces.projected_charts V S Q hbase hstep hk hs hε he s
  exact ⟨e,H.coherent,H.vertices,H.fixed,H.interior,H.charts,H.secants⟩

set_option maxHeartbeats 1800000 in
/-- Choose the smallness scale before the subdivision. All original
pieces, including repetitions, are charged in the amplification factor. -/
theorem projected_change {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision P.realization.toRegularRealization.toFixedRealization,
      RefShape S.mesh κ → S.mesh.maxDiameter ≤ h →
      ∃ Z : RegularChange Ω, ∃ g : Fin S.mesh.n → E d → E d,
        (∀ i, Good P q (S.mesh.T i).refCell (g i)) ∧
        (∀ i, ∀ x ∈ (S.mesh.T i).refCell,
          g i x = (S.mesh.T i).forward x + Z.displacement ((S.mesh.T i).forward x)) ∧
        ∀ i, Disjoint (S.mesh.T i).cell (frontier (Ω : Set (E d))) →
          EqOn (g i) (Prism.referenceSecant S.mesh i) (S.mesh.T i).refCell := by
  let R := P.realization.toRegularRealization.toFixedRealization
  let K := ((d+1 : ℕ) : ℝ)*κ
  let D := FixedChart.commonChartBound R
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < D := FixedChart.commonChartBound_pos R
  let B := (1+2*K)^P.count
  have hB : 0 < B := by unfold B; positivity
  let a : ℝ := (1/2)/(B*(K+1)*D)
  have ha : 0 < a := by unfold a; positivity
  have hc (i) (x) (hx : x ∈ (R.mesh.T i).refCell) : ContDiffAt ℝ 1 (R.mesh.T i).forward x := by
    let V := P.realization.regularCell i
    have h := V.regular.contDiffAt (V.neighborhood_open.mem_nhds (V.contains hx))
    simpa only [Nat.cast_one] using h
  filter_upwards [error_on_fine R hc hk ha] with h hb
  intro S hs hm
  obtain ⟨e,H⟩ := projected_charts P S hk hs (mul_pos (add_pos hK zero_lt_one) ha)
    (hb S hs hm) Finset.univ
  have hz : ∀ x ∉ (Ω : Set (E d)), displacement S.mesh e x = 0 := by
    refine BoundaryProjection.outside S.mesh e H.coherent S.faceToFace S.compatible S.boundaryFitted ?_
    intro i x hx hy
    rw [← P.cover] at hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hy
    exact H.fixed b (Finset.mem_univ b) i x ⟨hx,hb⟩
  have hl : LipschitzWith (1/2 : ℝ≥0) (displacement S.mesh e) := by
    refine BoundaryProjection.small S.realization e H.coherent hz ?_
    intro i x hx y hy
    have hi := (S.mesh.T i).mapsInverse hx
    have hj := (S.mesh.T i).mapsInverse hy
    have hu := (div_le_iff₀ (S.common_biLipschitz i).1).mp
      ((S.common_biLipschitz i).2 _ hi _ hj).1
    rw [(S.mesh.T i).rightInverse hx,(S.mesh.T i).rightInverse hy,mul_comm (dist x y)] at hu
    have he := H.secants i _ hi _ hj
    rw [Finset.card_univ,Fintype.card_fin] at he
    have hcoef : 0 < B*((K+1)*a) := mul_pos hB (mul_pos (add_pos hK zero_lt_one) ha)
    calc
      _ ≤ B*((K+1)*a)*dist ((S.mesh.T i).inverse x) ((S.mesh.T i).inverse y) := he
      _ ≤ B*((K+1)*a)*(D*dist x y) := mul_le_mul_of_nonneg_left hu hcoef.le
      _ = (1/2:ℝ)*dist x y := by
        unfold a
        field_simp [hB.ne',hD.ne',(add_pos hK zero_lt_one).ne'] <;> ring
  choose g hg hrep using H.charts
  refine ⟨⟨displacement S.mesh e,hl,hz⟩,g,hg,?_,?_⟩
  · intro i x hx
    exact (hrep i x hx).trans (congrArg ((S.mesh.T i).forward x + ·)
      (displacement_chart S.mesh e H.coherent S.faceToFace S.compatible i hx).symm)
  · intro i hi x hx
    rw [hrep i x hx,H.interior i hi x hx,error]
    abel

end RitzPk.Completion.Public.PolynomialHistory.FaceJet
