import RitzPk.Completion.Public.PolynomialSingleEstimates
import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths
import RitzPk.Completion.Geometry.PersistentSiblingBank

/-! Recover the global value and secant estimates from the local
polynomial interpolation errors in the raw reference coordinates.
The piece count and all subdivision levels are absent from the constant.
No path between distinct components is required for far point pairs. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {T : ReconstructedBoundaryReference P}

/-- p is the exponent in the secant budget and q is the interpolation
degree. The same mesh and the complete q-lattice occur in both errors. -/
def ChartSecantsPower (M : MappedMesh Ω) (p q : ℕ) (A h : ℝ) : Prop :=
  ∀ i, ∀ ξ ∈ (M.T i).refCell, ∀ ζ ∈ (M.T i).refCell,
    dist (poly M q i ξ - (M.T i).forward ξ)
      (poly M q i ζ - (M.T i).forward ζ) ≤ A*h^p*dist ξ ζ

/-- A single secant budget b pays both estimates. The fine length h
is a separate factor in the value estimate. -/
def ChartErrorMod (M : MappedMesh Ω) (q : ℕ) (A h b : ℝ) : Prop :=
  (∀ i, ∀ ξ ∈ (M.T i).refCell,
    dist (poly M q i ξ) ((M.T i).forward ξ) ≤ A*h*b) ∧
  ∀ i, ∀ ξ ∈ (M.T i).refCell, ∀ ζ ∈ (M.T i).refCell,
    dist (poly M q i ξ - (M.T i).forward ξ)
      (poly M q i ζ - (M.T i).forward ζ) ≤ A*b*dist ξ ζ

def ChartErrorPower (M : MappedMesh Ω) (p q : ℕ) (A h : ℝ) : Prop :=
  (∀ i, ∀ ξ ∈ (M.T i).refCell,
    dist (poly M q i ξ) ((M.T i).forward ξ) ≤ A*h^(p+1)) ∧ ChartSecantsPower M p q A h

/-- One degree-q node has zero residual. This supplies the value
estimate directly from a secant bound, with the actual diameter. -/
theorem from_node_mod {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (he : ∀ i, ∀ ξ ∈ (S.mesh.T i).refCell, ∀ ζ ∈ (S.mesh.T i).refCell,
      dist (poly S.mesh q i ξ - (S.mesh.T i).forward ξ)
        (poly S.mesh q i ζ - (S.mesh.T i).forward ζ) ≤ A*b*dist ξ ζ) (i : Fin S.mesh.n) (ξ : E d)
    (hξ : ξ ∈ (S.mesh.T i).refCell) :
    dist (poly S.mesh q i ξ) ((S.mesh.T i).forward ξ) ≤
      A*b*FixedChart.commonChartBound R * diam (S.mesh.T i).cell := by
  let basis := CompatibleNodal.referenceBasis S.mesh i
  let a : BaryIndex d q := (massExponentEquiv d q).symm ⟨fun _ => 0,by simp⟩
  let ζ := latticeNode basis a
  have hζ : ζ ∈ (S.mesh.T i).refCell :=
    (CompatibleNodal.referenceBasis_hull S.mesh i).subset (latticeNode_mem basis hq a)
  have hn : poly S.mesh q i ζ = (S.mesh.T i).forward ζ := poly_node S.mesh hq i a
  have hsec := he i ξ hξ ζ hζ
  rw [hn,sub_self,dist_zero_right,← dist_eq_norm] at hsec
  have hL := S.common_biLipschitz i
  have hdist := ((div_le_iff₀ hL.1).mp (hL.2 ξ hξ ζ hζ).1).trans
    (mul_le_mul_of_nonneg_right
      (dist_le_diam_of_mem (S.mesh.T i).compactCell.isBounded
        ((S.mesh.T i).mapsForward hξ) ((S.mesh.T i).mapsForward hζ)) hL.1.le)
  exact hsec.trans
    ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hA.le hb)).trans_eq (by ring))

theorem from_node_power (p : ℕ) {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (he : ChartSecantsPower S.mesh p q A h) (i : Fin S.mesh.n) (ξ : E d)
    (hξ : ξ ∈ (S.mesh.T i).refCell) :
    dist (poly S.mesh q i ξ) ((S.mesh.T i).forward ξ) ≤
      A*h^p*FixedChart.commonChartBound R * diam (S.mesh.T i).cell := by
  exact from_node_mod S hq hA (pow_nonneg hh p) he i ξ hξ

theorem chart_error_of_secants_power (p : ℕ) {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h up : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (hmax : S.mesh.maxDiameter ≤ up*h) (he : ChartSecantsPower S.mesh p q A h) :
    ChartErrorPower S.mesh p q (max A (A*FixedChart.commonChartBound R*up)) h := by
  constructor
  · intro i ξ hξ
    have hl := FixedChart.commonChartBound_pos R
    have hd := (CompatibleNodal.cell_diameter_le_maximum S.mesh i).trans hmax
    calc
      _ ≤ _ := from_node_power p S hq hA hh he i ξ hξ
      _ ≤ A*h^p*FixedChart.commonChartBound R * (up*h) :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hA.le (pow_nonneg hh _)) hl.le)
      _ = (A*FixedChart.commonChartBound R*up)*h^(p+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh _)
  · intro i ξ hξ ζ hζ
    exact (he i ξ hξ ζ hζ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh _)) dist_nonneg)

/-- Pull both endpoints back through one chart, paying the one fixed
inverse Lipschitz constant of the original parent. -/
theorem chart_error_physical_mod {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h b : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (he : ChartErrorMod S.mesh q A h b) :
    (∀ x ∈ closure (Ω : Set (E d)), dist (nodal S.mesh q x) x ≤ A*h*b) ∧
    (∀ i, ∀ x ∈ (S.mesh.T i).cell, ∀ y ∈ (S.mesh.T i).cell,
      dist (nodal S.mesh q x - x) (nodal S.mesh q y - y) ≤
        (A*b*FixedChart.commonChartBound R)*dist x y) := by
  have hchart (i : Fin S.mesh.n) {ξ : E d} (hξ : ξ ∈ (S.mesh.T i).refCell) :
      nodal S.mesh q ((S.mesh.T i).forward ξ) = poly S.mesh q i ξ :=
    nodal_chart S.realization hq i hξ
  constructor
  · intro x hx
    rw [S.mesh.cover] at hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    rw [← FixedChart.forward_image S.mesh i] at hx
    obtain ⟨ξ,hξ,rfl⟩ := hx
    rw [hchart i hξ]
    exact he.1 i ξ hξ
  · intro i x hx y hy
    rw [← FixedChart.forward_image S.mesh i] at hx hy
    obtain ⟨ξ,hξ,rfl⟩ := hx
    obtain ⟨ζ,hζ,rfl⟩ := hy
    rw [hchart i hξ,hchart i hζ]
    have hL := S.common_biLipschitz i
    have hd := (div_le_iff₀ hL.1).mp (hL.2 ξ hξ ζ hζ).1
    exact (he.2 i ξ hξ ζ hζ).trans
      ((mul_le_mul_of_nonneg_left hd (mul_nonneg hA.le hb)).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
theorem glue_errors_mod {p : ℕ} {P : BoundaryPresentation Ω p}
    (T : ReconstructedBoundaryReference P) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision T.realization) (h b : ℝ),
      0 ≤ h → 0 ≤ b → ChartErrorMod S.mesh q A h b → NodalErrorMod S.mesh q C h b := by
  have hc : IsCompact (frontier (Ω : Set (E d))) :=
    T.realization.mesh.bounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  obtain ⟨r,M,hr,hgraphs⟩ := PieceNormal.exists_uniform_lipschitz_boundaryGraphs P.oneSided hc
  have hcharts : HasUniformLipschitzBoundary (Ω : Set (E d)) r M := by
    refine ⟨hr,?_⟩
    intro x hx
    obtain ⟨G,hG,hg⟩ := hgraphs x hx
    exact ⟨G,hG,hg.lipschitzOnWith⟩
  obtain ⟨δ,B,hδ,_,hpath⟩ := Prism.uniform_paths (d := d) r hr M
  let L := FixedChart.commonChartBound T.realization
  let D := diam (closure (Ω : Set (E d)))
  let C := max A (max (A*L*(B : ℝ)) (2*(A*L*D)/(δ : ℝ)))
  have hAC : A ≤ C := le_max_left _ _
  have hC := hA.trans_le hAC
  have hnear : A*L*(B : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hfar : 2*(A*L*D) ≤ C * (δ : ℝ) :=
    (div_le_iff₀ (show (0 : ℝ) < (δ : ℝ) from hδ)).mp
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro S h b hh hb he
  obtain ⟨hv,hs⟩ := chart_error_physical_mod S hq hA hb he
  refine ⟨fun x hx => (hv x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hh) hb),?_⟩
  let g : E d → E d := fun x => nodal S.mesh q x - x
  let cells := fun i : Fin S.mesh.n => (S.mesh.T i).cell
  let K : ℝ≥0 := ⟨A*b*L,mul_nonneg (mul_nonneg hA.le hb)
    (FixedChart.commonChartBound_pos T.realization).le⟩
  have hclosed (i : Fin S.mesh.n) : IsClosed (cells i) := (S.mesh.T i).compactCell.isClosed
  have hcover : closure (Ω : Set (E d)) ⊆ ⋃ i, cells i := S.mesh.cover.subset
  have hpiece (i : Fin S.mesh.n) : LipschitzOnWith K g (cells i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hs i x hx y hy
  have hseg (x y : E d) (hxy : segment ℝ x y ⊆ closure (Ω : Set (E d))) :
      dist (g x) (g y) ≤ (K : ℝ)*dist x y := by
    have hu := Prism.lipschitzOnWith_of_convex_closed_cover cells g
      (convex_segment (𝕜 := ℝ) x y) hclosed (hxy.trans hcover) hpiece
    exact hu.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  intro x hx y hy
  change dist (g x) (g y) ≤ C*b*dist x y
  by_cases hxy : dist x y < (δ : ℝ)
  · calc
      _ ≤ (K : ℝ) * ((B : ℝ) * dist x y) :=
        (hpath Ω.isOpen hcharts x hx y hy hxy).dist_image_le g (C := K) hseg
      _ = (A*L*(B : ℝ))*b*dist x y := by
        change A*b*L * _ = _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnear hb) dist_nonneg
  · have hnorm (z : E d) (hz : z ∈ closure (Ω : Set (E d))) : ‖g z‖ ≤ (A*L*D)*b := by
      rw [S.mesh.cover] at hz
      obtain ⟨i,hz⟩ := mem_iUnion.mp hz
      rw [← FixedChart.forward_image S.mesh i] at hz
      obtain ⟨ξ,hξ,rfl⟩ := hz
      have hchart : nodal S.mesh q ((S.mesh.T i).forward ξ) = poly S.mesh q i ξ :=
        nodal_chart S.realization hq i hξ
      have hin : (S.mesh.T i).cell ⊆ closure (Ω : Set (E d)) := by
        rw [S.mesh.cover]
        exact subset_iUnion (fun j => (S.mesh.T j).cell) i
      have hd : diam (S.mesh.T i).cell ≤ D :=
        Metric.diam_mono hin T.realization.mesh.bounded.closure
      dsimp only [g]
      rw [hchart,← dist_eq_norm]
      calc
        _ ≤ _ := from_node_mod S hq hA hb he.2 i ξ hξ
        _ ≤ A*b*L*D := mul_le_mul_of_nonneg_left hd K.coe_nonneg
        _ = _ := by ring
    have hd : 2*(A*L*D) ≤ C*dist x y :=
      hfar.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hxy) hC.le)
    calc
      _ ≤ ‖g x‖ + ‖g y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ (A*L*D)*b + (A*L*D)*b := add_le_add (hnorm x hx) (hnorm y hy)
      _ = 2*(A*L*D) * b := by ring
      _ ≤ C*dist x y * b := mul_le_mul_of_nonneg_right hd hb
      _ = _ := by ring

theorem chart_error_physical_power (p : ℕ) {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h) (he : ChartErrorPower S.mesh p q A h) :
    (∀ x ∈ closure (Ω : Set (E d)), dist (nodal S.mesh q x) x ≤ A*h^(p+1)) ∧
    (∀ i, ∀ x ∈ (S.mesh.T i).cell, ∀ y ∈ (S.mesh.T i).cell,
      dist (nodal S.mesh q x - x) (nodal S.mesh q y - y) ≤
        (A*h^p*FixedChart.commonChartBound R)*dist x y) := by
  have hm : ChartErrorMod S.mesh q A h (h^p) := by
    simpa only [ChartErrorMod, ChartErrorPower, ChartSecantsPower, pow_succ', mul_assoc] using he
  simpa only [pow_succ', mul_assoc] using chart_error_physical_mod S hq hA (pow_nonneg hh p) hm

set_option maxHeartbeats 1000000 in
theorem glue_errors_power (p : ℕ) {P : BoundaryPresentation Ω p}
    (T : ReconstructedBoundaryReference P) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision T.realization) (h : ℝ),
      0 ≤ h → ChartErrorPower S.mesh p q A h → NodalErrorPower S.mesh p q C h := by
  obtain ⟨C,hC,glue⟩ := glue_errors_mod T hq A hA
  refine ⟨C,hC,?_⟩
  intro S h hh he
  have hm : ChartErrorMod S.mesh q A h (h^p) := by
    simpa only [ChartErrorMod, ChartErrorPower, ChartSecantsPower, pow_succ', mul_assoc] using he
  simpa only [NodalErrorMod, NodalErrorPower, pow_succ', mul_assoc] using
    glue S h (h^p) hh (pow_nonneg hh p) hm

/-- The original one-clock predicates specialize the exponent to q. -/
def ChartSecants (M : MappedMesh Ω) (q : ℕ) (A h : ℝ) : Prop :=
  ChartSecantsPower M q q A h

def ChartError (M : MappedMesh Ω) (q : ℕ) (A h : ℝ) : Prop :=
  ChartErrorPower M q q A h

theorem from_node {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (he : ChartSecants S.mesh q A h) (i : Fin S.mesh.n) (ξ : E d)
    (hξ : ξ ∈ (S.mesh.T i).refCell) :
    dist (poly S.mesh q i ξ) ((S.mesh.T i).forward ξ) ≤
      A*h^q*FixedChart.commonChartBound R * diam (S.mesh.T i).cell :=
  from_node_power q S hq hA hh he i ξ hξ

theorem chart_error_of_secants {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h up : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (hmax : S.mesh.maxDiameter ≤ up*h) (he : ChartSecants S.mesh q A h) :
    ChartError S.mesh q (max A (A*FixedChart.commonChartBound R*up)) h :=
  chart_error_of_secants_power q S hq hA hh hmax he

theorem chart_error_physical {R : FixedRealization Ω} (S : RawSubdivision R)
    (hq : 0 < q) {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h) (he : ChartError S.mesh q A h) :
    (∀ x ∈ closure (Ω : Set (E d)), dist (nodal S.mesh q x) x ≤ A*h^(q+1)) ∧
    (∀ i, ∀ x ∈ (S.mesh.T i).cell, ∀ y ∈ (S.mesh.T i).cell,
      dist (nodal S.mesh q x - x) (nodal S.mesh q y - y) ≤
        (A*h^q*FixedChart.commonChartBound R)*dist x y) :=
  chart_error_physical_power q S hq hA hh he

theorem glue_errors_all (T : ReconstructedBoundaryReference P) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision T.realization) (h : ℝ),
      0 ≤ h → ChartError S.mesh q A h → NodalError S.mesh q C h :=
  glue_errors_power q T hq A hA

theorem glue_errors (T : ReconstructedBoundaryReference P) (hq : 0 < q)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision T.realization) (h : ℝ),
      0 ≤ h → h ≤ 1 → ChartError S.mesh q A h → NodalError S.mesh q C h := by
  obtain ⟨C,hC,hg⟩ := glue_errors_all T hq A hA
  exact ⟨C,hC,fun S h hh _ => hg S h hh⟩

/-- The local target keeps the separate jet requirement for the actual
normalized motion, and uses only chart-wise errors for nodal gluing. -/
def ChartEstimates (T : ReconstructedBoundaryReference P) : Prop :=
  ∀ κ up L : ℝ, 0 < κ → 0 < up → 0 < L →
    ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
        RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
        ChartError S.mesh q A h ∧
          ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I

theorem ChartEstimates.localEstimates (hq : 0 < q) (H : ChartEstimates T) :
    LocalEstimates T := by
  intro κ up L hκ hup hL
  obtain ⟨A,F,I,hA,hF,hI,hlocal⟩ := H κ up L hκ hup hL
  obtain ⟨C,hC,hglobal⟩ := glue_errors_all T hq A hA
  refine ⟨C,F,I,hC,hF,hI,?_⟩
  filter_upwards [hlocal,self_mem_nhdsWithin] with h he hh
  intro S hs hd
  obtain ⟨hc,hj⟩ := he S hs hd
  exact ⟨hglobal S h (le_of_lt (show 0 < h from hh)) hc,hj⟩

/-- One cellwise estimate suffices for both nodal bounds. The jets of
the chosen normalized motion remain a separate conjunct. -/
def RawEstimates (R : FixedRealization Ω) (q : ℕ) : Prop :=
  ∀ κ up L : ℝ, 0 < κ → 0 < up → 0 < L →
    ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision R,
        RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
        ChartSecants S.mesh q A h ∧
          ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I

def SecantEstimates (T : ReconstructedBoundaryReference P) : Prop :=
  RawEstimates T.realization q

theorem SecantEstimates.chartEstimates (hq : 0 < q) (H : SecantEstimates T) :
    ChartEstimates T := by
  intro κ up L hκ hup hL
  obtain ⟨A,F,I,hA,hF,hI,hlocal⟩ := H κ up L hκ hup hL
  refine ⟨max A (A*FixedChart.commonChartBound T.realization*up),F,I,
    hA.trans_le (le_max_left _ _),hF,hI,?_⟩
  filter_upwards [hlocal,self_mem_nhdsWithin] with h he hh
  intro S hs hd
  obtain ⟨hc,hj⟩ := he S hs hd
  exact ⟨chart_error_of_secants S hq hA (le_of_lt (show 0 < h from hh)) hd hc,hj⟩

theorem SecantEstimates.localEstimates (hq : 0 < q) (H : SecantEstimates T) :
    LocalEstimates T := ChartEstimates.localEstimates hq (SecantEstimates.chartEstimates hq H)

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
