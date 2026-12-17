import RitzMain.Realization.TransportedHostCollar
import RitzMain.Geometry.UniformHostSeedFit

/-! A finite compact cover makes the actual collar geometry uniform. -/

set_option autoImplicit false
open Set Metric
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev

variable {d : ℕ}

theorem physicalInradius_topCell_pos [NeZero d]
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (s : simplicialTopCells R) :
    0 < physicalInradius (simplicialTopCellHull R s) := by
  have hint : (interior (simplicialTopCellHull R s)).Nonempty := by
    change (interior (convexHull ℝ (s.val : Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis R s]
    exact affineBasisHull_interior_nonempty _
  obtain ⟨z, hz⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  exact physicalInradius_pos_of_closedBall (simplicialTopCellHull_isCompact R s).isBounded
    (half_pos hr) ((closedBall_subset_ball (half_lt_self hr)).trans hball)

/-- A finite list of finite actual complexes has positive common reference
inradius, bounded diameter and bounded top-cell count. -/
theorem finiteComplexFamily_topCell_bounds [NeZero d] {ι : Type*} [Fintype ι]
    (R : ι → _root_.Geometry.SimplicialComplex ℝ (E d)) (hR : ∀ i, (R i).faces.Finite) :
    ∃ (r M : ℝ) (N : ℕ), 0 < r ∧ 0 < M ∧
      (∀ i, Nat.card (simplicialTopCells (R i)) ≤ N) ∧
      ∀ i (s : simplicialTopCells (R i)),
        r ≤ physicalInradius (simplicialTopCellHull (R i) s) ∧
        Metric.diam (simplicialTopCellHull (R i) s) ≤ M := by
  classical
  letI (i : ι) : Fintype (simplicialTopCells (R i)) := (simplicialTopCells_finite (R i) (hR i)).fintype
  let J := Σ i, simplicialTopCells (R i)
  let rad (j : J) := physicalInradius (simplicialTopCellHull (R j.1) j.2)
  let diam (j : J) := Metric.diam (simplicialTopCellHull (R j.1) j.2)
  let U := insert (1 : ℝ) (Finset.univ.image rad)
  have hU : U.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r := U.min' hU
  let M := 1 + ∑ j : J, diam j
  let N := ∑ i, Nat.card (simplicialTopCells (R i))
  have hr : 0 < r := by
    have h := Finset.min'_mem U hU
    rcases Finset.mem_insert.mp h with h | h
    · simpa only [r, h] using (zero_lt_one : (0 : ℝ) < 1)
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      change rad j = r at hj
      rw [← hj]
      exact physicalInradius_topCell_pos (R j.1) j.2
  have hM : 0 < M := by
    have h : 0 ≤ ∑ j : J, diam j := Finset.sum_nonneg (fun _ _ => Metric.diam_nonneg)
    dsimp only [M]
    linarith
  refine ⟨r, M, N, hr, hM, ?_, ?_⟩
  · intro i
    exact Finset.single_le_sum (f := fun j => Nat.card (simplicialTopCells (R j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i s
    let j : J := ⟨i, s⟩
    have hj : rad j ∈ U := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hM' : diam j ≤ ∑ j' : J, diam j' := Finset.single_le_sum
      (f := diam) (fun _ _ => Metric.diam_nonneg) (Finset.mem_univ j)
    refine ⟨Finset.min'_le U _ hj, ?_⟩
    change diam j ≤ M
    dsimp only [M]
    linarith

/-- Actual top cells are carried bijectively, with cardinalities unchanged. -/
def piecewiseAffineComplexImage_topCellEquiv
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) :
    simplicialTopCells R ≃ simplicialTopCells (piecewiseAffineComplexImage R f hf ha) := by
  let g (s : simplicialTopCells R) : simplicialTopCells (piecewiseAffineComplexImage R f hf ha) :=
    ⟨s.val.image f, ⟨s.val, s.property.1, rfl⟩,
      (Finset.card_image_of_injective s.val hf).trans s.property.2⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext (Finset.image_injective hf (congrArg Subtype.val h))
  · intro t
    obtain ⟨s, hs, hst⟩ := t.property.1
    change s.image f = t.val at hst
    have hcard : s.card = d + 1 := by
      rw [← Finset.card_image_of_injective s hf, hst]
      exact t.property.2
    exact ⟨⟨s, hs, hcard⟩, Subtype.ext hst⟩

def UniformPhysicalCollarBounds (C : _root_.Geometry.SimplicialComplex ℝ (E d))
    (a b : ℝ) (N : ℕ) : Prop :=
  Nat.card (simplicialTopCells C) ≤ N ∧
    ∀ s : simplicialTopCells C,
      a ≤ Metric.diam (simplicialTopCellHull C s) ∧
      Metric.diam (simplicialTopCellHull C s) ≤ b ∧
      a ≤ physicalInradius (simplicialTopCellHull C s) ∧
      Metric.diam (simplicialTopCellHull C s) / physicalInradius (simplicialTopCellHull C s) ≤ b / a

theorem FilledHostCollar.transport_uniformPhysicalCollarBounds [NeZero d]
    {D B : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {b b' : AffineBasis (Fin (d + 1)) ℝ (E d)}
    (T : FilledHostCollar D B b) (F : FixedCoreHostDeformation T.filled D b b')
    (hclosed : IsClosed D.space) {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (N : ℕ)
    (hN : Nat.card (simplicialTopCells T.collar) ≤ N)
    (hshape : ∀ s : simplicialTopCells T.collar,
      r ≤ physicalInradius (simplicialTopCellHull T.collar s) ∧
      Metric.diam (simplicialTopCellHull T.collar s) ≤ M) :
    UniformPhysicalCollarBounds (T.transport F hclosed).collar (r / 2) ((3 / 2 : ℝ) * M) N := by
  let C' := (T.transport F hclosed).collar
  let I := piecewiseAffineComplexImage_topCellEquiv T.collar F.homeo F.homeo.injective
    (F.faceAffine.mono T.collarLe)
  refine ⟨(Nat.card_congr I.symm).trans_le hN, ?_⟩
  intro t
  obtain ⟨s, hs, hst⟩ := t.property.1
  change s.image F.homeo = t.val at hst
  have hcard : s.card = d + 1 := by
    rw [← Finset.card_image_of_injective s F.homeo.injective, hst]
    exact t.property.2
  let s' : simplicialTopCells T.collar := ⟨s, hs, hcard⟩
  obtain ⟨hdlo, hdhi, hrlo⟩ := F.cellBounds s (T.collarLe hs)
  have hne : (convexHull ℝ (s : Set (E d))).Nonempty := by
    obtain ⟨x, hx⟩ := _root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hs
    exact ⟨x, subset_convexHull ℝ _ hx⟩
  have hd : physicalInradius (convexHull ℝ (s : Set (E d))) ≤
      Metric.diam (convexHull ℝ (s : Set (E d))) / 2 :=
    physicalInradius_le_half_diam hne (s.finite_toSet.isCompact_convexHull ℝ).isBounded
  obtain ⟨hrr, hMM⟩ := hshape s'
  change r ≤ physicalInradius (convexHull ℝ (s : Set (E d))) at hrr
  change Metric.diam (convexHull ℝ (s : Set (E d))) ≤ M at hMM
  let S := convexHull ℝ (s.image F.homeo : Set (E d))
  have hEq : simplicialTopCellHull C' t = S := by
    change convexHull ℝ (t.val : Set (E d)) = convexHull ℝ (s.image F.homeo : Set (E d))
    rw [hst]
  change r / 2 ≤ Metric.diam (simplicialTopCellHull C' t) ∧ _
  rw [hEq]
  have hrS : r / 2 ≤ physicalInradius S := by change _ ≤ physicalInradius (convexHull ℝ _); linarith
  have hdS : Metric.diam S ≤ (3 / 2 : ℝ) * M :=
    hdhi.trans (mul_le_mul_of_nonneg_left hMM (by norm_num))
  have hdl : r / 2 ≤ Metric.diam S := by change _ ≤ Metric.diam (convexHull ℝ _); linarith
  refine ⟨hdl, hdS, hrS, ?_⟩
  exact (div_le_div_of_nonneg_right hdS ((half_pos hr).le.trans hrS)).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ (3 / 2 : ℝ) * M) (half_pos hr) hrS)

set_option maxHeartbeats 1500000 in
/-- The finite cover selects the reference templates before any target host.
For each target the output identifies its actual perturbation and collar. -/
theorem exists_finiteCover_fixedCoreCollars [NeZero d]
    (K : Set (Fin (d + 1) → E d)) (hK : IsCompact K)
    (basis : K → AffineBasis (Fin (d + 1)) ℝ (E d)) (hbasis : ∀ p, ⇑(basis p) = p.val)
    (h0 : ∀ p, (0 : E d) ∈ interior (affineBasisHull (basis p)))
    (D B : _root_.Geometry.SimplicialComplex ℝ (E d)) (hDclosed : IsClosed D.space)
    (h0D : (0 : E d) ∈ D.space) (T : ∀ p, FilledHostCollar D B (basis p)) :
    ∃ (centers : Finset K) (ε : K → ℝ) (a b : ℝ) (N : ℕ),
      (∀ p, 0 < ε p) ∧ 0 < a ∧ 0 < b ∧
      ∀ q : K, ∃ p ∈ centers, q.val ∈ ball p.val (ε p) ∧
        ∃ F : FixedCoreHostDeformation (T p).filled D (basis p) (basis q),
          UniformPhysicalCollarBounds ((T p).transport F hDclosed).collar a b N := by
  classical
  have hlocal (p : K) := exists_fixedCoreHostDeformation (T p).filled D (basis p)
    (T p).filledSpace (T p).filledFinite (T p).filledOuter (T p).coreLe (T p).coreInside h0D
  choose ε hε hεloc using hlocal
  let U (p : K) := ball p.val (ε p)
  have hcover : K ⊆ ⋃ p, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hε ⟨x, hx⟩)⟩
  obtain ⟨centers, hcenters⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  obtain ⟨r, M, N, hr, hM, hN, hshape⟩ := finiteComplexFamily_topCell_bounds
    (fun p : centers => (T p.val).collar) (fun p => (T p.val).collarFinite)
  refine ⟨centers, ε, r / 2, (3 / 2 : ℝ) * M, N, hε, half_pos hr, by positivity, ?_⟩
  intro q
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.mp (hcenters q.property)
  have hcoords (i : Fin (d + 1)) : ‖basis q i - basis p i‖ ≤ ε p := by
    rw [congrFun (hbasis q) i, congrFun (hbasis p) i, ← dist_eq_norm]
    exact (dist_le_pi_dist q.val p.val i).trans (mem_ball.mp hpq).le
  obtain ⟨F⟩ := hεloc p (basis q) hcoords (h0 q)
  exact ⟨p, hp, hpq, F, (T p).transport_uniformPhysicalCollarBounds F hDclosed hr hM N
    (hN ⟨p, hp⟩) (hshape ⟨p, hp⟩)⟩

end RitzMain.Geometry.Collar
