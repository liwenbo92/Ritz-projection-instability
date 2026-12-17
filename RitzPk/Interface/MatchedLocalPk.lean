import RitzPk.Polynomial.FaceTrace
import RitzPk.Polynomial.DerivativeDegree
import RitzPk.Analysis.FullAffinePk
import RitzMain.Realization.PhysicalNodalGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal BigOperators
variable {d : ℕ} {ι : Type*}

/-- No outer trace constraint and no suppressed polynomial mode. -/
def matchedLocalPk (degree : ι → ℕ) (cells : ι → Set (E d)) :
    Submodule ℝ (∀ i, totalDegreeSpace d (degree i)) where
  carrier := {p | ∀ i j x, x ∈ cells i → x ∈ cells j → (p i).val x = (p j).val x}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    intro i j x hi hj
    change (p i).val x + (q i).val x = (p j).val x + (q j).val x
    rw [hp i j x hi hj, hq i j x hi hj]
  smul_mem' r p hp := by
    intro i j x hi hj
    change r * _ = r * _
    rw [hp i j x hi hj]

/-- The Dirichlet-type supported subspace used for interior insertion.
The support region is given explicitly, and must be compactly inside the
actual open host when constructing H01. No free probe is put in this space. -/
def supportedMatchedPk (degree : ι → ℕ) (cells : ι → Set (E d)) (K : Set (E d)) :
    Submodule ℝ (matchedLocalPk degree cells) where
  carrier := {p | ∀ i x, x ∈ cells i → x ∉ K → (p.val i).val x = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    intro i x hi hx
    change (p.val i).val x + (q.val i).val x = 0
    rw [hp i x hi hx, hq i x hi hx, add_zero]
  smul_mem' r p hp := by
    intro i x hi hx
    change r * _ = 0
    rw [hp i x hi hx, mul_zero]

theorem matchedLocalPk_finiteDimensional [Fintype ι] (degree : ι → ℕ) (cells : ι → Set (E d)) :
    FiniteDimensional ℝ (matchedLocalPk degree cells) := by
  letI (i : ι) := totalDegreeSpace_finiteDimensional d (degree i)
  infer_instance

/-- The actual glued scalar function, with zero outside the finite union.
It is continuous ON the union for matching data. Global continuity needs
an extra exterior compatibility condition, supplied below by support. -/
def gluedPk {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) (x : E d) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ cells i then (p.val h.choose).val x else 0

theorem gluedPk_on_cell {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) (i : ι) : EqOn (gluedPk p) (p.val i).val (cells i) := by
  classical
  intro x hx
  unfold gluedPk
  split_ifs with h
  · exact p.property h.choose i x h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

theorem gluedPk_zero_outside_union {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) {x : E d} (hx : x ∉ ⋃ i, cells i) : gluedPk p x = 0 := by
  classical
  unfold gluedPk
  split_ifs with h
  · exact (hx (mem_iUnion.mpr ⟨h.choose,h.choose_spec⟩)).elim
  · rfl

theorem gluedPk_zero_outside_support {degree : ι → ℕ} {cells : ι → Set (E d)}
    {K : Set (E d)} (p : supportedMatchedPk degree cells K) {x : E d} (hx : x ∉ K) :
    gluedPk (p : matchedLocalPk degree cells) x = 0 := by
  classical
  unfold gluedPk
  split_ifs with h
  · exact p.property h.choose x h.choose_spec hx
  · rfl

variable [Fintype ι]

theorem gluedPk_continuousOn_union {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hclosed : ∀ i, IsClosed (cells i)) (p : matchedLocalPk degree cells) :
    ContinuousOn (gluedPk p) (⋃ i, cells i) := by
  apply (locallyFinite_of_finite cells).continuousOn_iUnion hclosed
  intro i
  exact (totalDegree_contDiff (p.val i).property).continuous.continuousOn.congr (gluedPk_on_cell p i)

theorem gluedPk_supported_continuous {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hclosed : ∀ i, IsClosed (cells i)) (Q : TopologicalSpace.Opens (E d))
    (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i) {K : Set (E d)} (hKQ : K ⊆ (Q : Set (E d)))
    (p : supportedMatchedPk degree cells K) : Continuous (gluedPk (p : matchedLocalPk degree cells)) := by
  let U := ⋃ i, cells i
  have hcl : IsClosed U := (locallyFinite_of_finite cells).isClosed_iUnion hclosed
  have hcov : U ∪ (Q : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Q : Set (E d))
    · exact Or.inl (hcover hx)
    · exact Or.inr hx
  rw [← continuousOn_univ, ← hcov, continuousOn_union_iff_of_isClosed hcl Q.isOpen.isClosed_compl]
  refine ⟨gluedPk_continuousOn_union hclosed _, (continuousOn_const (c := (0 : ℝ))).congr ?_⟩
  intro x hx
  exact gluedPk_zero_outside_support p (fun hk => hx (hKQ hk))

theorem gluedPk_lipschitz_of_continuous {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (p : matchedLocalPk degree cells)
    (hc : Continuous (gluedPk p)) :
    ∃ C : ℝ≥0, LipschitzWith C (gluedPk p) := by
  classical
  have hbound (i : ι) := (hcompact i).isBounded.exists_pos_norm_le
  choose R hR hRi using hbound
  let B : ℝ := 1 + ∑ i, R i
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => (hR i).le))
  let b : ContDiffBump (0 : E d) := ⟨B,B+1,hB,by linarith⟩
  have hone (i : ι) (x : E d) (hx : x ∈ cells i) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ B
    have hle : R i ≤ ∑ j, R j := Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ i)
    linarith [hRi i x hx]
  let a : Option ι → E d → ℝ
    | none => 0
    | some i => fun x => b x * (p.val i).val x
  have hLip (i : Option ι) : ∃ C : ℝ≥0, LipschitzWith C (a i) := by
    cases i with
    | none => exact ⟨0, by change LipschitzWith 0 (fun _ : E d => (0 : ℝ)); exact LipschitzWith.const' _⟩
    | some i =>
      have hs : HasCompactSupport (a (some i)) := b.hasCompactSupport.mul_right
      have hdiff : ContDiff ℝ 1 (a (some i)) := (b.contDiff : ContDiff ℝ 1 (b : E d → ℝ)).mul
        ((totalDegree_contDiff (p.val i).property).of_le (by simp))
      exact ContDiff.lipschitzWith_of_hasCompactSupport hs hdiff (by simp)
  choose L hL using hLip
  let C := ∑ i, L i
  have hLc (i : Option ι) : LipschitzWith C (a i) :=
    (hL i).weaken (Finset.single_le_sum (fun j _ => (show (0 : ℝ≥0) ≤ L j from zero_le)) (Finset.mem_univ i))
  have hselect : ∀ x ∈ (univ : Set (E d)), ∃ i, gluedPk p x = a i x := by
    intro x hx
    by_cases hex : ∃ i, x ∈ cells i
    · obtain ⟨i,hi⟩ := hex
      refine ⟨some i, ?_⟩
      rw [gluedPk_on_cell p i hi]
      simp [a,hone i x hi]
    · refine ⟨none, ?_⟩
      exact gluedPk_zero_outside_union _ (fun h => hex (mem_iUnion.mp h))
  have hlip := RitzMain.Geometry.Suspension.finiteScalarSelection_lipschitzOn_convex
    (a := a) (convex_univ : Convex ℝ (univ : Set (E d))) hc.continuousOn hLc hselect
  exact ⟨C,lipschitzOnWith_univ.mp hlip⟩

theorem gluedPk_supported_lipschitz {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (Q : TopologicalSpace.Opens (E d))
    (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i) {K : Set (E d)} (hKQ : K ⊆ (Q : Set (E d)))
    (p : supportedMatchedPk degree cells K) :
    ∃ C : ℝ≥0, LipschitzWith C (gluedPk (p : matchedLocalPk degree cells)) :=
  gluedPk_lipschitz_of_continuous hcompact _
    (gluedPk_supported_continuous (fun i => (hcompact i).isClosed) Q hcover hKQ p)

/-- Zero exterior trace on the whole patch, without requiring the support
of the dual to stay strictly away from the patch boundary. The ambient
open Ω contains the compact patch. This gives actual zero extension into Ω;
local H01 on the patch itself still requires its own boundary argument. -/
theorem exists_ambient_H01_of_boundaryZeroMatchedPk {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (Ω : TopologicalSpace.Opens (E d))
    (Q : TopologicalSpace.Opens (E d)) (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i)
    (hinside : (⋃ i, cells i) ⊆ (Ω : Set (E d)))
    (p : matchedLocalPk degree cells)
    (hzero : ∀ i x, x ∈ cells i → x ∉ (Q : Set (E d)) → (p.val i).val x = 0) :
    ∃ u : H01 Ω, (H01_value Ω u : E d → ℝ) =ᵐ[volume] gluedPk p ∧
      (∀ᵐ x ∂volume, x ∉ ⋃ i, cells i → H01_gradient Ω u x = 0) := by
  let p' : supportedMatchedPk degree cells (Q : Set (E d)) := ⟨p,hzero⟩
  have hc := gluedPk_supported_continuous (fun i => (hcompact i).isClosed) Q hcover
    (subset_refl _) p'
  obtain ⟨L,hL⟩ := gluedPk_lipschitz_of_continuous hcompact p hc
  let U := ⋃ i, cells i
  have hU : IsCompact U := isCompact_iUnion hcompact
  have hs : tsupport (gluedPk p) ⊆ U := by
    apply closure_minimal _ hU.isClosed
    intro x hx
    by_contra h
    exact hx (gluedPk_zero_outside_union p h)
  obtain ⟨u,hu,hg⟩ := exists_H01_of_compactLipschitz hL
    (hU.of_isClosed_subset isClosed_closure hs) Ω (hs.trans hinside)
  refine ⟨u,hu,?_⟩
  filter_upwards [hg] with x hx hnot
  rw [hx]
  simp [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hnot (hs h))]

/-- An actual supported H01 element, including its weak-gradient graph.
This is forward assembly of all matched supported polynomial tuples. -/
theorem exists_H01_of_supportedMatchedPk {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (Q : TopologicalSpace.Opens (E d))
    (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i) {K : Set (E d)}
    (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (E d)))
    (p : supportedMatchedPk degree cells K) :
    ∃ u : H01 Q,
      (H01_value Q u : E d → ℝ) =ᵐ[volume] gluedPk (p : matchedLocalPk degree cells) ∧
      (H01_gradient Q u : E d → E d) =ᵐ[volume] gradient (gluedPk (p : matchedLocalPk degree cells)) := by
  obtain ⟨C,hC⟩ := gluedPk_supported_lipschitz hcompact Q hcover hKQ p
  have hs : tsupport (gluedPk (p : matchedLocalPk degree cells)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (gluedPk_zero_outside_support p h)
  exact exists_H01_of_compactLipschitz hC (hK.of_isClosed_subset isClosed_closure hs) Q (hs.trans hKQ)

theorem exists_fullAffineP_of_supportedMatchedPk {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (Q Ω : TopologicalSpace.Opens (E d)) (hQΩ : Q ≤ Ω)
    (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i) {K : Set (E d)}
    (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (E d)))
    (p : supportedMatchedPk degree cells K) {τ : Type*} (globalDegree : τ → ℕ) (globalCells : τ → Set (E d))
    (hcell : ∀ t, MeasurableSet (globalCells t)) (hbounded : ∀ t, Bornology.IsBounded (globalCells t))
    (hcompatible : ∀ t, (∃ i, globalCells t ⊆ cells i ∧ degree i ≤ globalDegree t) ∨ Disjoint (globalCells t) K) :
    ∃ u : fullAffineP Ω globalDegree globalCells hcell hbounded,
      (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume] gluedPk (p : matchedLocalPk degree cells) := by
  obtain ⟨v,hv,_⟩ := exists_H01_of_supportedMatchedPk hcompact Q hcover hK hKQ p
  let u := H01_inclusion hQΩ v
  have hu : (H01_value Ω u : E d → ℝ) =ᵐ[volume] gluedPk (p : matchedLocalPk degree cells) := by
    rw [show H01_value Ω u = H01_value Q v from H01_inclusion_value hQΩ v]
    exact hv
  have hmem : u ∈ fullAffineP Ω globalDegree globalCells hcell hbounded := by
    apply (mem_fullAffineP_iff Ω globalDegree globalCells hcell hbounded u).mpr
    intro t
    rcases hcompatible t with ⟨i,hsub,hdeg⟩ | hdisj
    · obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp
        (totalDegreeSpace_mono hdeg ((p : matchedLocalPk degree cells).val i).property)
      refine ⟨c, ?_⟩
      rw [hc]
      filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem (hcell t)] with x hx hxt
      exact hx.trans (gluedPk_on_cell (p : matchedLocalPk degree cells) i (hsub hxt))
    · refine ⟨0, ?_⟩
      filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem (hcell t)] with x hx hxt
      have hxK : x ∉ K := fun h => (Set.disjoint_left.mp hdisj) hxt h
      rw [hx,gluedPk_zero_outside_support p hxK]
      simp [evalPolynomial]
  exact ⟨⟨u,hmem⟩,hu⟩

/-- Boundary-touching supported dual, assembled in the actual global trial
space. Exterior cells may meet the closed patch along its boundary;
they must miss its open part, not the entire closed support. -/
theorem exists_fullAffineP_of_boundaryZeroMatchedPk {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (Ω Q : TopologicalSpace.Opens (E d))
    (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i) (hinside : (⋃ i, cells i) ⊆ (Ω : Set (E d)))
    (p : matchedLocalPk degree cells)
    (hzero : ∀ i x, x ∈ cells i → x ∉ (Q : Set (E d)) → (p.val i).val x = 0)
    {τ : Type*} (globalDegree : τ → ℕ) (globalCells : τ → Set (E d))
    (hcell : ∀ t, MeasurableSet (globalCells t)) (hbounded : ∀ t, Bornology.IsBounded (globalCells t))
    (hcompatible : ∀ t, (∃ i, globalCells t ⊆ cells i ∧ degree i ≤ globalDegree t) ∨
      Disjoint (globalCells t) (Q : Set (E d))) :
    ∃ u : fullAffineP Ω globalDegree globalCells hcell hbounded,
      (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume] gluedPk p ∧
      (∀ᵐ x ∂volume, x ∉ ⋃ i, cells i → H01_gradient Ω (u : H01 Ω) x = 0) := by
  obtain ⟨u,hu,hg⟩ := exists_ambient_H01_of_boundaryZeroMatchedPk hcompact Ω Q hcover hinside p hzero
  let p' : supportedMatchedPk degree cells (Q : Set (E d)) := ⟨p,hzero⟩
  have hmem : u ∈ fullAffineP Ω globalDegree globalCells hcell hbounded := by
    apply (mem_fullAffineP_iff Ω globalDegree globalCells hcell hbounded u).mpr
    intro t
    rcases hcompatible t with ⟨i,hsub,hdeg⟩ | hdisj
    · obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp (totalDegreeSpace_mono hdeg (p.val i).property)
      refine ⟨c,?_⟩
      rw [hc]
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (hcell t)] with x hx hxt
      exact hx.trans (gluedPk_on_cell p i (hsub hxt))
    · refine ⟨0,?_⟩
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (hcell t)] with x hx hxt
      have hxQ : x ∉ (Q : Set (E d)) := fun h => (Set.disjoint_left.mp hdisj) hxt h
      rw [hx,show gluedPk p x = 0 from gluedPk_zero_outside_support p' hxQ]
      simp [evalPolynomial]
  exact ⟨⟨u,hmem⟩,hu,hg⟩

end RitzPk
