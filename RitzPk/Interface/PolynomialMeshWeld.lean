import RitzPk.Interface.MatchedLocalPk
import RitzMain.Realization.WeakPairMollification
import RitzMain.Analysis.BarycentricStiffness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Logic.Relation
import RitzMain.Analysis.H01Energy

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators NNReal ENNReal
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem polynomialGradient_bound_on_compact {k : ℕ} {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) {S : Set (E d)} (hS : IsCompact S) :
    ∃ C : ℝ≥0, ∀ x ∈ S, ‖gradient p x‖ ≤ (C : ℝ) := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (polynomialGradient_continuous hp).continuousOn
  refine ⟨⟨max 0 C, le_max_left _ _⟩, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_right _ _)

theorem H01_polynomial_mesh_weld (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hclosure : ∀ i, cells i ⊆ closure (interior (cells i)))
    (hcover : ∀ᵐ x : E d ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (p : ∀ i, totalDegreeSpace d (degree i))
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p i).val) :
    ∃ (C : ℝ≥0) (g : E d → ℝ), LipschitzWith C g ∧
      (H01_value Ω u : E d → ℝ) =ᵐ[volume] g ∧
      (∀ i, EqOn g (p i).val (cells i)) ∧
      EqOn g 0 (closure (Ω : Set (E d)))ᶜ := by
  classical
  have hgrad (i : ι) : ∀ᵐ x : E d ∂volume, x ∈ cells i → u.val.2 x = gradient (p i).val x := by
    obtain ⟨c,he⟩ := (mem_totalDegreeSpace_iff (p i).val).mp (p i).property
    have h := H01_gradient_eq_polynomialGradient_on_convex Ω u (cells i) (hconv i) c (by
      rw [he]; exact hp i)
    rw [he] at h
    exact (ae_restrict_iff' (hc i).isClosed.measurableSet).mp h
  have hlocal (i : ι) := polynomialGradient_bound_on_compact (p i).property (hc i)
  choose L hL using hlocal
  let C : ℝ≥0 := ∑ i, L i
  have hLC (i : ι) : L i ≤ C := Finset.single_le_sum (fun j _ => (show (0 : ℝ≥0) ≤ L j from zero_le)) (Finset.mem_univ i)
  have hzero := H01_zero_outside Ω u.property
  have hb : ∀ᵐ x : E d ∂volume, ‖u.val.2 x‖ ≤ (C : ℝ) := by
    filter_upwards [Filter.eventually_all.2 hgrad,hcover,hzero.2] with x hx hcov hz
    by_cases hxΩ : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := hcov hxΩ
      rw [hx i hi]
      exact (hL i x hi).trans (NNReal.coe_le_coe.mpr (hLC i))
    · rw [hz hxΩ,norm_zero]
      exact C.coe_nonneg
  have hb' : ∀ᵐ x : E d ∂volume.restrict (univ : Set (E d)), ‖u.val.2 x‖ ≤ (C : ℝ) := by
    simpa only [Measure.restrict_univ] using hb
  obtain ⟨g,hLip,hg⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen u.val
    (H01_hasWeakGradientL2 Ω u.property) univ isOpen_univ convex_univ hb'
  rw [Measure.restrict_univ] at hg
  refine ⟨C,g,hLip,hg,?_,?_⟩
  · intro i
    have hqg : (H01_value Ω u : E d → ℝ) =ᵐ[volume.restrict (cells i)] g := ae_restrict_of_ae hg
    exact Measure.eqOn_of_ae_eq (hqg.symm.trans (hp i)) hLip.continuous.continuousOn
      (totalDegree_contDiff (p i).property).continuous.continuousOn (hclosure i)
  · have hopen : IsOpen (closure (Ω : Set (E d)))ᶜ := isClosed_closure.isOpen_compl
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E d))) _ hopen
      hLip.continuous.continuousOn continuous_const.continuousOn
    apply (ae_restrict_iff' hopen.measurableSet).mpr
    filter_upwards [hg,hzero.1] with x hx hz hxc
    exact hx.symm.trans (hz fun h => hxc (subset_closure h))

/-- Obtain matching of every global full-space probe, not just functions
in a selected nodal span or probes with zero outer patch trace. -/
theorem exists_matchedLocalPk_of_fullAffineP (Ω : TopologicalSpace.Opens (E d))
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hclosure : ∀ i, cells i ⊆ closure (interior (cells i)))
    (hcover : ∀ᵐ x : E d ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (u : fullAffineP Ω degree cells (fun i => (hc i).isClosed.measurableSet) (fun i => (hc i).isBounded)) :
    ∃ p : matchedLocalPk degree cells, ∀ i,
      H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (cells i)] (p.val i).val := by
  have he := (mem_fullAffineP_iff Ω degree cells _ _ (u : H01 Ω)).mp u.property
  choose c hrep using he
  let p : ∀ i, totalDegreeSpace d (degree i) := fun i => ⟨evalPolynomial (c i),⟨c i,rfl⟩⟩
  obtain ⟨C,g,hLip,hg,hmatch,hzero⟩ := H01_polynomial_mesh_weld Ω (u : H01 Ω) degree cells
    hc hconv hclosure hcover p hrep
  have hm : p ∈ matchedLocalPk degree cells := by
    intro i j x hi hj
    exact (hmatch i hi).symm.trans (hmatch j hj)
  exact ⟨⟨p,hm⟩,hrep⟩

/-- Uniqueness of a matching tuple on full-dimensional cells. -/
theorem matchedLocalPk_unique (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (degree : ι → ℕ) (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hne : ∀ i, (interior (cells i)).Nonempty) (p q : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hq : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (q.val i).val) : p = q := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact totalDegree_eq_of_ae_eq_on_cell (p.val i).property (q.val i).property (hcell i) (hne i)
    ((hp i).symm.trans (hq i))

/-- The unrestricted local restriction to a subcollection of whole global
cells. No zero-boundary requirement is imposed. -/
def restrictMatchedLocalPk {τ : Type*} (degree : ι → ℕ) (cells : ι → Set (E d)) (j : τ → ι) :
    matchedLocalPk degree cells →ₗ[ℝ] matchedLocalPk (degree ∘ j) (cells ∘ j) where
  toFun p := ⟨fun t => p.val (j t), by
    intro s t x hs ht
    exact p.property (j s) (j t) x hs ht⟩
  map_add' p q := by apply Subtype.ext; rfl
  map_smul' c p := by apply Subtype.ext; rfl

theorem restrictMatchedLocalPk_rep (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (degree : ι → ℕ) (cells : ι → Set (E d)) {τ : Type*} (j : τ → ι)
    (p : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val) (t : τ) :
    H01_value Ω u =ᵐ[volume.restrict ((cells ∘ j) t)]
      ((restrictMatchedLocalPk degree cells j p).val t).val := hp (j t)

end RitzPk
