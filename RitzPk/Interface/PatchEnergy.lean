import RitzPk.Interface.PolynomialMeshWeld
import RitzPk.Certificates.ReactionBound

/-! Physical polynomial patch action. The kernel theorem below concerns
MATCHED tuples; connectivity of the actual open patch and the full Sobolev
trace description are separate geometric/analytic gates. The local energy
identity uses genuine weak gradients on every cell and AE disjointness. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ENNReal
variable {d : ℕ} {ι : Type*} [Fintype ι]

def matchedEnergy {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p q : matchedLocalPk degree cells) : ℝ :=
  ∑ i, ∫ x in cells i, inner ℝ (gradient (p.val i).val x) (gradient (q.val i).val x)

theorem matchedEnergy_symm {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p q : matchedLocalPk degree cells) : matchedEnergy p q = matchedEnergy q p := by
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply integral_congr_ae
  filter_upwards [] with x
  exact real_inner_comm _ _

theorem matchedEnergy_self_nonneg {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) : 0 ≤ matchedEnergy p p := by
  unfold matchedEnergy
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro x
  exact real_inner_self_nonneg

theorem polynomialGradNormSq_integrableOn {k : ℕ} {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) {S : Set (E d)} (hS : IsCompact S) :
    IntegrableOn (fun x => ‖gradient p x‖ ^ 2) S :=
  ((polynomialGradient_continuous hp).norm.pow 2).continuousOn.integrableOn_compact hS

/-- Zero physical polynomial energy on a full-dimensional compact cell
forces one constant polynomial. The degree lowering and identity theorem
avoid claiming pointwise gradient information directly from L² data. -/
theorem polynomial_constant_of_cellEnergy_zero {k : ℕ} {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) {S : Set (E d)} (hS : IsCompact S)
    (hne : (interior S).Nonempty)
    (hz : (∫ x in S, ‖gradient p x‖ ^ 2) = 0) : ∀ x, p x = p 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x : E d => sq_nonneg ‖gradient p x‖) (polynomialGradNormSq_integrableOn hp hS)).mp hz
  have hg : ∀ᵐ x ∂volume.restrict S, gradient p x = 0 := by
    filter_upwards [hae] with x hx
    change ‖gradient p x‖ ^ 2 = 0 at hx
    have hm : ‖gradient p x‖ * ‖gradient p x‖ = 0 := by simpa only [pow_two] using hx
    exact norm_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)
  have hd (v : E d) : directional v p = 0 := by
    apply totalDegree_eq_of_ae_eq_on_cell (directional_totalDegree_mem v hp)
      (show (0 : E d → ℝ) ∈ totalDegreeSpace d 0 from (totalDegreeSpace d 0).zero_mem)
      hS.isClosed.measurableSet hne
    filter_upwards [hg] with x hx
    change fderiv ℝ p x v = 0
    rw [← inner_gradient_left,hx,inner_zero_left]
  have hzero (x : E d) : fderiv ℝ p x = 0 := by
    ext v
    exact congrFun (hd v) x
  exact totalDegree_constant_of_fderiv_zero_on_open hp isOpen_univ
    (show (univ : Set (E d)).Nonempty from ⟨0,mem_univ _⟩) (fun x _ => hzero x)

/-- The full matched tuple has the common-constant kernel when its actual
matching incidence graph is connected. This algebraic statement does not
claim that contact at vertices proves connectedness of the open patch. -/
theorem matchedEnergy_kernel_constants [Nonempty ι] {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hc : ∀ i, IsCompact (cells i)) (hne : ∀ i, (interior (cells i)).Nonempty)
    (hconnected : ∀ i j : ι, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ cells i ∧ x ∈ cells j) i j)
    (p : matchedLocalPk degree cells) : matchedEnergy p p = 0 ↔
      ∃ c : ℝ, ∀ i x, (p.val i).val x = c := by
  classical
  constructor
  · intro h
    have hz (i : ι) : (∫ x in cells i, ‖gradient (p.val i).val x‖ ^ 2) = 0 := by
      have hnonneg (j : ι) : 0 ≤ ∫ x in cells j,
          inner ℝ (gradient (p.val j).val x) (gradient (p.val j).val x) := by
        apply integral_nonneg
        intro x
        exact real_inner_self_nonneg
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp h i (Finset.mem_univ i)
      simpa only [real_inner_self_eq_norm_sq] using hi
    let c : ι → ℝ := fun i => (p.val i).val 0
    have hconst (i : ι) (x : E d) : (p.val i).val x = c i :=
      polynomial_constant_of_cellEnergy_zero (p.val i).property (hc i) (hne i) (hz i) x
    have hedge : ∀ {i j : ι}, (∃ x, x ∈ cells i ∧ x ∈ cells j) → c i = c j := by
      rintro i j ⟨x,hi,hj⟩
      exact (hconst i x).symm.trans ((p.property i j x hi hj).trans (hconst j x))
    have hall (i j : ι) : c i = c j := by
      induction hconnected i j with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hedge hstep)
    let i₀ : ι := Classical.choice (inferInstance : Nonempty ι)
    exact ⟨c i₀,fun i x => (hconst i x).trans (hall i i₀)⟩
  · rintro ⟨c,hcst⟩
    unfold matchedEnergy
    apply Finset.sum_eq_zero
    intro i hi
    have he : (p.val i).val = fun _ => c := funext (hcst i)
    rw [he]
    simp [gradient]

/-- The local integral is the actual Sobolev energy on the union, not an
algebraic stiffness surrogate. No assumption of global zero boundary for
the probe is made beyond its original ambient H01 membership. -/
theorem matchedEnergy_eq_setIntegral (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p q : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hq : ∀ i, H01_value Ω v =ᵐ[volume.restrict (cells i)] (q.val i).val) :
    matchedEnergy p q = ∫ x in ⋃ i, cells i,
      inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x) := by
  rw [integral_iUnion_ae (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet) hdisjoint
    (gradientL2_inner_integrableOn (H01_gradient Ω u) (H01_gradient Ω v) _), tsum_fintype]
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨a,ha⟩ := (mem_totalDegreeSpace_iff (p.val i).val).mp (p.val i).property
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff (q.val i).val).mp (q.val i).property
  rw [← ha, ← hb]
  exact (polynomial_cell_energy Ω u v (cells i) (hconv i) a b
    (by rw [ha]; exact hp i) (by rw [hb]; exact hq i)).symm

/-- A supported dual allows restriction of the physical pairing to the
patch. The zero-gradient premise concerns the exterior of the union, NOT
the flux across its boundary. -/
theorem matchedEnergy_eq_dirichlet_of_supported (Ω : TopologicalSpace.Opens (E d)) (u z : H01 Ω)
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p q : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hq : ∀ i, H01_value Ω z =ᵐ[volume.restrict (cells i)] (q.val i).val)
    (hz : ∀ᵐ x ∂volume, x ∉ ⋃ i, cells i → H01_gradient Ω z x = 0) :
    matchedEnergy p q = H01_dirichlet Ω u z := by
  rw [matchedEnergy_eq_setIntegral Ω u z hc hconv hdisjoint p q hp hq,H01_dirichlet_eq_integral]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hz] with x hx hxc
  rw [hx hxc,inner_zero_right]

theorem H01_polynomial_abs_le_essentialSup (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    {k : ℕ} {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) {S : Set (E d)}
    (hS : MeasurableSet S) (hclosure : S ⊆ closure (interior S))
    (hfit : interior S ⊆ (Ω : Set (E d)))
    (hrep : H01_value Ω u =ᵐ[volume.restrict S] p)
    (hfinite : physicalEssentialSup Ω u ≠ ⊤) {x : E d} (hx : x ∈ S) :
    |p x| ≤ (physicalEssentialSup Ω u).toReal := by
  let μ := (volume : Measure (E d)).restrict (Ω : Set (E d))
  let M := (physicalEssentialSup Ω u).toReal
  have hbound : ∀ᵐ x ∂μ, ‖H01_value Ω u x‖ ≤ M := by
    have h := enorm_ae_le_eLpNormEssSup (H01_value Ω u) μ
    rw [← eLpNorm_exponent_top] at h
    filter_upwards [h] with y hy
    simpa only [M,physicalEssentialSup,toReal_enorm] using
      (ENNReal.toReal_le_toReal enorm_ne_top hfinite).mpr hy
  have hh : ∀ᵐ y ∂(volume : Measure (E d)), y ∈ interior S → ‖p y‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hbound,
      (ae_restrict_iff' hS).mp hrep] with y hy hrep' hyS
    rw [← hrep' (interior_subset hyS)]
    exact hy (hfit hyS)
  simpa only [Real.norm_eq_abs] using continuous_norm_le_on_closure_of_ae_le_on_open p
    (totalDegree_contDiff hp).continuous isOpen_interior M hh (hclosure hx)

/-- Whole-probe reaction bound transfers to an actual physical pairing.
The source still needs to construct a collar satisfying hreact. -/
theorem matchedReaction_global_bound (Ω : TopologicalSpace.Opens (E d)) (u z : H01 Ω)
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hclosure : ∀ i, cells i ⊆ closure (interior (cells i)))
    (hfit : ∀ i, interior (cells i) ⊆ (Ω : Set (E d)))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p q : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hq : ∀ i, H01_value Ω z =ᵐ[volume.restrict (cells i)] (q.val i).val)
    (hz : ∀ᵐ x ∂volume, x ∉ ⋃ i, cells i → H01_gradient Ω z x = 0)
    (hfinite : physicalEssentialSup Ω u ≠ ⊤) (C : ℝ)
    (hreact : ∀ v : matchedLocalPk degree cells, ∀ M : ℝ, 0 ≤ M →
      (∀ i x, x ∈ cells i → |(v.val i).val x| ≤ M) → |matchedEnergy v q| ≤ C*M) :
    |H01_dirichlet Ω u z| ≤ C * (physicalEssentialSup Ω u).toReal := by
  rw [← matchedEnergy_eq_dirichlet_of_supported Ω u z hc hconv hdisjoint p q hp hq hz]
  apply hreact p _ ENNReal.toReal_nonneg
  intro i x hx
  exact H01_polynomial_abs_le_essentialSup Ω u (p.val i).property (hc i).isClosed.measurableSet
    (hclosure i) (hfit i) (hp i) hfinite hx

end RitzPk
