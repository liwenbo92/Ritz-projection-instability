import RitzPk.RawSupplyMetric
import RitzPk.Completion.Public.PolynomialTaylor

/-!
# Polynomial data on one supplied mesh

The degree-one case has an empty higher-derivative range. Its Hessian
vanishes for the specified ambient polynomial representative.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Completion Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
open Set Metric

variable {d q : ℕ} {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
  {κ L : ℝ} {b : AffineBasis (Fin (d+1)) ℝ (E d)} {C : ℕ → ℝ}

theorem hessian_zero_of_degree_one {F : E d → E d} (hf : VectorPolynomial 1 F)
    (x : E d) : iteratedFDeriv ℝ 2 F x = 0 := by
  choose c B hB using fun j => (mem_affineFunctions_iff _).mp
    ((totalDegree_one_eq_affine d).le (hf j))
  let A : E d →ₗ[ℝ] E d :=
    { toFun := fun v => WithLp.toLp 2 (fun j => B j v)
      map_add' := by intro u v; ext j; exact map_add (B j) u v
      map_smul' := by intro t v; ext j; exact map_smul (B j) t v }
  have he : F = fun v => WithLp.toLp 2 c + A.toContinuousLinearMap v := by
    funext v
    ext j
    exact (congrFun (hB j) v).symm
  have hD : fderiv ℝ F = fun _ => A.toContinuousLinearMap := by
    funext v
    rw [he]
    exact (A.toContinuousLinearMap.hasFDerivAt.const_add (WithLp.toLp 2 c)).fderiv
  apply norm_eq_zero.mp
  change ‖iteratedFDeriv ℝ (1+1) F x‖ = 0
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one, hD]
  simp

/-- Constants outside the requested range are immaterial. In particular,
order two is assigned zero when the geometry degree is one. -/
def effective (q : ℕ) (C : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 2 ≤ j ∧ j ≤ q then C j else 0

theorem effective_eq {j : ℕ} (hj : 2 ≤ j) (hjq : j ≤ q) : effective q C j = C j :=
  if_pos ⟨hj,hjq⟩

/-- The supplied mesh has its actual reference sets, prescribed
polynomial forward maps, and physical shape. No normalized metric
inequality is among these fields. -/
structure PolynomialLevel (M : MappedMesh D)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (κ : ℝ) (q : ℕ) (C : ℕ → ℝ) : Prop where
  reference : ∀ i, (M.T i).refCell = affineBasisHull b
  shape : M.ShapeBound κ
  faceToFace : M.FaceToFace
  compatible : M.CompatibleMaps
  fitted : M.BoundaryFitted
  polynomial : M.PolynomialGeometry q
  higher : ∀ j : ℕ, 2 ≤ j → j ≤ q → ∀ i x, x ∈ (M.T i).refCell →
    ‖iteratedFDeriv ℝ j (M.T i).forward x‖ ≤ C j * diam (M.T i).cell ^ j

namespace PolynomialLevel
variable (P : PolynomialLevel M b κ q C)

include P in
theorem effective_nonneg (hd : 0 < d) (j : ℕ) : 0 ≤ effective q C j := by
  unfold effective
  split
  · next hj =>
      let i : Fin M.n := ⟨0,M.nPos⟩
      have hi := FixedChart.cell_diameter_pos hd M i
      obtain ⟨x,hx⟩ := M.interiorsNonempty i
      have h := P.higher j hj.1 hj.2 i _ ((M.T i).mapsInverse (interior_subset hx))
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (pow_pos hi _)
  · exact le_rfl

include P in
theorem smooth (i : Fin M.n) : ContDiff ℝ ⊤ (M.T i).forward :=
  VectorPolynomial.smooth (q := q) (P.polynomial i)

include P in
theorem onReference : M.PolynomialGeometryOn q :=
  fun i j => ⟨_,P.polynomial i j, fun _ _ => rfl⟩

include P in
theorem second (hq : 1 ≤ q) (i : Fin M.n) (x : E d) (hx : x ∈ (M.T i).refCell) :
    ‖iteratedFDeriv ℝ 2 (M.T i).forward x‖ ≤ effective q C 2 * diam (M.T i).cell ^ 2 := by
  rcases eq_or_lt_of_le hq with he | h2
  · subst q
    rw [hessian_zero_of_degree_one (P.polynomial i)]
    norm_num [effective]
  · rw [effective_eq le_rfl h2]
    exact P.higher 2 le_rfl h2 i x hx

/-- Any finite order can be used once the lower derivative bound has
been obtained on the closed simplex. -/
def regular (hd : 0 < d) (hL : 0 < L) (i : Fin M.n)
    (hb : CellBounds (M.T i) L) (m : ℕ) : RegularCellExtension (M.T i) m where
  neighborhood := univ
  neighborhood_open := isOpen_univ
  contains := subset_univ _
  regular := ((P.smooth i).of_le le_top).contDiffOn
  nonsingular := by
    intro x hx
    let A := fderiv ℝ (M.T i).forward x
    have hi : Function.Injective A.toLinearMap := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change A v = 0 at hv
      have h : diam (M.T i).cell / L * ‖v‖ ≤ ‖A v‖ := (hb.derivative x hx v).1
      rw [hv, norm_zero] at h
      exact norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right h (div_pos (FixedChart.cell_diameter_pos hd M i) hL))
        (norm_nonneg _))
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap
      ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv,rfl⟩

end PolynomialLevel

/-- A single threshold and metric constant work for all meshes, all
geometry degrees and all supplied constants C. Only the product of the
second-order coefficient and the actual maximum must be small. -/
theorem uniform_threshold (hd : 0 < d) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hκ : 0 < κ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ {C : ℕ → ℝ}
      {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D},
      PolynomialLevel M b κ q C → effective q C 2 * M.maxDiameter ≤ η →
      ∀ i, CellBounds (M.T i) L := by
  obtain ⟨η,L,hη,hL,h⟩ := lemmaD hd b hκ
  refine ⟨η,L,hη,hL,?_⟩
  intro q hq C D M P hsmall i
  apply h _ (P.reference i) (FixedChart.cell_diameter_pos hd M i)
    (P.shape i).1 (P.shape i).2
  · exact fun _ _ => (P.smooth i).contDiffAt.of_le le_top
  intro x hx
  refine (P.second hq i x hx).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (FixedChart.cell_diameter_bounds M i).2 (P.effective_nonneg hd 2)).trans hsmall) diam_nonneg

end RitzPk.RawSupply
