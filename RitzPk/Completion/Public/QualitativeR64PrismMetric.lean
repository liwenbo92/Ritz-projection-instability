import RitzPk.Completion.Public.QualitativeR64Prism
import RitzPk.Completion.Public.StaircaseMetric
import RitzPk.Completion.Public.FlowHeightC2

/-!
# A lower bound for prisms with inherited vertex labels

Subtract one vertical affine term, determined by the repeated column.
The remaining scalar data factor through the unordered base vertices.
Only their uniform bound enters the physical base estimate. This works
with any order induced by a coarser subdivision, including on contacts.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FixedFlowHeight Set Metric
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {F : SurfaceFacet (P := P) Q m} {b : AffineBasis (Fin (d+1)) ℝ (E d)}

/-- The bound on the other vertical coordinates follows from the product
constraint. Only the two extreme heights at the duplicated index matter. -/
theorem PrismMap.scalar_inverse (p : PrismMap F b)
    (φ : E d →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, |φ (b i)| ≤ M) :
    ∃ l : E d →ᵃ[ℝ] ℝ, ∃ t : ℝ, |t| ≤ 2*M ∧
      (∀ i, |l (FixedChart.orderedReferenceBasis (Q.mesh m) F.i i)| ≤ 3*M) ∧
      ∀ x ∈ affineBasisHull b, φ x = l (p.param x).1 + t*(p.param x).2 := by
  let t := φ (b p.high) - φ (b p.low)
  have ht : |t| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hv p.high,hv p.low])
  let v (i : Fin (d+1)) := φ (b i) - t * (p.param (b i)).2
  have hv' (i) : |v i| ≤ 3*M := by
    have hi : (p.param (b i)).2 ∈ Icc (0:ℝ) 1 :=
      (p.maps (subset_convexHull ℝ _ (mem_range_self i))).2
    unfold v
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hi.1]
    have hh := (mul_le_of_le_one_right (abs_nonneg t) hi.2).trans ht
    linarith only [hv i,hh]
  have hn : p.low ≠ p.high := by
    intro h
    have h₀ := p.lower
    rw [h,p.upper] at h₀
    exact one_ne_zero h₀
  have he : v p.high = v p.low := by
    unfold v
    rw [p.upper,p.lower]
    unfold t
    ring
  have hf (i j) (h : p.index i = p.index j) : v i = v j := by
    by_cases hi : i = p.high
    · subst i
      by_cases hj : j = p.high
      · rw [hj]
      rw [p.unique j p.low hj hn (h.symm.trans p.duplicate)]
      exact he
    by_cases hj : j = p.high
    · subst j
      rw [p.unique i p.low hi hn (h.trans p.duplicate)]
      exact he.symm
    exact congrArg v (p.unique i j hi hj h)
  let w (a : Fin (d+1)) := if h : ∃ i, p.index i = a then v h.choose else 0
  have hw (i) : w (p.index i) = v i := by
    have h : ∃ j, p.index j = p.index i := ⟨i,rfl⟩
    unfold w
    rw [dif_pos h]
    exact hf _ _ h.choose_spec
  have hbound (a) : |w a| ≤ 3*M := by
    unfold w
    split
    · exact hv' _
    · rw [abs_zero]; positivity
  let l := nodal (CompatibleNodal.referenceBasis (Q.mesh m) F.i) w
  refine ⟨l,t,ht,?_,?_⟩
  · intro i
    rw [FixedChart.orderedReferenceBasis_apply]
    change |l (CompatibleNodal.referenceBasis (Q.mesh m) F.i
      (FixedChart.physicalVertexPermutation (Q.mesh m) F.i i))| ≤ _
    unfold l
    rw [nodal_vertex]
    exact hbound _
  let a : E d × ℝ →ᵃ[ℝ] ℝ :=
    l.comp (LinearMap.fst ℝ (E d) ℝ).toAffineMap +
      t • (LinearMap.snd ℝ (E d) ℝ).toAffineMap
  have heq : EqOn φ.toLinearMap.toAffineMap (a.comp p.param) (affineBasisHull b) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨i,rfl⟩
    change φ (b i) = l (p.param (b i)).1 + t * (p.param (b i)).2
    unfold l
    rw [p.vertices,nodal_vertex,hw]
    unfold v
    exact (sub_add_cancel _ _).symm
  exact fun _ hx => heq hx

/-- A single constant works for the whole tube class and every legal
prism. Physical ordering enters only as a permutation in the bound
for an affine scalar function on the base simplex. -/
theorem prism_lower_tube (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (L : ℝ≥0) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ a : ℝ, 0 < a ∧ ∀ {m : ℕ} {u : E d → ℝ}, P.TubeHeight u L →
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : PrismMap F b),
      ∀ x ∈ affineBasisHull b, ∀ y ∈ affineBasisHull b,
        a * heightScale m * dist x y ≤
          dist (F.chart u j (p.param x)) (F.chart u j (p.param y)) := by
  let M : ℝ≥0 := Finset.univ.sup (fun i => ‖b i‖₊)
  have hM (i) : ‖b i‖ ≤ (M:ℝ) := show ‖b i‖₊ ≤ M from Finset.le_sup (f := fun j => ‖b j‖₊) (Finset.mem_univ i)
  obtain ⟨K,hK⟩ := scaled_base_bound Q hd (3*M)
  let D := (K:ℝ)+2*(M:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  have hN := P.normalizedConstant_pos L
  have hc : 0 < D*P.normalizedConstant L := mul_pos hD hN
  refine ⟨1/(D*P.normalizedConstant L),div_pos one_pos hc,?_⟩
  intro m u H F j p x hx y hy
  by_cases hxy : x = y
  · subst y
    simp
  obtain ⟨φ,hφ,hφ'⟩ := PrismProxy.norming_projection (η := 1) one_pos (sub_ne_zero.mpr hxy)
  have hv (i) : |φ (b i)| ≤ (M:ℝ) := by
    have h := hφ' (b i) 0
    rw [one_mul,map_zero,dist_zero_right,dist_zero_right,Real.norm_eq_abs] at h
    exact h.trans (hM i)
  obtain ⟨l,t,ht,hl,he⟩ := p.scalar_inverse φ M.coe_nonneg hv
  let X := p.param x
  let Y := p.param y
  have hX : X ∈ F.product := p.maps hx
  have hY : Y ∈ F.product := p.maps hy
  let R := dist (F.place j X) (F.place j Y)
  have hr : 0 ≤ R := dist_nonneg
  have ha : heightScale m * |l X.1-l Y.1| ≤ (K:ℝ)*R := by
    rw [← Real.dist_eq]
    refine (hK m F.i l (by simpa using hl)
      _ (FixedChart.referenceFace_subset _ _ _ hX.1)
      _ (FixedChart.referenceFace_subset _ _ _ hY.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    unfold R
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have htime : heightScale m * |X.2-Y.2| ≤ R := by
    unfold R
    rw [Prod.dist_eq]
    apply le_trans _ (le_max_right _ _)
    change _ ≤ dist (dyadicTime m j.val + X.2*heightScale m)
      (dyadicTime m j.val + Y.2*heightScale m)
    rw [dist_add_left,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (heightScale_pos m),mul_comm]
  have hb : heightScale m * |t*(X.2-Y.2)| ≤ 2*(M:ℝ)*R := by
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul ht htime (mul_nonneg (heightScale_pos m).le (abs_nonneg _)) (by positivity)
  have hdis : dist x y = (l X.1-l Y.1) + t*(X.2-Y.2) := by
    rw [dist_eq_norm,← hφ,one_mul,map_sub,he x hx,he y hy]
    change l X.1 + t * X.2 - (l Y.1 + t * Y.2) = _
    ring
  have hsum : heightScale m * dist x y ≤ D * R := by
    have ht' := (le_abs_self (t*(X.2-Y.2)))
    have hl' := le_abs_self (l X.1-l Y.1)
    rw [hdis,mul_add]
    apply (add_le_add (mul_le_mul_of_nonneg_left hl' (heightScale_pos m).le)
       (mul_le_mul_of_nonneg_left ht' (heightScale_pos m).le)).trans
    unfold D
    simp only [add_mul,one_mul]
    linarith only [ha,hb,hr]
  have hpair := (H.normalized_metric _ (P.normalized_layer_subset m j (F.layer j hX))
    _ (P.normalized_layer_subset m j (F.layer j hY))).1
  have h := hsum.trans (mul_le_mul_of_nonneg_left hpair hD.le)
  rw [← mul_assoc] at h
  rw [mul_assoc,one_div,inv_mul_eq_div,div_le_iff₀ hc,mul_comm _ (D*P.normalizedConstant L)]
  exact h

theorem prism_lower (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ a : ℝ, 0 < a ∧ ∀ {m : ℕ}
      (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : PrismMap F b),
      ∀ x ∈ affineBasisHull b, ∀ y ∈ affineBasisHull b,
        a * heightScale m * dist x y ≤
          dist (F.chart P.height j (p.param x)) (F.chart P.height j (p.param y)) := by
  obtain ⟨a,ha,h⟩ := prism_lower_tube P Q hd P.heightLip b
  refine ⟨a,ha,?_⟩
  intro m F j p
  exact h P.actual_short.tubeHeight F j p

end RitzPk.Completion.Public.QualitativeFlow
