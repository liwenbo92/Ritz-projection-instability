import RitzPk.Interface.FullFieldSobolev
import RitzPk.Geometry.PhysicalSimilarity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Distributions

variable {d : ℕ} {ι : Type*} [Fintype ι]
  {D : TopologicalSpace.Opens (E d)} {cells : ι → Set (E d)}

/-- Transport the actual convex cell cover, including its open-domain
identity, by an arbitrary nonzero similarity. -/
def affineSimilarityCover (G : ConvexCellCover D cells)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0) :
    ConvexCellCover (similarityImageOpen e c hr D)
      (fun i => similarityMap e c r '' cells i) where
  cellCompact i := (G.cellCompact i).image (similarityMap_continuous e c r)
  cellConvex i := (G.cellConvex i).affine_image (similarityAffine e c r)
  cellInterior i := by
    change (interior ((similarityHomeomorph e c hr) '' cells i)).Nonempty
    rw [← (similarityHomeomorph e c hr).image_interior]
    exact (G.cellInterior i).image _
  unionConvex := by
    rw [← Set.image_iUnion]
    exact G.unionConvex.affine_image (similarityAffine e c r)
  unionInterior := by
    rw [← Set.image_iUnion]
    change (interior ((similarityHomeomorph e c hr) '' (⋃ i, cells i))).Nonempty
    rw [← (similarityHomeomorph e c hr).image_interior]
    exact G.unionInterior.image _
  domain_eq := by
    change similarityMap e c r '' (D : Set (E d)) = _
    rw [G.domain_eq, ← Set.image_iUnion]
    exact (similarityHomeomorph e c hr).image_interior _

/-- The same complete matched tuple is transported; its zero value on
the whole actual frontier is proved through the homeomorphism. -/
def affineBoundarySimilarity (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (degree : ι → ℕ) :
    boundaryZeroMatchedPk D degree cells →ₗ[ℝ]
      boundaryZeroMatchedPk (similarityImageOpen e c hr D) degree
        (fun i => similarityMap e c r '' cells i) where
  toFun p := ⟨similarityMatchedEquiv e c hr degree cells p.val, by
    intro i x hi hx
    change x ∈ frontier ((similarityHomeomorph e c hr) '' (D : Set (E d))) at hx
    rw [← (similarityHomeomorph e c hr).image_frontier] at hx
    have hfront : similarityInv e c r x ∈ frontier (D : Set (E d)) :=
      (similarityInv_mem_image e c hr).mp hx
    exact p.property i _ ((similarityInv_mem_image e c hr).mp hi) hfront⟩
  map_add' p q := Subtype.ext (map_add _ p.val q.val)
  map_smul' a p := Subtype.ext (map_smul _ a p.val)

/-- H01 membership is constructed by whole-frontier-zero assembly on
the actual image cover. This map retains every original polynomial mode. -/
def affineSimilarityFullPk (G : ConvexCellCover D cells)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) :
    G.fullSpace degree →ₗ[ℝ] (affineSimilarityCover G e c hr).fullSpace degree :=
  ((affineSimilarityCover G e c hr).fullBoundaryEquiv degree).symm.toLinearMap.comp
    ((affineBoundarySimilarity e c hr degree).comp (G.fullBoundaryEquiv degree).toLinearMap)

theorem affineSimilarityFullPk_cellRep (G : ConvexCellCover D cells)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) (z : G.fullSpace degree) (i : ι) :
    H01_value (similarityImageOpen e c hr D)
        (affineSimilarityFullPk G e c hr degree z : H01 _) =ᵐ[
        volume.restrict (similarityMap e c r '' cells i)]
      ((similarityMatchedEquiv e c hr degree cells
        (G.restrict degree z).val).val i).val :=
  (affineSimilarityCover G e c hr).assemble_cellRep degree
    (affineBoundarySimilarity e c hr degree (G.restrict degree z)) i

/-- The physically compensated dual is assembled as an actual full-space
member. The exponent 2-d is represented by a reciprocal, never by natural
subtraction in the wrong direction. -/
def affineCompensatedSimilarity (G : ConvexCellCover D cells)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) (z : G.fullSpace degree) :
    (affineSimilarityCover G e c hr).fullSpace degree :=
  (affineSimilarityCover G e c hr).assemble degree
    ((r^(d-2))⁻¹ • affineBoundarySimilarity e c hr degree (G.restrict degree z))

theorem affineCompensatedSimilarity_cellRep (G : ConvexCellCover D cells)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) (z : G.fullSpace degree) (i : ι) :
    H01_value (similarityImageOpen e c hr D)
        (affineCompensatedSimilarity G e c hr degree z : H01 _) =ᵐ[
        volume.restrict (similarityMap e c r '' cells i)]
      (((r^(d-2))⁻¹ • similarityMatchedEquiv e c hr degree cells
        (G.restrict degree z).val).val i).val :=
  (affineSimilarityCover G e c hr).assemble_cellRep degree
    ((r^(d-2))⁻¹ • affineBoundarySimilarity e c hr degree (G.restrict degree z)) i

/-- The free polynomial/Sobolev reaction is a literal finite sum. The
probe carries no boundary-zero or H01 condition on the local domain. -/
def affineFreePairing (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree cells) (z : H01 D) : ℝ :=
  ∑ i, ∫ x in cells i, inner ℝ (gradient (p.val i).val x) (H01_gradient D z x)

theorem affineFreePairing_eq_matchedEnergy (G : ConvexCellCover D cells)
    (degree : ι → ℕ) (p : matchedLocalPk degree cells) (z : G.fullSpace degree) :
    affineFreePairing degree cells p (z : H01 D) =
      matchedEnergy p (G.restrict degree z).val := by
  unfold affineFreePairing matchedEnergy
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a, ha⟩ := (mem_totalDegreeSpace_iff
    (((G.restrict degree z).val).val i).val).mp (((G.restrict degree z).val).val i).property
  have hg := H01_gradient_eq_polynomialGradient_on_convex D (z : H01 D)
    (cells i) (G.cellConvex i) a (by rw [ha]; exact G.restrict_cellRep degree z i)
  rw [ha] at hg
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx]

/-- Exact compensation preserves the estimate against every free image
probe. Actual H01 membership of the image dual has already been built. -/
theorem affineCompensatedSimilarity_freeReaction (hd : 2 ≤ d)
    (G : ConvexCellCover D cells) (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : 0 < r) (degree : ι → ℕ) (z : G.fullSpace degree) (C : ℝ)
    (hreact : ∀ p : matchedLocalPk degree cells, ∀ B : ℝ, 0 ≤ B →
      (∀ i x, x ∈ cells i → |(p.val i).val x| ≤ B) →
        |affineFreePairing degree cells p (z : H01 D)| ≤ C*B) :
    ∀ p : matchedLocalPk degree (fun i => similarityMap e c r '' cells i),
      ∀ B : ℝ, 0 ≤ B →
      (∀ i x, x ∈ similarityMap e c r '' cells i → |(p.val i).val x| ≤ B) →
        |affineFreePairing degree (fun i => similarityMap e c r '' cells i) p
          (affineCompensatedSimilarity G e c hr.ne' degree z).val| ≤ C*B := by
  intro p B hB hp
  rw [affineFreePairing_eq_matchedEnergy (affineSimilarityCover G e c hr.ne') degree p
    (affineCompensatedSimilarity G e c hr.ne' degree z)]
  change |matchedEnergy p
    (((affineSimilarityCover G e c hr.ne').restrict degree
      ((affineSimilarityCover G e c hr.ne').assemble degree
        ((r^(d-2))⁻¹ • affineBoundarySimilarity e c hr.ne' degree
          (G.restrict degree z)))).val)| ≤ C*B
  rw [(affineSimilarityCover G e c hr.ne').restrict_assemble]
  apply similarityMatched_compensated_reaction hd e c hr degree cells G.cellCompact
    (G.restrict degree z).val C ?_ p B hB hp
  intro q A hA hq
  rw [← affineFreePairing_eq_matchedEnergy G degree q z]
  exact hreact q A hA hq

/-- A smooth source is paired with all cell polynomials of the actual
dual, including cells where the source happens to vanish. -/
def affineSmoothPairing (degree : ι → ℕ) (cells : ι → Set (E d))
    (φ : E d → ℝ) (q : matchedLocalPk degree cells) : ℝ :=
  ∑ i, physicalCellEnergy (cells i) φ (q.val i).val

theorem affineSmoothPairing_eq_dirichlet (G : ConvexCellCover D cells)
    (degree : ι → ℕ)
    (hdis : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (φ : TestFunction D ℝ ⊤) (z : H01 D) (q : matchedLocalPk degree cells)
    (hq : ∀ i, H01_value D z =ᵐ[volume.restrict (cells i)] (q.val i).val) :
    affineSmoothPairing degree cells (φ : E d → ℝ) q =
      H01_dirichlet D (H01_test D φ) z := by
  have hsum : affineSmoothPairing degree cells (φ : E d → ℝ) q =
      ∫ x in ⋃ i, cells i,
        inner ℝ (H01_gradient D (H01_test D φ) x) (H01_gradient D z x) := by
    rw [integral_iUnion_ae (fun i => (G.cellCompact i).measurableSet.nullMeasurableSet)
      hdis (gradientL2_inner_integrableOn (H01_gradient D (H01_test D φ))
        (H01_gradient D z) _), tsum_fintype]
    unfold affineSmoothPairing physicalCellEnergy
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨a, ha⟩ := (mem_totalDegreeSpace_iff (q.val i).val).mp (q.val i).property
    have hg := H01_gradient_eq_polynomialGradient_on_convex D z (cells i)
      (G.cellConvex i) a (by rw [ha]; exact hq i)
    rw [ha] at hg
    apply integral_congr_ae
    filter_upwards [hg, ae_restrict_of_ae (testPairLinear_gradient_ae D φ)] with x hx hy
    change inner ℝ (gradient (φ : E d → ℝ) x) (gradient (q.val i).val x) =
      inner ℝ ((testPairLinear D φ).2 x) (H01_gradient D z x)
    rw [hy, hx]
  rw [hsum, H01_dirichlet_eq_integral]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside D z.property).2] with x hx hnot
  have hz : H01_gradient D z x = 0 := hx (fun hxD => hnot (G.domain_subset_union hxD))
  rw [hz, inner_zero_right]

/-- The actual smooth/dual signal survives similarity placement exactly.
The two partition premises concern literal geometric cells; neither is a
desired signal or free-reaction conclusion. -/
theorem affineCompensatedSimilarity_signal (hd : 2 ≤ d)
    (G : ConvexCellCover D cells) (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : 0 < r) (degree : ι → ℕ)
    (hdis : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (himageDis : Pairwise (fun i j => AEDisjoint volume
      (similarityMap e c r '' cells i) (similarityMap e c r '' cells j)))
    (φ : TestFunction D ℝ ⊤) (z : G.fullSpace degree) :
    H01_dirichlet (similarityImageOpen e c hr.ne' D)
      (H01_test _ (similarityTestFunction e c hr.ne' D φ))
      (affineCompensatedSimilarity G e c hr.ne' degree z : H01 _) =
        H01_dirichlet D (H01_test D φ) (z : H01 D) := by
  rw [← affineSmoothPairing_eq_dirichlet (affineSimilarityCover G e c hr.ne') degree
    himageDis _ _ _ (affineCompensatedSimilarity_cellRep G e c hr.ne' degree z),
    ← affineSmoothPairing_eq_dirichlet G degree hdis φ (z : H01 D)
      (G.restrict degree z).val (G.restrict_cellRep degree z)]
  unfold affineSmoothPairing
  apply Finset.sum_congr rfl
  intro i _
  change physicalCellEnergy (similarityMap e c r '' cells i)
      (similarityTransport e c r (φ : E d → ℝ))
      (similarityCompensatedDual e c r (((G.restrict degree z).val).val i).val) = _
  exact similarityTransport_compensated_pairing hd e c hr (G.cellCompact i)
    (φ.contDiff.of_le (by simp))
    ((totalDegree_contDiff (((G.restrict degree z).val).val i).property).of_le (by simp))

end RitzPk.Completion
