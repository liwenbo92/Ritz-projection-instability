import RitzMain.Realization.PhysicalHostRescaling

/-! A single physical collar per host and literal capped-core replacement at every depth. -/

set_option autoImplicit false
open Set Metric
open scoped Classical Pointwise
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement

variable {m : ℕ}
local notation "e" => E (m + 1)
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ e

theorem physicalPlacedStageComplex_card_topCells (K : Complex) (c : e) (H : ℝ) (hH : 0 < H) :
    Nat.card (simplicialTopCells (physicalPlacedStageComplex K c H hH)) =
      Nat.card (simplicialTopCells K) := by
  let emb := physicalSectionScaleEmbedding c H hH
  let g (s : simplicialTopCells K) : simplicialTopCells (physicalPlacedStageComplex K c H hH) :=
    ⟨s.val.map emb, by
      rw [physicalPlacedStageComplex_faces]
      exact ⟨s.val, s.property.1, rfl⟩,
      by rw [Finset.card_map]; exact s.property.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro s t h
      exact Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
    · intro t
      have ht := t.property.1
      rw [physicalPlacedStageComplex_faces] at ht
      obtain ⟨s, hs, hst⟩ := ht
      change s.map emb = t.val at hst
      have hcard : s.card = (m + 1) + 1 := by
        rw [← Finset.card_map (s := s) emb, hst]
        exact t.property.2
      exact ⟨⟨s, hs, hcard⟩, Subtype.ext hst⟩
  exact Nat.card_congr (Equiv.ofBijective g hg).symm

theorem physicalPlacedStageComplex_uniformCollarBounds (K : Complex) (c : e) (H : ℝ) (hH : 0 < H)
    {a b : ℝ} {N : ℕ} (h : UniformPhysicalCollarBounds K a b N) (ha : 0 < a) :
    UniformPhysicalCollarBounds (physicalPlacedStageComplex K c H hH) (a * H) (b * H) N := by
  refine ⟨(physicalPlacedStageComplex_card_topCells K c H hH).trans_le h.1, ?_⟩
  intro t
  obtain ⟨s, hs, hsc, hHull⟩ :=
    physicalPlacedStageComplex_preimage_fullFace K c H hH t.property.1 t.property.2
  obtain ⟨hdl, hdu, hrlo, hrat⟩ := h.2 ⟨s, hs, hsc⟩
  change a ≤ Metric.diam (convexHull ℝ (s : Set e)) at hdl
  change Metric.diam (convexHull ℝ (s : Set e)) ≤ b at hdu
  change a ≤ physicalInradius (convexHull ℝ (s : Set e)) at hrlo
  have hne : (convexHull ℝ (s : Set e)).Nonempty := by
    obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hs
    exact ⟨z, subset_convexHull ℝ _ hz⟩
  change _ ≤ Metric.diam (convexHull ℝ (t.val : Set e)) ∧ _
  rw [show simplicialTopCellHull (physicalPlacedStageComplex K c H hH) t =
      convexHull ℝ (t.val : Set e) from rfl, hHull]
  have hr := physicalInradius_similarity hne (s.finite_toSet.isCompact_convexHull ℝ).isBounded c H hH
  simp only [physicalSectionScale, diam_similarity _ c H hH, hr]
  have hrat' : (b * H) / (a * H) = b / a := by field_simp [hH.ne', ha.ne']
  have hpos : 0 < physicalInradius (convexHull ℝ (s : Set e)) := ha.trans_le hrlo
  rw [hrat']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_comm a H] using mul_le_mul_of_nonneg_left hdl hH.le
  · simpa only [mul_comm b H] using mul_le_mul_of_nonneg_left hdu hH.le
  · simpa only [mul_comm a H] using mul_le_mul_of_nonneg_left hrlo hH.le
  · calc
      _ = Metric.diam (convexHull ℝ (s : Set e)) / physicalInradius (convexHull ℝ (s : Set e)) := by
        field_simp [hH.ne', hpos.ne']
      _ ≤ _ := hrat

theorem UniformPhysicalCollarBounds.enlarge {K : Complex} {a b a' b' : ℝ} {N : ℕ}
    (h : UniformPhysicalCollarBounds K a b N) (ha' : 0 < a') (hb : 0 ≤ b)
    (hla : a' ≤ a) (hub : b ≤ b') : UniformPhysicalCollarBounds K a' b' N := by
  refine ⟨h.1, fun s => ?_⟩
  obtain ⟨hdlo, hdhi, hrlo, hκ⟩ := h.2 s
  exact ⟨hla.trans hdlo, hdhi.trans hub, hla.trans hrlo, hκ.trans <|
    (div_le_div_of_nonneg_left hb ha' hla).trans (div_le_div_of_nonneg_right hub ha'.le)⟩

set_option maxHeartbeats 2000000 in
/-- The collar is selected once for an actual physical host and kept for all
capped core depths. The core is placed by the literal similarity with scale
`H * ρ` and center `simplexHostCenter b`. -/
theorem exists_physicalHostCappedFillingFamily
    (V : Finset e) (h0 : (0 : e) ∈ interior (convexHull ℝ (V : Set e)))
    (B : Complex) (hBspace : B.space = frontier (convexHull ℝ (V : Set e)))
    (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set e)), (s : Set e) ⊆ G)
    (M : ℕ → Complex) (hMspace : ∀ J, (M J).space = convexHull ℝ (V : Set e))
    (hMfinite : ∀ J, (M J).faces.Finite) (hBM : ∀ J, B ≤ M J)
    (q : ℕ → ℝ) (hq : ∀ J, 0 < q J ∧ q J ≤ 1)
    (aC bC κC : ℝ) (haC : 0 < aC) (hbC : 0 < bC)
    (hMdiam : ∀ J s, s ∈ (M J).faces → s.card = (m + 1) + 1 →
      aC * q J ≤ Metric.diam (convexHull ℝ (s : Set e)) ∧
      Metric.diam (convexHull ℝ (s : Set e)) ≤ bC)
    (hMshape : ∀ J, fullFacePhysicalShapeBound (m + 1) (M J) κC)
    (b₀ r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (a b κ : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (host : AffineBasis (Fin ((m + 1) + 1)) ℝ e) (H : ℝ) (hH : 0 < H),
        Metric.diam (affineBasisHull host) ≤ b₀ * H → r₀ * H ≤ physicalInradius (affineBasisHull host) →
        let c := simplexHostCenter host
        let l := H * ρ
        let hl := mul_pos hH hρ
        let P := physicalSectionScale c l '' convexHull ℝ (V : Set e)
        ∃ C : Complex, P ⊆ interior (affineBasisHull host) ∧
          C.space = affineBasisHull host \ interior P ∧ C.faces.Finite ∧
          restrictComplex C (frontier P) = physicalPlacedStageComplex B c l hl ∧
          restrictComplex C (frontier (affineBasisHull host)) = simplexBoundaryComplex host ∧
          UniformPhysicalCollarBounds C (a * H) (b * H) N ∧
          ∀ J : ℕ, ∃ F : Complex,
            F.space = affineBasisHull host ∧ F.faces.Finite ∧ C ≤ F ∧
            F.faces = (physicalPlacedStageComplex (M J) c l hl).faces ∪ C.faces ∧
            restrictComplex F P = physicalPlacedStageComplex (M J) c l hl ∧
            restrictComplex F (frontier (affineBasisHull host)) = simplexBoundaryComplex host ∧
            (∀ s ∈ F.faces, s.card = (m + 1) + 1 →
              a * H * q J ≤ Metric.diam (convexHull ℝ (s : Set e)) ∧
              Metric.diam (convexHull ℝ (s : Set e)) ≤ b * H) ∧
            fullFacePhysicalShapeBound (m + 1) F κ := by
  obtain ⟨ρ, hρ, hDρ, ⟨A⟩⟩ := exists_normalizedHostCollarFamily V h0 (M 0) B
    (hMspace 0) (hMfinite 0) hBspace hBfinite (hBM 0) hBsub b₀ r₀ hr₀
  let Dρ := scalarBoundaryComplex (M 0) ρ hρ.ne'
  let Bρ := scalarBoundaryComplex B ρ hρ.ne'
  let a := min (ρ * aC) A.lower
  let b := max (ρ * bC) A.upper
  let κ := max κC (b / a)
  have ha : 0 < a := lt_min (mul_pos hρ haC) A.lower_pos
  have hb : 0 < b := (mul_pos hρ hbC).trans_le (le_max_left _ _)
  have hκ : 0 < κ := (div_pos hb ha).trans_le (le_max_right _ _)
  refine ⟨ρ, hρ, a, b, κ, A.cellCount, ha, hb, hκ, ?_⟩
  intro host H hH hHostDiam hHostRadius
  let c := simplexHostCenter host
  let l := H * ρ
  let hl : 0 < l := mul_pos hH hρ
  let P := physicalSectionScale c l '' convexHull ℝ (V : Set e)
  let hat := normalizedHostBasis host H hH
  obtain ⟨hHatDiam, hHatRadius⟩ := normalizedHostBasis_admits host H hH hHostDiam hHostRadius
  obtain ⟨T, hTbound⟩ := A.exists_collar hat (normalizedHostBasis_sum host H hH) hHatDiam hHatRadius
  let C := physicalPlacedStageComplex T.collar c H hH
  have hHull : physicalSectionScale c H '' affineBasisHull hat = affineBasisHull host :=
    physicalSectionScale_normalizedHostHull host H hH
  have hPimage : physicalSectionScale c H '' Dρ.space = P := by
    change physicalSectionScale c H '' (scalarBoundaryComplex (M 0) ρ hρ.ne').space = P
    rw [hDρ, physicalSectionScale_image_scaledBody_generic]
  have hPinside : P ⊆ interior (affineBasisHull host) := by
    rw [← hPimage, ← hHull, ← physicalSectionScale_image_interior c H hH]
    exact Set.image_mono T.coreInside
  have hCspace : C.space = affineBasisHull host \ interior P := by
    rw [physicalPlacedStageComplex_space, T.collarSpace,
      Set.image_sdiff (physicalSectionScale_injective c hH.ne'), hHull,
      physicalSectionScale_image_interior c H hH, hPimage]
  have hCfinite : C.faces.Finite := simplicialComplexAffineImage_finite_faces _ _ _ T.collarFinite
  have hCinner : restrictComplex C (frontier P) = physicalPlacedStageComplex B c l hl := by
    rw [← hPimage, ← physicalSectionScale_image_frontier c H hH,
      physicalPlacedStageComplex_restrict, T.inner, physicalPlacedStageComplex_after_scalar_generic B c H ρ hH hρ]
  have hCouter : restrictComplex C (frontier (affineBasisHull host)) = simplexBoundaryComplex host := by
    rw [← hHull, ← physicalSectionScale_image_frontier c H hH,
      physicalPlacedStageComplex_restrict, T.outer]
    exact physicalPlacedStageComplex_normalizedHostBoundary host H hH
  have hCbound : UniformPhysicalCollarBounds C (a * H) (b * H) A.cellCount :=
    (physicalPlacedStageComplex_uniformCollarBounds T.collar c H hH hTbound A.lower_pos).enlarge
      (mul_pos ha hH) (mul_nonneg A.upper_pos.le hH.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hH.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le)
  have hBρ : Bρ.space = frontier Dρ.space := by
    change (scalarBoundaryComplex B ρ hρ.ne').space = frontier (scalarBoundaryComplex (M 0) ρ hρ.ne').space
    rw [hDρ, ← convexHull_scaledPolytopeVertices]
    exact scalarBoundaryComplex_space_frontier B V hBspace ρ hρ.ne'
  refine ⟨C, hPinside, hCspace, hCfinite, hCinner, hCouter, hCbound, ?_⟩
  intro J
  let Kρ := scalarBoundaryComplex (M J) ρ hρ.ne'
  let K := physicalPlacedStageComplex (M J) c l hl
  have hKρspace : Kρ.space = Dρ.space := by
    change (scalarBoundaryComplex (M J) ρ hρ.ne').space = (scalarBoundaryComplex (M 0) ρ hρ.ne').space
    rw [scalarBoundaryComplex_space, hMspace J, hDρ]
  obtain ⟨R, hRspace, hRfinite, _hKR, hCR, hRfaces, hRcore, hRouter⟩ :=
    T.replaceCore hBρ Kρ hKρspace (scalarBoundaryComplex_finite_faces _ _ _ (hMfinite J))
      (scalarBoundaryComplex_mono (hBM J) ρ hρ.ne')
  let F := physicalPlacedStageComplex R c H hH
  have hFspace : F.space = affineBasisHull host := by rw [physicalPlacedStageComplex_space, hRspace, hHull]
  have hFfinite : F.faces.Finite := simplicialComplexAffineImage_finite_faces _ _ _ hRfinite
  have hCF : C ≤ F := physicalPlacedStageComplex_mono_generic hCR c H hH
  have hFK : F.faces = K.faces ∪ C.faces := by
    change (physicalPlacedStageComplex R c H hH).faces =
      (physicalPlacedStageComplex (M J) c (H * ρ) hl).faces ∪ (physicalPlacedStageComplex T.collar c H hH).faces
    rw [← physicalPlacedStageComplex_after_scalar_generic _ _ _ _ hH hρ]
    simp only [physicalPlacedStageComplex, simplicialComplexAffineImage_faces, hRfaces, Set.image_union, Kρ]
  have hFcore : restrictComplex F P = K := by
    rw [← hPimage, physicalPlacedStageComplex_restrict, hRcore,
      physicalPlacedStageComplex_after_scalar_generic (M J) c H ρ hH hρ]
  have hFouter : restrictComplex F (frontier (affineBasisHull host)) = simplexBoundaryComplex host := by
    rw [← hHull, ← physicalSectionScale_image_frontier c H hH,
      physicalPlacedStageComplex_restrict, hRouter]
    exact physicalPlacedStageComplex_normalizedHostBoundary host H hH
  obtain ⟨hKdiam, hKshape⟩ := physicalPlacedStageComplex_scaled_fullFace_bounds (M J) c l hl
    (hMdiam J) (hMshape J)
  refine ⟨F, hFspace, hFfinite, hCF, hFK, hFcore, hFouter, ?_, ?_⟩
  · intro s hs hcard
    rw [hFK] at hs
    rcases hs with hs | hs
    · obtain ⟨hlo, hhi⟩ := hKdiam s hs hcard
      constructor
      · calc
          a * H * q J = H * (a * q J) := by ring
          _ ≤ H * ((ρ * aC) * q J) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (hq J).1.le) hH.le
          _ = l * (aC * q J) := by dsimp only [l]; ring
          _ ≤ _ := hlo
      · calc
          _ ≤ l * bC := hhi
          _ = (ρ * bC) * H := by dsimp only [l]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le
    · obtain ⟨hlo, hhi, _, _⟩ := hCbound.2 ⟨s, hs, hcard⟩
      exact ⟨(mul_le_of_le_one_right (mul_pos ha hH).le (hq J).2).trans hlo, hhi⟩
  · intro s hs hcard
    rw [hFK] at hs
    rcases hs with hs | hs
    · obtain ⟨hp, he⟩ := hKshape s hs hcard
      exact ⟨hp, he.trans (le_max_left _ _)⟩
    · obtain ⟨_, _, hrlo, hratio⟩ := hCbound.2 ⟨s, hs, hcard⟩
      refine ⟨(mul_pos ha hH).trans_le hrlo, hratio.trans ?_⟩
      have he : (b * H) / (a * H) = b / a := by field_simp [hH.ne', ha.ne']
      rw [he]
      exact le_max_right _ _

end RitzMain.Geometry.Collar
