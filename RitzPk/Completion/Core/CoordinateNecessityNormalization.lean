import RitzPk.Completion.Core.CoordinateNecessityReference
import RitzPk.Completion.Core.CoordinateNecessityPullback
import RitzPk.Completion.Core.AffineSimplexNormalization
import RitzPk.Completion.Core.CompleteNodalFaces
import RitzPk.Polynomial.AffineSubstitution

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement Set Metric MeasureTheory
open scoped Classical BigOperators NNReal

variable {d k : ℕ}

theorem basisEquiv_eq_basisTransport
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (AffineSimplexNormalization.basisEquiv q b).toAffineMap =
      FullMappedNodal.basisTransport q b (Equiv.refl _) := by
  apply AffineMap.ext_on q.tot
  rintro _ ⟨i,rfl⟩
  simp only [AffineEquiv.coe_toAffineMap,
    AffineSimplexNormalization.basisEquiv_vertex,
    FullMappedNodal.basisTransport_vertex,Equiv.refl_apply]

@[simp] theorem massPermutation_refl (a : BaryIndex d k) :
    FullMappedNodal.massPermutation (Equiv.refl _) a = a := by
  apply Subtype.ext
  rfl

theorem basisEquiv_latticeNode
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k) (a : BaryIndex d k) :
    AffineSimplexNormalization.basisEquiv q b (latticeNode q a) = latticeNode b a := by
  have he := congrArg (fun A : E d →ᵃ[ℝ] E d => A (latticeNode q a))
    (basisEquiv_eq_basisTransport q b)
  rw [FullMappedNodal.basisTransport_latticeNode q b (Equiv.refl _) hk,
    massPermutation_refl] at he
  exact he

theorem referenceInterpolant_comp_basisEquiv
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (f : E d → ℝ) (x : E d) :
    (referenceInterpolant b k f).val (AffineSimplexNormalization.basisEquiv q b x) =
      (referenceInterpolant q k (f ∘ AffineSimplexNormalization.basisEquiv q b)).val x := by
  have he := congrArg (fun A : E d →ᵃ[ℝ] E d => A x)
    (basisEquiv_eq_basisTransport q b)
  erw [he]
  change (latticeLift b (fun a : BaryIndex d k => f (latticeNode b a))).val
    (FullMappedNodal.basisTransport q b (Equiv.refl _) x) = _
  rw [FullMappedNodal.latticeLift_transport]
  change (latticeLift q (fun a : BaryIndex d k =>
    f (latticeNode b (FullMappedNodal.massPermutation (Equiv.refl _) a)))).val x =
      (latticeLift q (fun a : BaryIndex d k =>
        f (AffineSimplexNormalization.basisEquiv q b (latticeNode q a)))).val x
  simp only [massPermutation_refl,basisEquiv_latticeNode q b hk]

def affinePolynomialPull
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) (p : totalDegreeSpace d k) :
    totalDegreeSpace d k :=
  ⟨fun x => p.val (AffineSimplexNormalization.basisEquiv q b x),
    totalDegree_comp_affine p.property (AffineSimplexNormalization.basisEquiv q b).toAffineMap⟩

def referenceChart (T : MappedCell d)
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) : MappedCell d :=
  Geometry.Host.reparametrizeCell T (AffineSimplexNormalization.basisEquiv q b)

@[simp] theorem referenceChart_cell (T : MappedCell d)
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (referenceChart T q b).cell = T.cell := rfl

theorem referenceChart_refCell (T : MappedCell d)
    (q b : AffineBasis (Fin (d+1)) ℝ (E d))
    (href : affineBasisHull b = T.refCell) :
    (referenceChart T q b).refCell = affineBasisHull q := by
  change (AffineSimplexNormalization.basisEquiv q b).symm '' T.refCell = _
  rw [← href,← AffineSimplexNormalization.basisEquiv_image q b]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa only [AffineEquiv.symm_apply_apply] using hy
  · intro hx
    exact ⟨AffineSimplexNormalization.basisEquiv q b x,⟨x,hx,rfl⟩,
      AffineEquiv.symm_apply_apply _ x⟩

theorem referenceChart_polynomialPull (T : MappedCell d)
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) (p : totalDegreeSpace d k) :
    physicalPull (referenceChart T q b) (affinePolynomialPull q b p).val =
      physicalPull T p.val := by
  funext x
  simp only [physicalPull,Function.comp_apply,affinePolynomialPull,
    referenceChart,Geometry.Host.reparametrizeCell,AffineEquiv.apply_symm_apply]

/-- Uniform ambient bounds for the actual reference basis equivalence.
The lower inradius and upper diameter are genuine reference geometry. -/
theorem exists_reference_basis_uniform_bounds
    (hd : 0 < d) (q : AffineBasis (Fin (d+1)) ℝ (E d))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
      r ≤ physicalInradius (affineBasisHull b) →
      diam (affineBasisHull b) ≤ R →
      (∀ x y, dist (AffineSimplexNormalization.basisEquiv q b x)
          (AffineSimplexNormalization.basisEquiv q b y) ≤ A*R*dist x y) ∧
      (∀ x y, dist ((AffineSimplexNormalization.basisEquiv q b).symm x)
          ((AffineSimplexNormalization.basisEquiv q b).symm y) ≤ (A/(2*r))*dist x y) := by
  obtain ⟨A,hA,hbounds⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd q (R/r) (div_pos hR hr)
  refine ⟨A,hA,?_⟩
  intro b hrad hdiam
  have hradpos := hr.trans_le hrad
  have hshape : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ R/r := by
    apply (div_le_iff₀ hradpos).mpr
    calc
      _ ≤ R := hdiam
      _ = (R/r)*r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (R/r)*physicalInradius (affineBasisHull b) :=
        mul_le_mul_of_nonneg_left hrad (div_pos hR hr).le
  letI : NeZero d := ⟨hd.ne'⟩
  have hhalf := physicalInradius_le_half_diam
    ((affineBasisHull_interior_nonempty b).mono interior_subset)
    (affineBasisHull_isCompact b).isBounded
  have hlower : 2*r ≤ diam (affineBasisHull b) := by linarith
  have hb := hbounds b hradpos hshape
  constructor
  · intro x y
    exact (hb x y).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam hA.le) dist_nonneg)
  · intro x y
    have h := (hb ((AffineSimplexNormalization.basisEquiv q b).symm x)
      ((AffineSimplexNormalization.basisEquiv q b).symm y)).1
    simp only [AffineEquiv.apply_symm_apply] at h
    have hs : ((2*r)/A)*dist ((AffineSimplexNormalization.basisEquiv q b).symm x)
        ((AffineSimplexNormalization.basisEquiv q b).symm y) ≤ dist x y :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hlower hA.le) dist_nonneg).trans h
    have hp : 0 < (2*r)/A := div_pos (by positivity) hA
    have hh := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hs)
    convert! hh using 1 <;> field_simp [hr.ne',hA.ne'] <;> ring

/-- One constant before the original chart, cell and own diameter.
The normalized metric premises are precisely the original two-sided
ones.  No ambient extension of that nonlinear chart is introduced. -/
theorem exists_referenceChart_normalized_bounds
    (hd : 0 < d) (q : AffineBasis (Fin (d+1)) ℝ (E d))
    {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : MappedCell d)
      (b : AffineBasis (Fin (d+1)) ℝ (E d)),
      affineBasisHull b = T.refCell →
      r ≤ physicalInradius T.refCell → diam T.refCell ≤ R →
      ∀ h : ℝ, 0 < h →
      (∀ x∈T.refCell, ∀ y∈T.refCell,
        (h/L)*dist x y ≤ dist (T.forward x) (T.forward y) ∧
        dist (T.forward x) (T.forward y) ≤ L*h*dist x y) →
      LipschitzOnWith (Real.toNNReal (C*h)) (referenceChart T q b).forward
        (referenceChart T q b).refCell ∧
      LipschitzOnWith (Real.toNNReal (C/h)) (referenceChart T q b).inverse T.cell := by
  obtain ⟨A,hA,hAmap⟩ := exists_reference_basis_uniform_bounds hd q hr hR
  let C : ℝ := 1+L*A*R+L*A/(2*r)
  have hu0 : 0 ≤ L*A*R := by positivity
  have hi0 : 0 ≤ L*A/(2*r) := by positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hCpos := lt_of_lt_of_le zero_lt_one hC
  have hCu : L*A*R ≤ C := by dsimp only [C]; linarith
  have hCi : L*A/(2*r) ≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro T b href hrad hdiam h hh hmetric
  obtain ⟨he,hei⟩ := hAmap b (by rwa [href]) (by rwa [href])
  let e := AffineSimplexNormalization.basisEquiv q b
  have heRef : MapsTo e (referenceChart T q b).refCell T.refCell :=
    (Geometry.Host.reparametrizeCell_parent T e).1.mapsTo
  have hInv (x y : E d) (hx : x∈T.cell) (hy : y∈T.cell) :
      dist (T.inverse x) (T.inverse y) ≤ (L/h)*dist x y := by
    have hb := (hmetric _ (T.mapsInverse hx) _ (T.mapsInverse hy)).1
    rw [T.rightInverse hx,T.rightInverse hy] at hb
    have hb' := (le_div_iff₀ (div_pos hh hL)).mpr ((mul_comm _ _).trans_le hb)
    convert! hb' using 1 <;> field_simp [hh.ne',hL.ne'] <;> ring
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ (mul_nonneg hCpos.le hh.le)]
    change dist (T.forward (e x)) (T.forward (e y)) ≤ _
    calc
      _ ≤ L*h*dist (e x) (e y) := (hmetric _ (heRef hx) _ (heRef hy)).2
      _ ≤ L*h*(A*R*dist x y) := mul_le_mul_of_nonneg_left (he x y) (by positivity)
      _ = (L*A*R)*h*dist x y := by ring
      _ ≤ C*h*dist x y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCu hh.le) dist_nonneg
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ (div_nonneg hCpos.le hh.le)]
    change dist (e.symm (T.inverse x)) (e.symm (T.inverse y)) ≤ _
    calc
      _ ≤ (A/(2*r))*dist (T.inverse x) (T.inverse y) := hei _ _
      _ ≤ (A/(2*r))*((L/h)*dist x y) :=
        mul_le_mul_of_nonneg_left (hInv x y hx hy) (by positivity)
      _ = ((L*A/(2*r))/h)*dist x y := by ring
      _ ≤ (C/h)*dist x y :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCi hh.le) dist_nonneg

end RitzPk.Completion.CoordinateNecessity
