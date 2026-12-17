import RitzPk.Completion.Geometry.SuppliedChildNormalization
import RitzPk.Completion.Geometry.SuppliedChildAffineDerivatives
import RitzPk.Completion.Geometry.NormalizedChartImages

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedHostNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

section Filling
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))

def AffineBounds (Lr : ℝ) : Prop := ∀ s : simplicialTopCells N.complex,∀ x y,
  (diam (simplicialTopCellHull N.complex s)/Lr)*dist x y≤
      dist (insertedEquiv R host N s x) (insertedEquiv R host N s y) ∧
  dist (insertedEquiv R host N s x) (insertedEquiv R host N s y)≤
      Lr*diam (simplicialTopCellHull N.complex s)*dist x y

theorem inserted_linear_bound (hd : 0<d) {L Lr : ℝ} (hL : 0<L) (hLr : 0<Lr)
    (hmetric : R.mesh.MetricBounds L) (hA : AffineBounds R host N Lr)
    (s : simplicialTopCells N.complex) :
    ‖(insertedEquiv R host N s).linear.toContinuousLinearMap‖≤
      (Lr*L)*diam (insertedCell R host N s).cell/diam (R.mesh.T host).cell := by
  have hh := FixedChart.cell_diameter_pos hd R.mesh host
  have hsize := NormalizedReference.image_diameter_bounds_of_two_constants
    (R.mesh.T host) (div_pos hh hL) (mul_pos hL hh) (hmetric.2 host)
    (FixedHost.referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _)
  have hRef : diam (simplicialTopCellHull N.complex s)≤
      (L/diam (R.mesh.T host).cell)*diam (insertedCell R host N s).cell := by
    have h := mul_le_mul_of_nonneg_left hsize.1 hL.le
    have hnum : diam (R.mesh.T host).cell*diam (simplicialTopCellHull N.complex s)≤
        L*diam (insertedCell R host N s).cell := by
      calc
        _=L*((diam (R.mesh.T host).cell/L)*diam (simplicialTopCellHull N.complex s)) := by
          field_simp [hL.ne'] <;> ring
        _≤_ := h
    calc
      diam (simplicialTopCellHull N.complex s)=
          (diam (R.mesh.T host).cell*diam (simplicialTopCellHull N.complex s))/
            diam (R.mesh.T host).cell := by field_simp [hh.ne'] <;> ring
      _≤(L*diam (insertedCell R host N s).cell)/diam (R.mesh.T host).cell :=
        div_le_div_of_nonneg_right hnum hh.le
      _=(L/diam (R.mesh.T host).cell)*diam (insertedCell R host N s).cell := by ring
  apply ChildAffine.linear_norm_of_dist _ (by positivity)
  intro x y
  calc
    _≤Lr*diam (simplicialTopCellHull N.complex s)*dist x y := (hA s x y).2
    _≤Lr*((L/diam (R.mesh.T host).cell)*diam (insertedCell R host N s).cell)*dist x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRef hLr.le) dist_nonneg
    _=((Lr*L)*diam (insertedCell R host N s).cell/diam (R.mesh.T host).cell)*dist x y := by ring

theorem inserted_metric (hd : 0<d) {L Lr : ℝ} (hL : 0<L) (hLr : 0<Lr)
    (hmetric : R.mesh.MetricBounds L) (hA : AffineBounds R host N Lr)
    (s : simplicialTopCells N.complex) :
    ∀ x∈(insertedCell R host N s).refCell,∀ y∈(insertedCell R host N s).refCell,
      (diam (insertedCell R host N s).cell/(L^2*Lr))*dist x y≤
        dist ((insertedCell R host N s).forward x) ((insertedCell R host N s).forward y) ∧
      dist ((insertedCell R host N s).forward x) ((insertedCell R host N s).forward y)≤
        (L^2*Lr)*diam (insertedCell R host N s).cell*dist x y := by
  intro x hx y hy
  let H := diam (R.mesh.T host).cell
  let Hr := diam (simplicialTopCellHull N.complex s)
  let Hp := diam (insertedCell R host N s).cell
  let A := insertedEquiv R host N s
  have hH : 0<H := FixedChart.cell_diameter_pos hd R.mesh host
  have hxA := (Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) A).1.mapsTo hx
  have hyA := (Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) A).1.mapsTo hy
  have hOld := hmetric.2 host (A x) (FixedHost.referenceCarrier_subset R host N s hxA)
    (A y) (FixedHost.referenceCarrier_subset R host N s hyA)
  have hsize := NormalizedReference.image_diameter_bounds_of_two_constants
    (R.mesh.T host) (div_pos hH hL) (mul_pos hL hH) (hmetric.2 host)
    (FixedHost.referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _)
  have hupper : Hp≤L*H*Hr := hsize.2
  have hlower : H*Hr≤L*Hp := by
    have h := mul_le_mul_of_nonneg_left hsize.1 hL.le
    calc
      H*Hr=L*((H/L)*Hr) := by field_simp [hL.ne'] <;> ring
      _≤L*Hp := h
  constructor
  · change (Hp/(L^2*Lr))*dist x y≤dist ((R.mesh.T host).forward (A x)) ((R.mesh.T host).forward (A y))
    calc
      _≤((L*H*Hr)/(L^2*Lr))*dist x y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hupper (by positivity)) dist_nonneg
      _=(H/L)*((Hr/Lr)*dist x y) := by field_simp [hL.ne',hLr.ne'] <;> ring
      _≤(H/L)*dist (A x) (A y) := mul_le_mul_of_nonneg_left (hA s x y).1 (div_pos hH hL).le
      _≤_ := hOld.1
  · change dist ((R.mesh.T host).forward (A x)) ((R.mesh.T host).forward (A y))≤(L^2*Lr)*Hp*dist x y
    calc
      _≤L*H*dist (A x) (A y) := hOld.2
      _≤L*H*(Lr*Hr*dist x y) := mul_le_mul_of_nonneg_left (hA s x y).2 (mul_pos hL hH).le
      _=(L*Lr*dist x y)*(H*Hr) := by ring
      _≤(L*Lr*dist x y)*(L*Hp) := mul_le_mul_of_nonneg_left hlower (by positivity)
      _=(L^2*Lr)*Hp*dist x y := by ring

theorem distance_bounds_mono {h L L' : ℝ} (hh : 0≤h) (hL : 0<L)
    (hle : L≤L') {x y u v : E d}
    (hb : (h/L)*dist x y≤dist u v ∧ dist u v≤L*h*dist x y) :
    (h/L')*dist x y≤dist u v ∧ dist u v≤L'*h*dist x y := by
  exact ⟨(mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh hL hle) dist_nonneg).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hh) dist_nonneg)⟩

theorem metric (hd : 0<d) {L Lr : ℝ} (hL : 0<L) (hLr : 0<Lr)
    (hmetric : R.mesh.MetricBounds L) (hA : AffineBounds R host N Lr) :
    (mesh R host N).MetricBounds (max L (L^2*Lr)) := by
  refine ⟨hL.trans_le (le_max_left _ _),?_⟩
  intro i x hx y hy
  rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · simp only [mesh_exterior] at hx hy ⊢
    exact distance_bounds_mono diam_nonneg hL (le_max_left _ _) (hmetric.2 a x hx y hy)
  · simp only [mesh_inserted] at hx hy ⊢
    exact distance_bounds_mono diam_nonneg (by positivity : 0<L^2*Lr) (le_max_right _ _)
      (inserted_metric R host N hd hL hLr hmetric hA s x hx y hy)

def regular (hregular : ∀ i,RegularCellExtension (R.mesh.T i) 2) :
    ∀ i,RegularCellExtension ((mesh R host N).T i) 2 := by
  intro i
  apply Classical.choice
  rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · rw [mesh_exterior]
    exact ⟨hregular a⟩
  · rw [mesh_inserted]
    exact ⟨ChildAffine.regular_reparametrize _ _
      (ChildAffine.regular_restrict _ _ (simplicialTopCellHull_isCompact _ _)
        (FixedHost.referenceCarrier_subset R host N s) (hregular host))⟩

theorem derivative_bound (hd : 0<d) {L Lr C : ℝ} (hL : 0<L) (hLr : 0<Lr)
    (hC : 1≤C) (hCL : Lr*L≤C)
    (hmetric : R.mesh.MetricBounds L) (hA : AffineBounds R host N Lr)
    (j : ℕ) {c : ℝ} (hc : 0≤c)
    (hold : ∀ i x,x∈(R.mesh.T i).refCell →
      ‖iteratedFDeriv ℝ j (R.mesh.T i).forward x‖≤c*(diam (R.mesh.T i).cell)^j) :
    ∀ i x,x∈((mesh R host N).T i).refCell →
      ‖iteratedFDeriv ℝ j ((mesh R host N).T i).forward x‖≤
        C^j*c*(diam ((mesh R host N).T i).cell)^j := by
  intro i x hx
  have hC0 : 0≤C := (by norm_num : (0:ℝ)≤1).trans hC
  rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · simp only [mesh_exterior] at hx ⊢
    exact (hold a x hx).trans (by
      have hp := mul_le_mul_of_nonneg_right (show 1 ≤ C^j from one_le_pow₀ hC)
        (mul_nonneg hc (pow_nonneg (diam_nonneg (s := (R.mesh.T a).cell)) j))
      simpa only [one_mul,mul_assoc] using hp)
  · simp only [mesh_inserted] at hx ⊢
    let A := insertedEquiv R host N s
    let H := diam (R.mesh.T host).cell
    let h := diam (insertedCell R host N s).cell
    have hH : 0<H := FixedChart.cell_diameter_pos hd R.mesh host
    have hxA := (Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) A).1.mapsTo hx
    have hderiv := hold host (A x) (FixedHost.referenceCarrier_subset R host N s hxA)
    have hlin : ‖A.linear.toContinuousLinearMap‖≤C*h/H := by
      exact (inserted_linear_bound R host N hd hL hLr hmetric hA s).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCL diam_nonneg) hH.le)
    change ‖iteratedFDeriv ℝ j ((R.mesh.T host).forward ∘ A) x‖≤C^j*c*h^j
    calc
      _≤‖iteratedFDeriv ℝ j (R.mesh.T host).forward (A x)‖*‖A.linear.toContinuousLinearMap‖^j :=
        ChildAffine.iteratedFDeriv_comp_affine_norm _ A j x
      _≤(c*H^j)*(C*h/H)^j := mul_le_mul hderiv
        (pow_le_pow_left₀ (norm_nonneg _) hlin j) (pow_nonneg (norm_nonneg _) j)
        (mul_nonneg hc (pow_nonneg hH.le j))
      _=C^j*c*h^j := by
        rw [div_pow,mul_pow]
        field_simp [hH.ne'] <;> ring

end Filling

/-- Constants precede the varying domain, original host, actual filling,
depth and grading. The conclusion supplies the actual new mesh metric
and every supplied derivative power through max(q,2). -/
theorem exists_uniform_normalization (hd : 0<d) (L κ : ℝ)
    (hL : 0<L) (hκ : 0<κ) (q : ℕ) :
    ∃ Lnew factor : ℝ,0<Lnew ∧ 1≤factor ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (host : Fin R.mesh.n)
        (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host)),
        R.mesh.MetricBounds L → N.ShapeBound κ →
        (mesh R host N).MetricBounds Lnew ∧
        ∀ j : ℕ,j≤ max q 2 → ∀ c : ℝ,0≤c →
          (∀ i x,x∈(R.mesh.T i).refCell →
            ‖iteratedFDeriv ℝ j (R.mesh.T i).forward x‖≤c*(diam (R.mesh.T i).cell)^j) →
          ∀ i x,x∈((mesh R host N).T i).refCell →
            ‖iteratedFDeriv ℝ j ((mesh R host N).T i).forward x‖≤
              factor*c*(diam ((mesh R host N).T i).cell)^j := by
  obtain ⟨Lr,hLr,hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (canonicalBasis d) κ hκ
  let C : ℝ := max 1 (Lr*L)
  have hC : 1≤C := le_max_left _ _
  let factor := C^(max q 2)
  refine ⟨max L (L^2*Lr),factor,hL.trans_le (le_max_left _ _),one_le_pow₀ hC,?_⟩
  intro D R host N hmetric hshape
  have hA : AffineBounds R host N Lr := by
    intro s x y
    have hb := hnorm (physicalTopCellBasis N.complex s)
      (by simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using (hshape s).1)
      (by simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using (hshape s).2) x y
    simpa only [insertedEquiv,affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using hb
  refine ⟨metric R host N hd hL hLr hmetric hA,?_⟩
  intro j hj c hc hold i x hx
  have hb := derivative_bound R host N hd hL hLr hC (le_max_right _ _) hmetric hA j hc hold i x hx
  have hp : C^j≤factor := pow_le_pow_right₀ hC hj
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp hc) (pow_nonneg diam_nonneg j))

end RitzPk.Completion.Geometry.FixedHostNormalized
