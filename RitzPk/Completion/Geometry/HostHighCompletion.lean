import RitzPk.Completion.Geometry.HostHighBranchUniform
import RitzPk.Completion.Geometry.HostCoarseReferenceBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open scoped Classical NNReal ENNReal Distributions

variable {d : ℕ}

/-- The class ceiling controls the same actual map in both directions. -/
theorem normalized_class_biLipschitz (H : NormalizedHost d)
    {L : ℝ} (hL : 0<L) (hHL : H.L≤L) : ClosedCellBiLipschitz H.chart L := by
  refine ⟨hL,?_⟩
  intro x hx y hy
  have h := H.biLip x hx y hy
  exact ⟨(div_le_div_of_nonneg_left dist_nonneg H.Lpos hHL).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hHL dist_nonneg)⟩

/-- A fixed positive actual mesh minimum is stronger than the required
input-dependent h³/s floor. This uses only h≤1 and s≥s₀. -/
theorem fixed_minimum_signal_floor {m s₀ h s : ℝ}
    (hm : 0<m) (hs₀ : 0<s₀) (hh : 0<h) (hh1 : h≤1) (hs : s₀≤s) :
    (m*s₀)*h^3/s≤m := by
  have hspos : 0<s := hs₀.trans_le hs
  have hh3 : h^3≤1 := pow_le_one₀ hh.le hh1
  apply (div_le_iff₀ hspos).mpr
  calc
    (m*s₀)*h^3≤m*s₀ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hh3 (mul_pos hm hs₀).le
    _≤m*s := mul_le_mul_of_nonneg_left hs hm.le

/-- Uniform high completion on actual coarse reference geometry. All
geometric premises are supplied by the fixed reference constructor in
the theorem below; no desired analytic conclusion is assumed. -/
theorem exists_highCompletion_on_coarse_reference
    (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (r Bnode Dref Rphys m κref ε s₀ : ℝ)
    (hr : 0<r) (hBnode : 0≤Bnode) (hRphys : 0<Rphys)
    (hm : 0<m) (hκref : 0<κref) (hε : 0<ε) (hs₀ : 0<s₀)
    (L : ℝ≥0) (hL : 0<(L : ℝ)) :
    ∃ cr c C κphys : ℝ, 0<cr ∧ 0<c ∧ 0<C ∧ 0<κphys ∧
      ∀ (H : NormalizedHost d) (R : BoundaryFittedMesh H.refDomain)
        (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
        (hU : (H.U : Set (E d))=interior H.chart.cell)
        (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
        (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell))
        (V : Finset (E d)),
      (∀ t : simplicialTopCells R.complex,
        ((t.val : Set (E d))∩(V : Set (E d))).Nonempty →
          simplicialTopCellHull R.complex t⊆(H.refDomain : Set (E d))) →
      (∀ t : simplicialTopCells R.complex,
        r≤physicalInradius (simplicialTopCellHull R.complex t)) →
      (∀ y∈V, ‖y‖≤Bnode) → H.L≤(L : ℝ) →
      diam H.chart.refCell≤Dref → R.ShapeBound κref → m≤R.minDiameter →
      traceFaceSets R (frontier (H.refDomain : Set (E d)))=
        traceFaceSets H.referenceMesh (frontier (H.refDomain : Set (E d))) →
      ∀ (t : simplicialTopCells R.complex), t.val⊆V →
      ∀ center : E d,
      ball center (4*Rphys)⊆(H.U : Set (E d)) →
      ball center (4*Rphys)⊆H.chart.forward '' simplicialTopCellHull R.complex t →
      ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
      (ε*h)^2<rawInverseOscillation H.chart center Rphys (cr*h^2/s) →
      Nonempty (HostCompletion H k h s c C κref κphys) := by
  obtain ⟨Creact,hCreact,hreact⟩ :=
    exists_uniform_coarse_coordinate_reaction d k hk r Bnode Dref hr hBnode L
  obtain ⟨cr,Cenergy,hcr,hCenergy,hsource⟩ :=
    exists_highBranch_source_uniform hd hRphys hL hε hs₀
  let C : ℝ := max Creact Cenergy
  let c : ℝ := m*s₀
  let κphys : ℝ := 2*(L : ℝ)^2*κref
  have hC : 0<C := hCreact.trans_le (le_max_left _ _)
  have hc : 0<c := mul_pos hm hs₀
  have hκphys : 0<κphys := by dsimp only [κphys]; positivity
  refine ⟨cr,c,C,κphys,hcr,hc,hC,hκphys,?_⟩
  intro H R hQ hU hF hG V hstar href hvertices hHL hdiam hshape hmin htrace
    t htV center hball hballCell h s hh hh1 hs hosc
  let f : Fin d → E d → ℝ := fun a => coarseCoordinate H R hQ hU hF V a
  let A : ℝ≥0 := ⟨(((d+1 : ℕ) : ℝ)/r)*Bnode*(L : ℝ),by positivity⟩
  let hf : ∀ a, LipschitzWith A (f a) := fun a =>
    coarseCoordinate_lipschitz H R hQ hU hF hG V hstar hr hBnode href hvertices L hHL a
  let hsf : ∀ a, HasCompactSupport (f a) := fun a =>
    coarseCoordinate_compact H R hQ hU hF hG V hstar a
  let hfΩ : ∀ a, tsupport (f a)⊆(H.U : Set (E d)) := fun a =>
    (coarseCoordinate_support H R hQ hU hF hG V hstar a).trans
      (centralPhysicalStar_inside H R hQ hU hF V hstar)
  have hcoord (a : Fin d) : EqOn (f a) (fun x => H.chart.inverse x a)
      (ball center (4*Rphys)) :=
    (coarseCoordinate_eqOn_central_cell H R hQ hU hF hG V a t htV).mono hballCell
  have hmetric := normalized_class_biLipschitz H hL hHL
  obtain ⟨a,W,hWcap,hWunit,hWsignal,hWenergy⟩ := hsource H.chart hmetric
    H.U hU center hball f (fun _=>A) hf hsf hfΩ hcoord h s hh hh1 hs hosc
  let z := compactSourceH01 (hf a) (hsf a) H.U (hfΩ a)
  have hcenter : center∈H.chart.cell :=
    interior_subset (hU ▸ hball (mem_ball_self (by positivity : 0<4*Rphys)))
  obtain ⟨hz,hzenergy,hzreact⟩ := hreact H R hQ hU hF hG V hstar href hvertices hHL
    (H.chart.inverse center) (H.chart.mapsInverse hcenter) hdiam a
  let S := unchangedSubdivision H R hQ hU hF hG htrace
  have hphys : S.mapped.ShapeBound κphys := by
    have h := subdivision_shape H R hQ hU hF hG (show 0<d by omega) hshape
    intro i
    refine ⟨(h i).1,(h i).2.trans ?_⟩
    have hsq := (sq_le_sq₀ H.Lpos.le L.coe_nonneg).mpr hHL
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤2)) hκref.le
  refine ⟨{
    sub := S
    shapeRef := hshape
    shapePhys := hphys
    w := W
    z := ⟨z,hz⟩
    unit := hWunit
    signal := ?_
    sourceEnergy := ?_
    minReference := ?_
    reaction := ?_ }⟩
  · exact (by linarith [hs₀.trans_le hs] : s/2≤s).trans hWsignal
  · exact hWenergy.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Creact Cenergy)
        (hs₀.trans_le hs).le) hh.le)
  · exact (fixed_minimum_signal_floor hm hs₀ hh hh1 hs).trans hmin
  · intro v hv
    exact (hzreact v hv).trans (mul_le_mul_of_nonneg_right
      (le_max_left Creact Cenergy) ENNReal.toReal_nonneg)

theorem exists_highCompletion_uniform (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (L ε s₀ : ℝ) (hL : 0<L) (hε : 0<ε) (hs₀ : 0<s₀) :
    ∃ p : E d, ∃ Rphys cr c C κref κphys : ℝ,
      p∈(Q : Set (E d)) ∧ 0<Rphys ∧ 0<cr ∧ 0<c ∧ 0<C ∧
      0<κref ∧ 0<κphys ∧
      ∀ (H : NormalizedHost d), H.refDomain=Q → HEq H.referenceMesh B →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) →
      MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) →
      H.L≤L → ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
      (ε*h)^2<rawInverseOscillation H.chart (H.chart.forward p) Rphys (cr*h^2/s) →
      Nonempty (HostCompletion H k h s c C κref κphys) := by
  obtain ⟨R,t₀,t,p,ρ,r,Bnode,Dref,hρ,hr,hBnode,hDref,htrace,ht,
    hstar,hstarCompact,href,hvertices,hdiam,hshape,hmin,hinner⟩ :=
    coarse_reference_data_exists (show 0<d by omega) b B hQ
  let Rphys : ℝ := ρ/L
  let κref : ℝ := Dref/r
  have hRphys : 0<Rphys := div_pos hρ hL
  have hκref : 0<κref := div_pos hDref hr
  have hcentral : simplicialTopCellHull R.complex t⊆(Q : Set (E d)) := by
    have hne : t.val.Nonempty := Finset.card_pos.mp (by rw [t.property.2]; omega)
    obtain ⟨v,hv⟩ := hne
    exact hstar t ⟨v,hv,hv⟩
  have hp : p∈(Q : Set (E d)) := hcentral
    (interior_subset (hinner (mem_closedBall_self (by positivity : 0≤16*ρ))))
  obtain ⟨cr,c,C,κphys,hcr,hc,hC,hκphys,hproduce⟩ :=
    exists_highCompletion_on_coarse_reference hd k hk r Bnode Dref Rphys
      R.minDiameter κref ε s₀ hr hBnode.le hRphys hmin hκref hε hs₀
      ⟨L,hL.le⟩ hL
  refine ⟨p,Rphys,cr,c,C,κref,κphys,hp,hRphys,hcr,hc,hC,hκref,hκphys,?_⟩
  intro H hRef hMesh hU hF hG hHL h s hh hh1 hs hosc
  cases hRef
  have hMeshEq : H.referenceMesh=B := eq_of_heq hMesh
  subst B
  have hclosure := reference_closure_eq_basis_hull b hQ
  have hQH : (H.refDomain : Set (E d))=interior H.chart.refCell := by
    rw [H.refEq,hclosure]
    exact hQ
  have hdiamH : diam H.chart.refCell≤Dref := by
    rw [H.refEq]
    exact hdiam
  have hmetric := normalized_class_biLipschitz H hL hHL
  have hlarge : closedBall (H.chart.forward p) ((16*ρ)/(2*L))⊆
      interior (H.chart.forward '' simplicialTopCellHull R.complex t) :=
    image_closedBall_subset_interior H.chart hmetric hF
      (subdivisionCarrier_subset H R t) (simplicialTopCellHull_isCompact R.complex t)
      (by positivity : 0<16*ρ) (hinner.trans interior_subset)
  have hsmall : 4*Rphys≤(16*ρ)/(2*L) := by
    dsimp only [Rphys]
    apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
    field_simp [hL.ne']
    nlinarith
  have hballInterior : ball (H.chart.forward p) (4*Rphys)⊆
      interior (H.chart.forward '' simplicialTopCellHull R.complex t) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hsmall)).trans hlarge
  have himage : H.chart.forward '' simplicialTopCellHull R.complex t⊆
      (H.U : Set (E d)) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hU]
    exact hF (hQH ▸ hcentral hx)
  have hball : ball (H.chart.forward p) (4*Rphys)⊆(H.U : Set (E d)) :=
    hballInterior.trans (interior_subset.trans himage)
  exact hproduce H R hQH hU hF hG t.val hstar href hvertices hHL
    hdiamH hshape (le_refl R.minDiameter) htrace t (Finset.Subset.refl _)
    (H.chart.forward p) hball (hballInterior.trans interior_subset) h s hh hh1 hs hosc

end RitzPk.Completion.Geometry.Host
