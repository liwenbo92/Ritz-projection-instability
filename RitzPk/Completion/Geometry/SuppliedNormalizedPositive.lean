import RitzPk.Completion.Geometry.SuppliedNormalizedGeometry
import RitzPk.Completion.Geometry.SuppliedFamilyPlacedConstruction

/-!
# Positive HPOS sources on a constructed strict core and outer collar

The named original outer host is first contracted in reference space.
Only that strict inner host is passed to the original HPOS theorem.
The complete positive source and its signed whole dual are extended onto
the actual unsplit-boundary filling. The canonical doubled depth, H10
minimum base and source NORM base are retained exactly.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory Metric SuppliedFamily
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqSupNormPos : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

theorem freeMappedPair_smul_dual {D : TopologicalSpace.Opens (E d)}
    {M : MappedMesh D} {degree : Fin M.n→ℕ} (v : FreeMappedProbe M degree)
    (σ : ℝ) (z : H01 D) : freeMappedPair v (σ • z)=σ*freeMappedPair v z := by
  unfold freeMappedPair
  rw [map_smul]
  calc
    _=∫ x in (D:Set (E d)),σ*inner ℝ (v.gradient x) (H01_gradient D z x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul σ (H01_gradient D z))] with x hx
      rw [hx,Pi.smul_apply,real_inner_smul_right]
    _=_ := integral_const_mul _ _

theorem padded_freeReaction {H : NormalizedHost d} {h s c C κR κP : ℝ}
    (P : PaddedHostData H k h s c C κR κP)
    (free : TrialFreeRepresentation P.signed.sub.mapped k) :
    ∀ v : FreeMappedProbe P.signed.sub.mapped (fun _=>k),freeMappedSup v≠⊤ →
      |freeMappedPair v ((P.positiveCertificate free).dual.val:H01 H.U)|≤C*(freeMappedSup v).toReal := by
  intro v hv
  change |freeMappedPair v (P.σ • (P.signed.z.val:H01 H.U))|≤_
  erw [freeMappedPair_smul_dual v P.σ (show H01 H.U from P.signed.z.val),abs_mul,P.signUnit,one_mul]
  exact P.signed.reaction v hv

/-- Actual HPOS positive certificate extended onto the same outer mesh.
The free-probe estimate is retained for later placement in a larger mesh. -/
theorem positive_transition_from_core (H : NormalizedHost d)
    (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
    (hU : (H.U:Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    (p : E d) (hp : p∈interior H.chart.refCell)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (h s c C κR κP : ℝ) (hC : 0≤C)
    (P : PaddedHostData (Host.contractedHost H hQ hF p hp δ hδ hδ1) k h s c C κR κP)
    (F : BoundaryFittedMesh H.refDomain)
    (hcore : ∀ t∈P.signed.sub.refMesh.complex.faces,
      t.image (Host.innerHomothety p δ hδ).toAffineMap∈F.complex.faces)
    (hexterior : ∀ t∈F.complex.faces,
      (∃ u∈P.signed.sub.refMesh.complex.faces,t=u.image (Host.innerHomothety p δ hδ).toAffineMap) ∨
        Disjoint (convexHull ℝ (t:Set (E d)))
          (Host.innerHomothety p δ hδ '' (H.refDomain:Set (E d)))) :
    ∃ Z : PositiveStageCertificate ((Host.subdivisionMesh H F hQ hU hF).pkStage k)
        H.chart.cell (s/4) C,
      ‖H01_gradient H.U (H01_test H.U Z.input)‖≤C*s/h ∧
      ∀ v : FreeMappedProbe (Host.subdivisionMesh H F hQ hU hF) (fun _=>k),
        freeMappedSup v≠⊤ → |freeMappedPair v (Z.dual.val:H01 H.U)|≤C*(freeMappedSup v).toReal := by
  let Hc := Host.contractedHost H hQ hF p hp δ hδ hδ1
  let hDU : Hc.U≤H.U := Host.paddingCore_inside H hQ hU hF p hp δ hδ hδ1
  obtain ⟨free⟩ := mappedTrial_freeRepresentation P.signed.sub.mapped k
  let Ppos := P.positiveCertificate free
  let M := Host.subdivisionMesh H F hQ hU hF
  let z : (M.pkStage k).V := ⟨H01_inclusion hDU (Ppos.dual.val:H01 Hc.U),
    Host.paddingCore_dual_mem H hQ hU hF p hp δ hδ hδ1
      P.signed.sub F hcore hexterior k Ppos.dual⟩
  have hreact : ∀ v : FreeMappedProbe M (fun _=>k),freeMappedSup v≠⊤ →
      |freeMappedPair v (z.val:H01 H.U)|≤C*(freeMappedSup v).toReal :=
    Host.paddingCore_reaction H hQ hU hF p hp δ hδ hδ1 P.signed.sub F hcore
      k (Ppos.dual.val:H01 Hc.U) hC (padded_freeReaction P free)
  let Z : PositiveStageCertificate (M.pkStage k) H.chart.cell (s/4) C := {
    input := affineExtendTest hDU Ppos.input
    support := by
      intro x hx
      rw [H.physEq]
      exact subset_closure (hDU (Ppos.input.tsupport_subset hx))
    nonnegative := Ppos.nonnegative
    unit := (affineExtendTest_eLpNorm hDU Ppos.input ∞).trans Ppos.unit
    dual := z
    signal_bound := by
      change s/4≤|H01_dirichlet H.U (H01_test H.U (affineExtendTest hDU Ppos.input))
        (H01_inclusion hDU (Ppos.dual.val:H01 Hc.U))|
      rw [affineExtendTest_H01]
      simpa only [H01_dirichlet,H01_inclusion_gradient] using! Ppos.signal_bound
    allProbe := by
      obtain ⟨outerFree⟩ := mappedTrial_freeRepresentation M k
      intro v
      have hv : freeMappedSup (outerFree.probe v)≠⊤ := by
        rw [outerFree.sup_eq]
        exact (M.pkStage k).supFinite v
      simpa only [outerFree.pair_eq,outerFree.sup_eq] using! hreact (outerFree.probe v) hv }
  refine ⟨Z,?_,hreact⟩
  change ‖H01_gradient H.U (H01_test H.U (affineExtendTest hDU Ppos.input))‖≤_
  rw [affineExtendTest_gradient]
  exact P.positive_energy

theorem uniform_positive_original_fillings
    (S : EnclosedSeed d k) (hk : 0<k) (I : S.CanonicalInputs hk)
    (hd : 2≤d) (L : ℝ) (hL : 1≤L) :
    ∃ minimum energy ρ Benergy C κref : ℝ,
      0<minimum ∧ 0<energy ∧ 0<ρ ∧ ρ<1 ∧ 1<Benergy ∧ 0<C ∧ 0<κref ∧
      ρ=I.ratio^(6*I.slope)/I.growth ∧ Benergy=I.growth/I.ratio^(2*I.slope) ∧
      ∀ H : OuterHostClass S.geometry.outer (S.geometry.completedMesh 0) L,
      ∀ n : ℕ,∃ F : BoundaryFittedMesh H.host.refDomain,
        simplexBoundaryComplex (canonicalReferenceBasis S)≤F.complex ∧
        minimum*ρ^n≤F.minDiameter ∧ F.ShapeBound κref ∧
        ∃ Z : PositiveStageCertificate
            ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
            H.host.chart.cell ((I.signal*I.growth^n)/4) C,
          ‖H01_gradient H.host.U (H01_test H.host.U Z.input)‖≤energy*Benergy^n ∧
          ∀ v : FreeMappedProbe
            (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
            (fun _=>k),freeMappedSup v≠⊤ →
              |freeMappedPair v (Z.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal := by
  let q := canonicalReferenceBasis S
  have hQ := canonicalReference_domain S
  obtain ⟨p,hpQ⟩ := affineBasisHull_interior_nonempty q
  have hp : p∈(S.geometry.outer:Set (E d)) := hQ.symm ▸ hpQ
  let δ : ℝ := 1/2
  have hδ : 0<δ := by norm_num [δ]
  have hδ1 : δ<1 := by norm_num [δ]
  have hLδ : 1≤L/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hδ1.le.trans hL)
  obtain ⟨a,κC,ha,hκC,hfill⟩ := unsplit_reference_padding_exists (by omega : 0<d)
    q (S.geometry.completedMesh 0) hQ p hp hδ hδ1
  obtain ⟨c,C,κR,κP,hc,hC,hκR,hκP,hpadded⟩ := exists_padded_host_completion
    hd k (by omega) S.geometry.outer (S.geometry.completedMesh 0)
    (canonicalBounds S hk I) (L/δ) hLδ
  let ρ : ℝ := I.ratio^(6*I.slope)/I.growth
  let Benergy : ℝ := I.growth/I.ratio^(2*I.slope)
  let m : ℝ := c*I.ratio^(6*I.intercept)/I.signal
  let energy : ℝ := C*I.signal/I.ratio^(2*I.intercept)
  let minimum : ℝ := min (δ*m) a
  have hg : 0<I.growth := zero_lt_one.trans I.growth_gt_one
  have hρ : 0<ρ := div_pos (pow_pos I.ratio_pos _) hg
  have hρ1 : ρ<1 := (div_lt_one hg).mpr
    ((pow_le_one₀ I.ratio_pos.le I.ratio_lt_one.le).trans_lt I.growth_gt_one)
  have hB : 1<Benergy := (one_lt_div (pow_pos I.ratio_pos _)).mpr
    ((pow_le_one₀ I.ratio_pos.le I.ratio_lt_one.le).trans_lt I.growth_gt_one)
  have hm : 0<m := div_pos (mul_pos hc (pow_pos I.ratio_pos _)) I.signal_pos
  have henergy : 0<energy := div_pos (mul_pos hC I.signal_pos) (pow_pos I.ratio_pos _)
  refine ⟨minimum,energy,ρ,Benergy,C,max κR κC,
    lt_min (mul_pos hδ hm) ha,henergy,hρ,hρ1,hB,hC,hκR.trans_le (le_max_left _ _),rfl,rfl,?_⟩
  intro H n
  let Hc := H.strictSignedHost p hp δ hδ hδ1
  obtain ⟨P⟩ := hpadded Hc _ _ (canonicalInput S hk I n) rfl
  have heq := nonlinear_host_bases I.ratio I.signal c C I.growth
    I.intercept I.slope n I.ratio_pos I.signal_pos hg
  have hminEq : c*(I.ratio^(2*(I.intercept+I.slope*n)))^3/
      (I.signal*I.growth^n)=m*ρ^n := by simpa only [calibratedDepth,m,ρ] using heq.1
  have henergyEq : C*(I.signal*I.growth^n)/
      I.ratio^(2*(I.intercept+I.slope*n))=energy*Benergy^n := by
    simpa only [calibratedDepth,energy,Benergy] using heq.2
  have hPmin : m*ρ^n≤P.signed.sub.refMesh.minDiameter := hminEq ▸ P.signed.minReference
  rcases H with ⟨⟨U,D,B,T,V,hV,hT,hD,hU,ℓ,hℓ,hBi⟩,hRef,hMesh,hQH,hUH,hFH,hHL⟩
  change D = S.geometry.outer at hRef
  subst D
  let H : NormalizedHost d := ⟨U,S.geometry.outer,B,T,V,hV,hT,hD,hU,ℓ,hℓ,hBi⟩
  have hMeshEq : H.referenceMesh=S.geometry.completedMesh 0 := eq_of_heq hMesh
  have hpH : p∈interior H.chart.refCell := hQH ▸ hp
  have htrace : traceFaceSets P.signed.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets (S.geometry.completedMesh 0) (frontier (H.refDomain:Set (E d))) := by
    have he := P.signed.sub.boundarySame
    change traceFaceSets P.signed.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain:Set (E d))) at he
    simpa only [hMeshEq] using he
  obtain ⟨F,hboundary,hcore,hexterior,hgeometry⟩ := hfill P.signed.sub.refMesh htrace
  have hgeom := hgeometry κR P.signed.shapeRef
  obtain ⟨Z,hZE,hZR⟩ := positive_transition_from_core H hQH hUH hFH p hpH δ hδ hδ1
    _ _ c C κR κP hC.le P F hcore hexterior
  have hFinalMin : minimum*ρ^n≤F.minDiameter :=
    transition_minimum_power ha.le hδ.le hm.le hρ.le hρ1.le n hPmin hgeom.1
  refine ⟨F,hboundary,hFinalMin,hgeom.2,Z,?_,hZR⟩
  exact henergyEq ▸ hZE

end RitzPk.Completion.Geometry.SuppliedNormalized
