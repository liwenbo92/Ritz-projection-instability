import RitzPk.Completion.Geometry.HostLowShellCompactFamily
import RitzPk.Completion.Geometry.HostLowShellRings
import RitzMain.Realization.NormalizedHostCollarFamily

/-!
# Uniform actual fillings: compact host transition plus dyadic rings

The two previously separate producers are combined on the same actual
finite complex. Uniform compact-family collar constants precede every
target host; one fixed prescribed ring precedes every depth and canonical
core. The core replacement theorem retains every whole canonical face.

The output host boundary is the unsplit simplex boundary. The original
arbitrary H10 boundary trace still requires its separate fixed outer
transition. No shell-existence or mesh-quality premise is introduced.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostLowShellFill : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- The uniform transition is constructed, then the same ring is used
N times. Every returned property refers to the same literal complex. -/
theorem exists_lowShell_uniformFillings (hd : 0<d)
    (b₀ : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hBspace : B.complex.space=convexHull ℝ (V : Set (E d)))
    (hQ : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d))))
    (M r : ℝ) (hr : 0<r) :
    ∃ (ρ : ℝ) (hρ : 0<ρ), ∃ aring acollar κshell : ℝ,
      0<aring ∧ 0<acollar ∧ 0<κshell ∧
      ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
        ‖(b : Fin (d+1) → E d)‖≤M → closedBall (0 : E d) r⊆affineBasisHull b →
        ∀ (R : BoundaryFittedMesh Q) (κ : ℝ), R.ShapeBound κ →
          traceFaceSets R (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) →
          ∀ N : ℕ, ∃ F : PkComplex d,
            F.space=affineBasisHull b ∧ F.faces.Finite ∧
            restrictComplex F (frontier (affineBasisHull b))=simplexBoundaryComplex b ∧
            (ρ*lowShellDyadicScale N) • closure (Q : Set (E d))⊆interior (affineBasisHull b) ∧
            (∀ s∈R.complex.faces,s.image
              (scalarBoundaryMap (ρ*lowShellDyadicScale N))∈F.faces) ∧
            (∀ s∈F.faces,
              (∃ t∈R.complex.faces,s=t.image (scalarBoundaryMap (ρ*lowShellDyadicScale N))) ∨
                Disjoint (convexHull ℝ (s : Set (E d)))
                  ((ρ*lowShellDyadicScale N) • (Q : Set (E d)))) ∧
            (∀ s∈F.faces,s.card=d+1 →
              lowShellDyadicScale N*min (ρ*min R.minDiameter aring) acollar≤
                diam (convexHull ℝ (s : Set (E d)))) ∧
            fullFacePhysicalShapeBound d F (max κ κshell) := by
  letI : NeZero d := ⟨by omega⟩
  let K := coreBoundaryTrace V B.complex
  have hKspace := coreBoundaryTrace_space V h0 B.complex hBspace
  have hKfinite := coreBoundaryTrace_finite_faces V B.complex B.finite_faces
  have hKB : K≤B.complex := coreBoundaryTrace_le V B.complex
  have hKsub := coreBoundaryTrace_faces_subordinate V B.complex
  obtain ⟨ρ,hρ,ac,bc,Nc,hac,hbc,hcollar⟩ := exists_lowShell_uniformBallHostCollars
    V h0 B.complex K hBspace B.finite_faces hKspace hKfinite hKB hKsub M r hr
  obtain ⟨ar,κr,har,hκr,hrings⟩ := exists_lowShell_dyadicRings hd b₀ V h0 B hBspace hQ
  let κs : ℝ := max κr (bc/ac)
  have hκs : 0<κs := hκr.trans_le (le_max_left _ _)
  have hQne : (Q : Set (E d)).Nonempty := by rw [hQ]; exact ⟨0,h0⟩
  refine ⟨ρ,hρ,ar,ac,κs,har,hac,hκs,?_⟩
  intro b hbn hball R κ hRshape hRtrace N
  obtain ⟨T,hT⟩ := hcollar b hbn hball
  obtain ⟨G,hGtrace,hGcore,hGoutside,hGmin,hGshape⟩ := hrings R κ hRshape hRtrace N
  let Dρ := scalarBoundaryComplex B.complex ρ hρ.ne'
  let Kρ := scalarBoundaryComplex K ρ hρ.ne'
  let Gρ := scalarBoundaryComplex G.complex ρ hρ.ne'
  have hDρspace : Dρ.space=ρ • convexHull ℝ (V : Set (E d)) := by
    rw [scalarBoundaryComplex_space,hBspace]
  have hGρspace : Gρ.space=Dρ.space := by
    rw [scalarBoundaryComplex_space,scalarBoundaryComplex_space,
      G.carrier_eq,← B.carrier_eq]
  have hKρspace : Kρ.space=frontier Dρ.space := by
    rw [scalarBoundaryComplex_space,hKspace,hDρspace,frontier_smul_set _ ρ hρ.ne']
  have hKG : K≤G.complex := centered_boundary_le_later_core V h0 B G hBspace hQ hGtrace
  obtain ⟨F,hFspace,hFfinite,hGF,hCF,hFfaces,hFcore,hFouter⟩ :=
    T.replaceCore hKρspace Gρ hGρspace
      (scalarBoundaryComplex_finite_faces G.complex ρ hρ.ne' G.finite_faces)
      (scalarBoundaryComplex_mono hKG ρ hρ.ne')
  refine ⟨F,hFspace,hFfinite,hFouter,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply T.coreInside
    rw [hDρspace]
    refine ⟨lowShellDyadicScale N • x,?_,by dsimp only; rw [mul_smul]⟩
    apply lowShell_scalar_closed_subset V h0 (lowShellDyadicScale_pos N).le
      (lowShellDyadicScale_le_one N)
    refine ⟨x,?_,rfl⟩
    rwa [← B.carrier_eq,hBspace] at hx
  · intro s hs
    have hsG : (s.image (scalarBoundaryMap (lowShellDyadicScale N))).image
        (scalarBoundaryMap ρ)∈Gρ.faces :=
      (scalarBoundaryComplex_mem_faces G.complex ρ hρ.ne' _).mpr
        ⟨_,hGcore s hs,rfl⟩
    have hh := hGF hsG
    simpa only [lowShell_scalar_face_comp] using hh
  · intro s hs
    rw [hFfaces] at hs
    rcases hs with hs | hs
    · obtain ⟨t,ht,rfl⟩ := (scalarBoundaryComplex_mem_faces G.complex ρ hρ.ne' s).mp hs
      rcases hGoutside t ht with ⟨u,hu,rfl⟩ | hmiss
      · exact Or.inl ⟨u,hu,lowShell_scalar_face_comp u (lowShellDyadicScale N) ρ⟩
      · apply Or.inr
        rw [convexHull_finset_affineImage]
        apply Set.disjoint_left.mpr
        rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
        have he' : ρ • (lowShellDyadicScale N • z)=ρ • y := by
          simpa only [smul_smul,scalarBoundaryMap_apply] using he
        have hyz := scalarBoundaryMap_injective ρ hρ.ne' he'
        exact Set.disjoint_left.mp hmiss hy ⟨z,hz,hyz⟩
    · apply Or.inr
      apply Set.disjoint_left.mpr
      rintro x hx ⟨z,hz,he⟩
      have hxC := T.collar.convexHull_subset_space hs hx
      rw [T.collarSpace,hDρspace] at hxC
      apply hxC.2
      rw [← he]
      dsimp only
      rw [mul_smul,interior_smul₀ hρ.ne']
      refine ⟨lowShellDyadicScale N • z,?_,rfl⟩
      exact lowShell_scalar_open_subset V h0 (lowShellDyadicScale_pos N).le
        (lowShellDyadicScale_le_one N) ⟨z,hQ ▸ hz,rfl⟩
  · intro s hs hcard
    rw [hFfaces] at hs
    rcases hs with hs | hs
    · have hcorebound := (scalar_core_face_bounds G hQne hGshape hρ hs hcard).1
      have hm : lowShellDyadicScale N*min (ρ*min R.minDiameter ar) ac≤
          ρ*G.minDiameter := by
        calc
          _≤lowShellDyadicScale N*(ρ*min R.minDiameter ar) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (lowShellDyadicScale_pos N).le
          _=ρ*(lowShellDyadicScale N*min R.minDiameter ar) := by ring
          _≤ρ*G.minDiameter := mul_le_mul_of_nonneg_left hGmin hρ.le
      exact hm.trans hcorebound
    · have hbase : lowShellDyadicScale N*min (ρ*min R.minDiameter ar) ac≤ac := by
        calc
          _≤lowShellDyadicScale N*ac :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (lowShellDyadicScale_pos N).le
          _≤ac := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (lowShellDyadicScale_le_one N) hac.le
      exact hbase.trans (hT.2 ⟨s,hs,hcard⟩).1
  · intro s hs hcard
    rw [hFfaces] at hs
    rcases hs with hs | hs
    · have hb := (scalar_core_face_bounds G hQne hGshape hρ hs hcard).2
      exact ⟨hb.1,hb.2.trans (max_le_max le_rfl (le_max_left _ _))⟩
    · have hb := hT.2 ⟨s,hs,hcard⟩
      exact ⟨hac.trans_le hb.2.2.1,
        hb.2.2.2.trans ((le_max_right κr (bc/ac)).trans (le_max_right κ κs))⟩

/-- This charge keeps the fixed outer-transition term. It yields a
positive scale-times-h constant without any lower bound on h. -/
theorem lowShell_uniformFilling_minimum_from_resolution {ρ ar ac Cm h m : ℝ}
    (hρ : 0<ρ) (har : 0<ar) (hac : 0<ac) (hCm : 0<Cm)
    (hh : 0<h) (hh1 : h≤1) (hmin : Cm*h≤m) (N : ℕ) :
    lowShellDyadicScale N*min (ρ*min Cm ar) ac*h≤
      lowShellDyadicScale N*min (ρ*min m ar) ac := by
  have hsmall : min (ρ*min Cm ar) ac*h≤min (ρ*min m ar) ac := by
    apply le_min
    · have hcanonical : min Cm ar*h≤min m ar := by
        apply le_min
        · exact (mul_le_mul_of_nonneg_right (min_le_left Cm ar) hh.le).trans hmin
        · exact (mul_le_mul_of_nonneg_left hh1 (le_min hCm.le har.le)).trans
            (by simpa only [mul_one] using min_le_right Cm ar)
      calc
        _≤(ρ*min Cm ar)*h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
        _=ρ*(min Cm ar*h) := by ring
        _≤ρ*min m ar := mul_le_mul_of_nonneg_left hcanonical hρ.le
    · exact (mul_le_mul_of_nonneg_right (min_le_right (ρ*min Cm ar) ac) hh.le).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hac.le)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsmall (lowShellDyadicScale_pos N).le

end RitzPk.Completion.Geometry.Host
