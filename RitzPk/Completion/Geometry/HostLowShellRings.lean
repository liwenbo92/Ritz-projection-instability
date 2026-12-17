import RitzPk.Completion.Geometry.HostTwoTemplateCollar

/-!
# One actual fixed ring, arbitrarily many dyadic layers

The ring is triangulated once with both prescribed complete traces.
Induction glues homothetic copies to a later core. No retriangulation of
the core occurs. The same actual final complex supplies the outer trace,
whole-face retention, exterior dichotomy, minimum diameter, and shape.

The origin-interior assumption here belongs to the recentered geometric
body. It must be obtained by translating the fixed original simplex; it
is not an extra assumption on the original H10 input Q.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostLowShellRings : DecidableEq (E d) := fun a b => Classical.propDecidable (a = b)

def lowShellDyadicScale (N : ℕ) : ℝ := (1/2 : ℝ)^N

theorem lowShellDyadicScale_pos (N : ℕ) : 0<lowShellDyadicScale N := by
  dsimp [lowShellDyadicScale]
  positivity

theorem lowShellDyadicScale_le_one (N : ℕ) : lowShellDyadicScale N≤1 := by
  exact pow_le_one₀ (by norm_num : 0≤(1/2 : ℝ)) (by norm_num)

@[simp] theorem lowShellDyadicScale_zero : lowShellDyadicScale 0=1 := by
  simp [lowShellDyadicScale]

theorem lowShellDyadicScale_succ (N : ℕ) :
    lowShellDyadicScale (N+1)=(1/2 : ℝ)*lowShellDyadicScale N := by
  simp only [lowShellDyadicScale,pow_succ,mul_comm]

theorem lowShell_scalar_face_comp (s : Finset (E d)) (u v : ℝ) :
    (s.image (scalarBoundaryMap u)).image (scalarBoundaryMap v)=
      s.image (scalarBoundaryMap (v*u)) := by
  rw [Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,scalarBoundaryMap_apply,smul_smul]

@[simp] theorem lowShell_scalar_face_one (s : Finset (E d)) :
    s.image (scalarBoundaryMap (1 : ℝ))=s := by
  have hf : (scalarBoundaryMap (1 : ℝ) : E d → E d)=id := by
    funext x
    exact one_smul ℝ x
  rw [hf,Finset.image_id]

theorem lowShell_scalar_open_subset (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    t • interior (convexHull ℝ (V : Set (E d)))⊆
      interior (convexHull ℝ (V : Set (E d))) := by
  rintro _ ⟨x,hx,rfl⟩
  by_cases htEq : t=1
  · simpa only [htEq,one_smul] using hx
  · have htlt : t<1 := by
      rcases lt_or_eq_of_le ht1 with h | h
      · exact h
      · exact (htEq h).elim
    have hh := (convex_convexHull ℝ (V : Set (E d))).combo_interior_self_mem_interior
      h0 (interior_subset hx) (sub_pos.mpr htlt) ht (sub_add_cancel 1 t)
    simpa only [smul_zero,zero_add] using hh

theorem lowShell_scalar_closed_subset (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    t • convexHull ℝ (V : Set (E d))⊆convexHull ℝ (V : Set (E d)) := by
  rintro _ ⟨x,hx,rfl⟩
  by_cases htEq : t=1
  · simpa only [htEq,one_smul] using hx
  · have htlt : t<1 := by
      rcases lt_or_eq_of_le ht1 with h | h
      · exact h
      · exact (htEq h).elim
    have hh := (convex_convexHull ℝ (V : Set (E d))).combo_interior_self_mem_interior
      h0 hx (sub_pos.mpr htlt) ht (sub_add_cancel 1 t)
    exact interior_subset (by simpa only [smul_zero,zero_add] using hh)

/-- One actual dyadic shell layer preserves the whole later core. -/
theorem lowShell_oneRing (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hBspace : B.complex.space=convexHull ℝ (V : Set (E d)))
    (hQ : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d))))
    (C : PkComplex d)
    (hCspace : C.space=convexHull ℝ (V : Set (E d))\
      interior ((1/2 : ℝ) • convexHull ℝ (V : Set (E d))))
    (hCfinite : C.faces.Finite)
    (hCinner : restrictComplex C
      (frontier ((1/2 : ℝ) • convexHull ℝ (V : Set (E d))))=
        scalarBoundaryComplex (coreBoundaryTrace V B.complex) (1/2) (by norm_num))
    (hCouter : restrictComplex C (frontier (convexHull ℝ (V : Set (E d))))=
      coreBoundaryTrace V B.complex)
    (R : BoundaryFittedMesh Q)
    (htrace : traceFaceSets R (frontier (Q : Set (E d)))=
      traceFaceSets B (frontier (Q : Set (E d)))) :
    ∃ F : BoundaryFittedMesh Q,
      traceFaceSets F (frontier (Q : Set (E d)))=
        traceFaceSets B (frontier (Q : Set (E d))) ∧
      F.complex.faces=(scalarBoundaryComplex R.complex (1/2) (by norm_num)).faces∪C.faces := by
  let F := centeredTwoTemplateFillingMesh V h0 B B hBspace hBspace hQ
    (1/2) (by norm_num) (by norm_num) C hCspace hCfinite hCinner hCouter R htrace
  exact ⟨F,centeredTwoTemplateFilling_trace V h0 B B hBspace hBspace hQ
    (1/2) (by norm_num) (by norm_num) C hCspace hCfinite hCinner hCouter R htrace,rfl⟩

/-- The fixed ring and its positive constants precede N and every
canonical core. The lower bound refers to the actual finite minimum. -/
theorem exists_lowShell_dyadicRings (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hBspace : B.complex.space=convexHull ℝ (V : Set (E d)))
    (hQ : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d)))) :
    ∃ a κring : ℝ, 0<a ∧ 0<κring ∧
      ∀ (R : BoundaryFittedMesh Q) (κ : ℝ), R.ShapeBound κ →
        traceFaceSets R (frontier (Q : Set (E d)))=
          traceFaceSets B (frontier (Q : Set (E d))) →
        ∀ N : ℕ, ∃ F : BoundaryFittedMesh Q,
          traceFaceSets F (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) ∧
          (∀ s∈R.complex.faces,
            s.image (scalarBoundaryMap (lowShellDyadicScale N))∈F.complex.faces) ∧
          (∀ s∈F.complex.faces,
            (∃ t∈R.complex.faces,s=t.image (scalarBoundaryMap (lowShellDyadicScale N))) ∨
              Disjoint (convexHull ℝ (s : Set (E d)))
                (lowShellDyadicScale N • (Q : Set (E d)))) ∧
          lowShellDyadicScale N*min R.minDiameter a≤F.minDiameter ∧
          F.ShapeBound (max κ κring) := by
  obtain ⟨C,a,κring,ha,hκring,hCspace,hCfinite,hCinner,hCouter,hCmin,hCshape⟩ :=
    exists_centered_two_template_collar_bounds hd b V h0 B B hBspace hBspace
      (by norm_num : (0 : ℝ)<1/2) (by norm_num : (1/2 : ℝ)<1)
  have hQne : (Q : Set (E d)).Nonempty := by rw [hQ]; exact ⟨0,h0⟩
  refine ⟨a,κring,ha,hκring,?_⟩
  intro R κ hRshape htrace N
  have hRmin : 0≤R.minDiameter := by
    obtain ⟨s,hs⟩ := (R.minDiameter_isLeast hQne).1
    rw [← hs]
    exact diam_nonneg
  have hm : 0≤min R.minDiameter a := le_min hRmin ha.le
  induction N with
  | zero =>
      refine ⟨R,htrace,?_,?_,?_,?_⟩
      · intro s hs
        simpa only [lowShellDyadicScale_zero,lowShell_scalar_face_one] using hs
      · intro s hs
        refine Or.inl ⟨s,hs,?_⟩
        simp only [lowShellDyadicScale_zero,lowShell_scalar_face_one]
      · simpa only [lowShellDyadicScale_zero,one_mul] using min_le_left R.minDiameter a
      · intro s
        exact ⟨(hRshape s).1,(hRshape s).2.trans (le_max_left _ _)⟩
  | succ N ih =>
      obtain ⟨F,hFtrace,hFcore,hFoutside,hFmin,hFshape⟩ := ih
      obtain ⟨F',hF'trace,hF'faces⟩ := lowShell_oneRing V h0 B hBspace hQ
        C hCspace hCfinite hCinner hCouter F hFtrace
      have hb := fitted_reference_minimum_shape F F' hQne C
        (by norm_num : (0 : ℝ)<1/2) hFshape hCmin hCshape hF'faces
      refine ⟨F',hF'trace,?_,?_,?_,?_⟩
      · intro s hs
        have hscaled : (s.image (scalarBoundaryMap (lowShellDyadicScale N))).image
            (scalarBoundaryMap (1/2))∈F'.complex.faces := by
          rw [hF'faces]
          exact Or.inl ((scalarBoundaryComplex_mem_faces F.complex (1/2)
            (by norm_num) _).mpr ⟨_,hFcore s hs,rfl⟩)
        simpa only [lowShell_scalar_face_comp,lowShellDyadicScale_succ] using hscaled
      · intro s hs
        rw [hF'faces] at hs
        rcases hs with hs | hs
        · obtain ⟨t,ht,rfl⟩ := (scalarBoundaryComplex_mem_faces F.complex (1/2)
            (by norm_num) s).mp hs
          rcases hFoutside t ht with ⟨u,hu,rfl⟩ | hmiss
          · exact Or.inl ⟨u,hu,by
              rw [lowShell_scalar_face_comp,lowShellDyadicScale_succ]⟩
          · apply Or.inr
            rw [convexHull_finset_affineImage]
            apply Set.disjoint_left.mpr
            rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
            have he' : (1/2 : ℝ) • (lowShellDyadicScale N • z)=
                (1/2 : ℝ) • y := by
              simpa only [smul_smul,lowShellDyadicScale_succ,scalarBoundaryMap_apply] using he
            have hyz := scalarBoundaryMap_injective (1/2 : ℝ) (by norm_num) he'
            exact Set.disjoint_left.mp hmiss hy ⟨z,hz,hyz⟩
        · apply Or.inr
          apply Set.disjoint_left.mpr
          rintro x hx ⟨z,hz,he⟩
          have hxC := C.convexHull_subset_space hs hx
          rw [hCspace] at hxC
          apply hxC.2
          rw [← he,lowShellDyadicScale_succ]
          dsimp only
          rw [mul_smul,interior_smul₀ (by norm_num : (1/2 : ℝ)≠0)]
          refine ⟨lowShellDyadicScale N • z,?_,rfl⟩
          exact lowShell_scalar_open_subset V h0 (lowShellDyadicScale_pos N).le
            (lowShellDyadicScale_le_one N) ⟨z,hQ ▸ hz,rfl⟩
      · apply le_trans _ hb.1
        apply le_min
        · rw [lowShellDyadicScale_succ]
          nlinarith [hFmin]
        · have hp : lowShellDyadicScale (N+1)*min R.minDiameter a≤
              min R.minDiameter a := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (lowShellDyadicScale_le_one (N+1)) hm
          exact hp.trans (min_le_right _ _)
      · intro s
        have hs := hb.2 s
        exact ⟨hs.1,by simpa only [max_assoc,max_self] using hs.2⟩

/-- A positive canonical h-minimum converts the actual ring minimum to
the uniform scale-times-h estimate needed by the nonlinear host. -/
theorem lowShell_ring_minimum_from_resolution {a Cm h m : ℝ}
    (ha : 0<a) (hCm : 0<Cm) (hh : 0<h) (hh1 : h≤1)
    (hmin : Cm*h≤m) (N : ℕ) :
    lowShellDyadicScale N*min Cm a*h≤lowShellDyadicScale N*min m a := by
  have hsmall : min Cm a*h≤min m a := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left Cm a) hh.le).trans hmin
    · exact (mul_le_mul_of_nonneg_left hh1 (le_min hCm.le ha.le)).trans
        (by simpa only [mul_one] using min_le_right Cm a)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsmall (lowShellDyadicScale_pos N).le

end RitzPk.Completion.Geometry.Host
