import RitzMain.Realization.UniformHostCollarCover

/-! Actual collar templates and finite perturbation neighborhoods for all
centered shape-controlled normalized hosts. -/

set_option autoImplicit false
open Set Metric
open scoped Classical Pointwise
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev

variable {d : ℕ}

structure NormalizedHostCollarFamily (D B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (diamBound inradiusBound : ℝ) where
  coreClosed : IsClosed D.space
  hosts : Set (Fin (d + 1) → E d)
  compact : IsCompact hosts
  admits : ∀ p : Fin (d + 1) → E d, (∑ i, p i) = 0 →
    Metric.diam (convexHull ℝ (range p)) ≤ diamBound →
    inradiusBound ≤ physicalInradius (convexHull ℝ (range p)) → p ∈ hosts
  basis : hosts → AffineBasis (Fin (d + 1)) ℝ (E d)
  basisCoe : ∀ p, ⇑(basis p) = p.val
  commonBall : ∀ p, closedBall (0 : E d) (inradiusBound / (2 * (d + 1 : ℝ))) ⊆
    affineBasisHull (basis p)
  templates : ∀ p, FilledHostCollar D B (basis p)
  centers : Finset hosts
  radius : hosts → ℝ
  radius_pos : ∀ p, 0 < radius p
  lower : ℝ
  upper : ℝ
  cellCount : ℕ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  covered : ∀ q : hosts, ∃ p ∈ centers, q.val ∈ ball p.val (radius p) ∧
    ∃ F : FixedCoreHostDeformation (templates p).filled D (basis p) (basis q),
      UniformPhysicalCollarBounds ((templates p).transport F coreClosed).collar lower upper cellCount

namespace NormalizedHostCollarFamily

/-- The output is a literal filled collar on the given affine-basis simplex. -/
theorem exists_collar {D B : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {diamBound inradiusBound : ℝ} (F : NormalizedHostCollarFamily D B diamBound inradiusBound)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hcenter : (∑ i, b i) = 0)
    (hdiam : Metric.diam (affineBasisHull b) ≤ diamBound)
    (hrad : inradiusBound ≤ physicalInradius (affineBasisHull b)) :
    ∃ T : FilledHostCollar D B b, UniformPhysicalCollarBounds T.collar F.lower F.upper F.cellCount := by
  let q : F.hosts := ⟨b, F.admits b hcenter hdiam hrad⟩
  have hb : F.basis q = b := by
    apply DFunLike.ext
    exact congrFun (F.basisCoe q)
  obtain ⟨p, _hp, _hpq, G, hG⟩ := F.covered q
  have hex : ∃ T : FilledHostCollar D B (F.basis q),
      UniformPhysicalCollarBounds T.collar F.lower F.upper F.cellCount :=
    ⟨(F.templates p).transport G F.coreClosed, hG⟩
  exact hb ▸ hex

end NormalizedHostCollarFamily

set_option maxHeartbeats 1500000 in
/-- One positive similarity of the prescribed inner endpoint and a finite
list of actual double-buffer collar templates serve every normalized host.
The single inner similarity and all constants precede the host tuple. -/
theorem exists_normalizedHostCollarFamily [NeZero d]
    (Vp : Finset (E d)) (h0p : (0 : E d) ∈ interior (convexHull ℝ (Vp : Set (E d))))
    (D B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hDspace : D.space = convexHull ℝ (Vp : Set (E d))) (hDfinite : D.faces.Finite)
    (hBspace : B.space = frontier (convexHull ℝ (Vp : Set (E d))))
    (hBfinite : B.faces.Finite) (hBD : B ≤ D)
    (hsub : ∀ s ∈ B.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set (E d))),
      (s : Set (E d)) ⊆ G)
    (diamBound inradiusBound : ℝ) (hrad : 0 < inradiusBound) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ),
      (scalarBoundaryComplex D ρ hρ.ne').space = ρ • convexHull ℝ (Vp : Set (E d)) ∧
      Nonempty (NormalizedHostCollarFamily (scalarBoundaryComplex D ρ hρ.ne')
        (scalarBoundaryComplex B ρ hρ.ne') diamBound inradiusBound) := by
  obtain ⟨K, ρ, hK, hρ, hAdmit, hGeom, hScale, h0ρ, hFit⟩ :=
    exists_compact_host_family_uniform_seed_fit d Vp h0p diamBound inradiusBound hrad
  let basis (p : K) : AffineBasis (Fin (d + 1)) ℝ (E d) := by
    have hi := (hGeom p.val p.property).1
    exact ⟨p.val, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  have hbasis (p : K) : ⇑(basis p) = p.val := rfl
  have hball (p : K) : closedBall (0 : E d) (inradiusBound / (2 * (d + 1 : ℝ))) ⊆
      affineBasisHull (basis p) := by
    change _ ⊆ convexHull ℝ (range (basis p))
    rw [hbasis p]
    exact (hGeom p.val p.property).2.1
  have h0 (p : K) : (0 : E d) ∈ interior (affineBasisHull (basis p)) :=
    interior_maximal (ball_subset_closedBall.trans (hball p)) isOpen_ball (mem_ball_self (by positivity))
  let Dρ := scalarBoundaryComplex D ρ hρ.ne'
  let Bρ := scalarBoundaryComplex B ρ hρ.ne'
  have hDρ : Dρ.space = convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (E d)) := by
    change (scalarBoundaryComplex D ρ hρ.ne').space = _
    rw [scalarBoundaryComplex_space, hDspace, hScale]
  have hclosed : IsClosed Dρ.space := by
    rw [hDρ]
    exact ((scaledPolytopeVertices ρ Vp).finite_toSet.isCompact_convexHull ℝ).isClosed
  have hzeroD : (0 : E d) ∈ Dρ.space := hDρ ▸ interior_subset h0ρ
  have hfitted (p : K) : Nonempty (FilledHostCollar Dρ Bρ (basis p)) := by
    apply exists_filledHostCollar_at_scale Vp (basis p) h0p (h0 p) ρ hρ _
      D B hDspace hDfinite hBspace hBfinite hBD hsub
    change _ ⊆ interior ((1 / 2 : ℝ) • convexHull ℝ (range (basis p)))
    rw [hbasis p]
    exact hFit p.val p.property
  let T (p : K) : FilledHostCollar Dρ Bρ (basis p) := Classical.choice (hfitted p)
  obtain ⟨centers, ε, a, b, N, hε, ha, hb, hcovered⟩ :=
    exists_finiteCover_fixedCoreCollars K hK basis hbasis h0 Dρ Bρ hclosed hzeroD T
  exact ⟨ρ, hρ, hDρ.trans hScale, ⟨⟨hclosed, K, hK, hAdmit, basis, hbasis, hball, T,
    centers, ε, hε, a, b, N, ha, hb, hcovered⟩⟩⟩

/-- Use the same perturbed collar for any later actual core with the prescribed
inner trace, including varying depth. No affine deformation of that core is
used by this gluing step. -/
theorem FilledHostCollar.replaceCore
    {D B : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {b : AffineBasis (Fin (d + 1)) ℝ (E d)} (T : FilledHostCollar D B b)
    (hB : B.space = frontier D.space)
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.space = D.space) (hKfinite : K.faces.Finite) (hBK : B ≤ K) :
    ∃ R : _root_.Geometry.SimplicialComplex ℝ (E d),
      R.space = affineBasisHull b ∧ R.faces.Finite ∧ K ≤ R ∧ T.collar ≤ R ∧
      R.faces = K.faces ∪ T.collar.faces ∧ restrictComplex R D.space = K ∧
      restrictComplex R (frontier (affineBasisHull b)) = simplexBoundaryComplex b := by
  let P := D.space
  let Q := affineBasisHull b
  let R := joinSeedWithCollar P Q K T.collar B hK T.collarSpace hB hBK T.inner
  exact ⟨R, joinSeedWithCollar_space _ _ _ _ _ _ _ _ _ _ (T.coreInside.trans interior_subset),
    joinSeedWithCollar_finite_faces _ _ _ _ _ _ _ _ _ _ hKfinite T.collarFinite,
    joinSeedWithCollar_contains_core _ _ _ _ _ _ _ _ _ _,
    joinSeedWithCollar_contains_collar _ _ _ _ _ _ _ _ _ _, rfl,
    joinSeedWithCollar_restrict_core _ _ _ _ _ _ _ _ _ _,
    joinSeedWithCollar_restrict_outer _ _ _ _ _ _ _ _ _ _ _ T.coreInside T.outer⟩

end RitzMain.Geometry.Collar
