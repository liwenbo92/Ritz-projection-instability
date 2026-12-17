import RitzMain.Realization.UniformHostCollarCover
import RitzMain.Geometry.UniformHostSeedFit

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ}

/-- Unlike the protected centered family, this family allows the marked
origin to be any point with the specified whole-ball clearance. -/
def lowShellBallHostFamily (d : ℕ) (M r : ℝ) :
    Set (Fin (d+1) → E d) :=
  {v | ‖v‖ ≤ M ∧ closedBall (0 : E d) r ⊆ convexHull ℝ (range v)}

theorem lowShellBallHostFamily_compact (d : ℕ) (M r : ℝ) :
    IsCompact (lowShellBallHostFamily d M r) := by
  have hn : IsClosed {v : Fin (d+1) → E d | ‖v‖ ≤ M} :=
    isClosed_le continuous_norm continuous_const
  have hc : IsClosed (lowShellBallHostFamily d M r) :=
    hn.inter (isClosed_fixed_ball_in_finite_hull r)
  apply IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Fin (d+1) → E d) M) hc
  intro v hv
  simpa only [mem_closedBall,dist_zero_right] using hv.1

theorem lowShellBallHostFamily_fullSpan {M r : ℝ} (hr : 0<r)
    {v : Fin (d+1) → E d} (hv : v∈lowShellBallHostFamily d M r) :
    affineSpan ℝ (range v)=⊤ := by
  have hb : ball (0 : E d) r ⊆ convexHull ℝ (range v) :=
    ball_subset_closedBall.trans hv.2
  exact affineSpan_eq_top_of_nonempty_interior
    ⟨0,interior_maximal hb isOpen_ball (mem_ball_self hr)⟩

theorem lowShellBallHostFamily_independent {M r : ℝ} (hr : 0<r)
    {v : Fin (d+1) → E d} (hv : v∈lowShellBallHostFamily d M r) :
    AffineIndependent ℝ v := by
  have htop := lowShellBallHostFamily_fullSpan hr hv
  have hspan : vectorSpan ℝ (range v)=⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (E d) (E d) htop
  apply (affineIndependent_iff_finrank_vectorSpan_eq (k := ℝ) v
    (by simp : Fintype.card (Fin (d+1))=d+1)).mpr
  rw [hspan,finrank_top]
  exact finrank_euclideanSpace_fin

def lowShellBallHostBasis {M r : ℝ} (hr : 0<r)
    (v : lowShellBallHostFamily d M r) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨v.val,lowShellBallHostFamily_independent hr v.property,
    lowShellBallHostFamily_fullSpan hr v.property⟩

@[simp] theorem lowShellBallHostBasis_apply {M r : ℝ} (hr : 0<r)
    (v : lowShellBallHostFamily d M r) (i : Fin (d+1)) :
    lowShellBallHostBasis hr v i=v.val i := rfl

/-- The fixed-ball enlargement has genuine nondegenerate limits. The
inner scale and both positive cell-size constants precede every member;
the actual collar is supplied by finite fixed-host triangulations and
the verified P1 small-displacement homeomorphisms. -/
theorem exists_lowShell_uniformBallHostCollars [NeZero d]
    (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (D B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hDspace : D.space=convexHull ℝ (V : Set (E d))) (hDfinite : D.faces.Finite)
    (hBspace : B.space=frontier (convexHull ℝ (V : Set (E d))))
    (hBfinite : B.faces.Finite) (hBD : B≤D)
    (hsub : ∀ s∈B.faces, ∃ G∈properSupportingFaces (convexHull ℝ (V : Set (E d))),
      (s : Set (E d))⊆G)
    (M r : ℝ) (hr : 0<r) :
    ∃ (ρ : ℝ) (hρ : 0<ρ), ∃ a b : ℝ, ∃ N : ℕ,
      0<a ∧ 0<b ∧
      ∀ q : AffineBasis (Fin (d+1)) ℝ (E d),
        ‖(q : Fin (d+1) → E d)‖≤M →
        closedBall (0 : E d) r⊆affineBasisHull q →
        ∃ T : FilledHostCollar (scalarBoundaryComplex D ρ hρ.ne')
            (scalarBoundaryComplex B ρ hρ.ne') q,
          UniformPhysicalCollarBounds T.collar a b N := by
  let K := lowShellBallHostFamily d M r
  let basis : K → AffineBasis (Fin (d+1)) ℝ (E d) := lowShellBallHostBasis hr
  have hball (p : K) : closedBall (0 : E d) r⊆affineBasisHull (basis p) := p.property.2
  have hzero (p : K) : (0 : E d)∈interior (affineBasisHull (basis p)) :=
    interior_maximal (ball_subset_closedBall.trans (hball p)) isOpen_ball (mem_ball_self hr)
  obtain ⟨ρ,hρ,hscale,hzeroρ,hfit⟩ := exists_uniform_scaled_seed_fit_of_common_ball
    V h0 (fun p : K => affineBasisHull (basis p)) r hr hball
  let Dρ := scalarBoundaryComplex D ρ hρ.ne'
  let Bρ := scalarBoundaryComplex B ρ hρ.ne'
  have hDρ : Dρ.space=convexHull ℝ (scaledPolytopeVertices ρ V : Set (E d)) := by
    rw [scalarBoundaryComplex_space,hDspace,hscale]
  have hclosed : IsClosed Dρ.space := by
    rw [hDρ]
    exact ((scaledPolytopeVertices ρ V).finite_toSet.isCompact_convexHull ℝ).isClosed
  have hzeroD : (0 : E d)∈Dρ.space := hDρ ▸ interior_subset hzeroρ
  have htemplates (p : K) : Nonempty (FilledHostCollar Dρ Bρ (basis p)) := by
    exact exists_filledHostCollar_at_scale V (basis p) h0 (hzero p) ρ hρ
      (hfit p) D B hDspace hDfinite hBspace hBfinite hBD hsub
  let T (p : K) : FilledHostCollar Dρ Bρ (basis p) := Classical.choice (htemplates p)
  obtain ⟨centers,ε,a,b,N,hε,ha,hb,hcover⟩ := exists_finiteCover_fixedCoreCollars
    K (lowShellBallHostFamily_compact d M r) basis (fun _ => rfl)
    hzero Dρ Bρ hclosed hzeroD T
  refine ⟨ρ,hρ,a,b,N,ha,hb,?_⟩
  intro q hnorm hballq
  let qK : K := ⟨q,hnorm,hballq⟩
  have hq : basis qK=q := by
    apply DFunLike.ext
    intro i
    rfl
  obtain ⟨p,hp,hnear,F,hbound⟩ := hcover qK
  have hex : ∃ T' : FilledHostCollar Dρ Bρ (basis qK),
      UniformPhysicalCollarBounds T'.collar a b N :=
    ⟨(T p).transport F hclosed,hbound⟩
  exact hq ▸ hex

end RitzPk.Completion.Geometry.Host
