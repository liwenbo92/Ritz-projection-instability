import RitzPk.Geometry.CanonicalDualSobolev

/-! # Every legal full-cap tree as an actual completed Sobolev field

The complete core assembler is joined to the produced fixed collar for
the actual root of an arbitrary legal full-cap tree. This includes both
the finite minimizer and a stationary-frame competitor with the same
genuine terminal cap lift. All terminal kernel coordinates remain legal.

The actual-open hypotheses are kept exactly as in CanonicalDualSobolev.
Mixed physical energies are constructed before the difference identity;
no physical energy identity or H01 membership is an input assumption.
Source candidates only: no local elaboration or kernel check.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)

def fullCapRoot {n : ℕ} (u : G.LegalPhysicalCapTree g k hk n) : G.Trace g k :=
  (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk) u.val

def fullTreeCoreCollarPair (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : G.coreCollarFieldPair (G.finiteCore n) k :=
  ⟨(G.assemblePhysicalCapTree g k hk n c u,
    G.collarRawSection g k (c,G.fullCapRoot g k hk u)),by
    change G.coreRawTrace (G.finiteCore n) k (G.assemblePhysicalCapTree g k hk n c u) =
      G.collarInnerTrace k (G.collarRawSection g k (c,G.fullCapRoot g k hk u))
    rw [G.collarRawSection_innerTrace g k hk]
    funext y
    exact G.assemblePhysicalCapTree_root g k hk n c u y⟩

def fullTreeCoreCollarOuterZero (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : G.coreCollarOuterZero n k :=
  ⟨G.fullTreeCoreCollarPair g k hk n c u,by
    change G.collarOuterTrace k
      (G.collarRawSection g k (c,G.fullCapRoot g k hk u)) = 0
    exact G.collarRawSection_outerTrace g k hk c _⟩

def fullTreeDualField (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : meshMatchedPk (G.completedMesh n) k :=
  G.completedFieldAssembly n k (G.fullTreeCoreCollarPair g k hk n c u)

def fullTreeDualOuterZero (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : G.completedOuterZero n k :=
  G.completedOuterZeroEquiv n k (G.fullTreeCoreCollarOuterZero g k hk n c u)

@[simp] theorem fullTreeDualOuterZero_val (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) :
    (G.fullTreeDualOuterZero g k hk n c u).val = G.fullTreeDualField g k hk n c u := rfl

theorem fullTreeDualField_mixed_energy (hd : 2 ≤ d) (n : ℕ) (c a : ℝ)
    (u v : G.LegalPhysicalCapTree g k hk n) :
    meshFieldEnergy (G.completedMesh n) k
      (G.fullTreeDualField g k hk n c u) (G.fullTreeDualField g k hk n a v) =
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) u.val v.val +
      meshFieldEnergy G.collarMesh k
        (G.collarRawSection g k (c,G.fullCapRoot g k hk u))
        (G.collarRawSection g k (a,G.fullCapRoot g k hk v)) := by
  unfold fullTreeDualField
  rw [G.completedFieldAssembly_energy]
  change meshFieldEnergy (G.finiteCore n).val k
      (G.assemblePhysicalCapTree g k hk n c u) (G.assemblePhysicalCapTree g k hk n a v) +
      meshFieldEnergy G.collarMesh k
        (G.collarRawSection g k (c,G.fullCapRoot g k hk u))
        (G.collarRawSection g k (a,G.fullCapRoot g k hk v)) = _
  rw [G.assemblePhysicalCapTree_energy g k hk hd]

variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

def fullTreeDualFull (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : G.completedFullPk n k :=
  (G.completedSobolevEquiv hconv hactual n k).symm
    (G.fullTreeDualOuterZero g k hk n c u)

abbrev fullTreeDualH01 (n : ℕ) (c : ℝ)
    (u : G.LegalPhysicalCapTree g k hk n) : H01 G.outer :=
  (G.fullTreeDualFull g k hk hconv hactual n c u : H01 G.outer)

theorem fullTreeDualH01_mixed_energy (hd : 2 ≤ d) (n : ℕ) (c a : ℝ)
    (u v : G.LegalPhysicalCapTree g k hk n) :
    H01_dirichlet G.outer
      (G.fullTreeDualH01 g k hk hconv hactual n c u)
      (G.fullTreeDualH01 g k hk hconv hactual n a v) =
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) u.val v.val +
      meshFieldEnergy G.collarMesh k
        (G.collarRawSection g k (c,G.fullCapRoot g k hk u))
        (G.collarRawSection g k (a,G.fullCapRoot g k hk v)) := by
  have he := G.completedSobolevEquiv_symm_energy hconv hactual n k
    (G.fullTreeDualOuterZero g k hk n c u) (G.fullTreeDualOuterZero g k hk n a v)
  exact he.trans (G.fullTreeDualField_mixed_energy g k hk hd n c a u v)

/-- Equal raw roots use the literal same collar section. Its four mixed
terms cancel in the physical H01 difference, not by deleting the collar
or by assuming that a zero trace has zero flux. -/
theorem fullTreeDualH01_difference_energy (hd : 2 ≤ d) (n : ℕ) (c : ℝ)
    (u v : G.LegalPhysicalCapTree g k hk n)
    (hroot : G.fullCapRoot g k hk u = G.fullCapRoot g k hk v) :
    ‖H01_gradient G.outer
      (G.fullTreeDualH01 g k hk hconv hactual n c u -
       G.fullTreeDualH01 g k hk hconv hactual n c v)‖^2 =
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) u.val u.val -
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) u.val v.val -
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) v.val u.val +
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) v.val v.val := by
  let U := G.fullTreeDualH01 g k hk hconv hactual n c u
  let V := G.fullTreeDualH01 g k hk hconv hactual n c v
  have hexp : H01_dirichlet G.outer (U-V) (U-V) =
      H01_dirichlet G.outer U U - H01_dirichlet G.outer U V -
      H01_dirichlet G.outer V U + H01_dirichlet G.outer V V := by
    change inner ℝ (H01_gradient G.outer (U-V)) (H01_gradient G.outer (U-V)) = _
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
    change _ = inner ℝ (H01_gradient G.outer U) (H01_gradient G.outer U) -
      inner ℝ (H01_gradient G.outer U) (H01_gradient G.outer V) -
      inner ℝ (H01_gradient G.outer V) (H01_gradient G.outer U) +
      inner ℝ (H01_gradient G.outer V) (H01_gradient G.outer V)
    ring
  rw [← H01_dirichlet_self_eq_norm_gradient_sq]
  change H01_dirichlet G.outer (U-V) (U-V) = _
  rw [hexp]
  dsimp only [U,V]
  rw [G.fullTreeDualH01_mixed_energy g k hk hconv hactual hd,
    G.fullTreeDualH01_mixed_energy g k hk hconv hactual hd,
    G.fullTreeDualH01_mixed_energy g k hk hconv hactual hd,
    G.fullTreeDualH01_mixed_energy g k hk hconv hactual hd]
  rw [hroot]
  ring

end PhysicalFrameGeometry
end RitzPk
