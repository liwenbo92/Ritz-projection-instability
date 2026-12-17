import RitzPk.Completion.Geometry.PersistentFixedCertificate
import RitzPk.Completion.Geometry.PersistentReferenceReservoir

/-!
# The actual fresh sibling H10 bank, before every persistent history

The fixed canonical-to-reservoir affine map is selected once. Every fresh
host map is its composition with the literal dyadic sibling similarity.
The current reservoir state supplies the actual host-basis identity and
original raw parent map. All host hypotheses of the H10 producer are
therefore proved here, rather than handed to the infinite recursion.
The returned filling/certificate mesh is exactly the mesh of `S.step`.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference
open scoped Classical Topology

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}

/-- The center is written so `c + delta*x` is exactly the declared
sibling affine map, with no centering assumption on the reservoir. -/
def siblingCenter (I : Grid.InitialReservoir R) (m : ℕ) : E d :=
  I.origin+dyadic m • (I.basis (Fin.last d)-I.origin)-dyadic m • I.origin

def siblingSimilarity (I : Grid.InitialReservoir R) (m : ℕ) : E d≃ᵃ[ℝ]E d :=
  cutPhysicalSimilarity (siblingCenter I m) (dyadic m) (dyadic_pos m)

@[simp] theorem siblingSimilarity_basis (I : Grid.InitialReservoir R) (m : ℕ)
    (a : Fin (d+1)) :
    siblingSimilarity I m (I.basis a)=
      I.origin+dyadic m • (I.basis (Fin.last d)-I.origin)+dyadic m • (I.basis a-I.origin) := by
  simp only [siblingSimilarity,cutPhysicalSimilarity_apply,siblingCenter,smul_sub]
  abel

theorem siblingSimilarity_dist (I : Grid.InitialReservoir R) (m : ℕ) (x y : E d) :
    dist (siblingSimilarity I m x) (siblingSimilarity I m y)=dyadic m*dist x y := by
  simp only [siblingSimilarity,cutPhysicalSimilarity_apply,dist_eq_norm,add_sub_add_left_eq_sub,
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (dyadic_pos m)]

/-- This is equality with the actual current sibling reference carrier. -/
theorem siblingSimilarity_image {I : Grid.InitialReservoir R} {level : ℕ}
    (S : ReservoirState I level) (gap : ℕ) (hgap : 0<gap) :
    siblingSimilarity I (level+gap) '' affineBasisHull I.basis=
      ((S.fine gap).mesh.T (S.host gap hgap)).refCell := by
  rw [affineBasisHull]
  change (siblingSimilarity I (level+gap)).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull,
    ←Set.range_comp]
  change convexHull ℝ (Set.range (siblingSimilarity I (level+gap) ∘ I.basis)) = _
  have he : siblingSimilarity I (level+gap) ∘ I.basis=
      orderedReferenceBasis (S.fine gap).mesh (S.fineOrder gap) (S.host gap hgap) := by
    funext a
    exact (siblingSimilarity_basis I _ a).trans (S.host_basis gap hgap a).symm
  rw [he]
  exact orderedReferenceBasis_hull _ _ _

/-- Exact reference size of the actual fresh host; all filling children
are subsequently bounded above by this same reference diameter. -/
theorem host_referenceDiameter {I : Grid.InitialReservoir R} {level : ℕ}
    (S : ReservoirState I level) (gap : ℕ) (hgap : 0<gap) :
    diam ((S.fine gap).mesh.T (S.host gap hgap)).refCell=
      dyadic (level+gap)*diam (affineBasisHull I.basis) := by
  rw [←siblingSimilarity_image S gap hgap]
  have he : (siblingSimilarity I (level+gap) : E d→E d)=
      (fun x=>siblingCenter I (level+gap)+dyadic (level+gap) • x) := by
    funext x
    exact cutPhysicalSimilarity_apply _ _ _ x
  rw [he]
  exact diam_similarity _ _ _ (dyadic_pos _)

def siblingReferenceMap (I : Grid.InitialReservoir R)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (m : ℕ) : E d≃ᵃ[ℝ]E d :=
  (AffineSimplexNormalization.basisEquiv q I.basis).trans (siblingSimilarity I m)

theorem siblingReferenceMap_image {I : Grid.InitialReservoir R} {level : ℕ}
    (S : ReservoirState I level) (gap : ℕ) (hgap : 0<gap)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) :
    siblingReferenceMap I q (level+gap) '' affineBasisHull q=
      ((S.fine gap).mesh.T (S.host gap hgap)).refCell := by
  change (siblingSimilarity I (level+gap) ∘ AffineSimplexNormalization.basisEquiv q I.basis) ''
    affineBasisHull q=_
  rw [Set.image_comp,AffineSimplexNormalization.basisEquiv_image]
  exact siblingSimilarity_image S gap hgap

theorem siblingReferenceMap_scaled_bounds (I : Grid.InitialReservoir R)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) {C : ℝ} (hC : 0<C)
    (he : ∀x y,dist x y/C≤dist (AffineSimplexNormalization.basisEquiv q I.basis x)
      (AffineSimplexNormalization.basisEquiv q I.basis y) ∧
      dist (AffineSimplexNormalization.basisEquiv q I.basis x)
        (AffineSimplexNormalization.basisEquiv q I.basis y)≤C*dist x y)
    (m : ℕ) :
    ∀x y,(dyadic m/C)*dist x y≤dist (siblingReferenceMap I q m x)
        (siblingReferenceMap I q m y) ∧
      dist (siblingReferenceMap I q m x) (siblingReferenceMap I q m y)≤
        (dyadic m*C)*dist x y := by
  intro x y
  simp only [siblingReferenceMap,AffineEquiv.trans_apply,siblingSimilarity_dist]
  constructor
  · calc
      (dyadic m/C)*dist x y=dyadic m*(dist x y/C) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (he x y).1 (dyadic_pos m).le
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (he x y).2 (dyadic_pos m).le

/-- One original chart constant controls every raw cell through arbitrary
finite history. No current reference diameter enters this raw bound. -/
theorem RawSubdivision.common_biLipschitz (A : RawSubdivision R) (a : Fin A.mesh.n) :
    ClosedCellBiLipschitz (A.mesh.T a) (FixedChart.commonChartBound R) := by
  refine ⟨FixedChart.commonChartBound_pos R,?_⟩
  intro x hx y hy
  rw [A.forward_eq a]
  exact (FixedChart.common_biLipschitz R (A.parent a)).2
    x (A.referenceInto a hx) y (A.referenceInto a hy)

/-- Produced data for the recursion. No state-specific geometry, host
completion or desired reaction estimate is assumed by its producer. -/
structure SiblingBank (I : Grid.InitialReservoir R) (k : ℕ) where
  (a rho energy normBase signal gamma reaction kappaRef : ℝ)
  a_pos : 0<a
  rho_pos : 0<rho
  rho_lt_one : rho<1
  energy_pos : 0<energy
  normBase_gt_one : 1<normBase
  signal_pos : 0<signal
  gamma_gt_one : 1<gamma
  reaction_pos : 0<reaction
  kappaRef_pos : 0<kappaRef
  insert : ∀level (S : ReservoirState I level) gap (hgap : 0<gap) n,
    Nonempty (HostInsertion (S.fine gap).realization (S.host gap hgap) k
      (dyadic (level+gap)) n a rho energy normBase signal gamma reaction kappaRef)

/-- The canonical inputs, fixed affine bounds and HPOS constants are all
chosen before `level`, the actual state, the gap and the source depth. -/
theorem siblingBank_of_seed (I : Grid.InitialReservoir R) (Seed : EnclosedSeed d k)
    (hd : 2≤d) (hk : 1≤k) : Nonempty (SiblingBank I k) := by
  let q := SuppliedFamily.canonicalReferenceBasis Seed
  obtain ⟨C,hC,hchange⟩ := basisChange_bounds (by omega : 0<d) q I.basis
  obtain ⟨a,ρ,E,Benergy,c,γ,Creact,κ,ha,hρ,hρ1,hE,hB,hc,hγ,hCreact,hκ,hinsert⟩ :=
    hostInsertions_of_enclosedSeed Seed hd hk (FixedChart.commonChartBound R) C
      (FixedChart.commonChartBound_pos R) hC
  refine ⟨{
    a:=a,rho:=ρ,energy:=E,normBase:=Benergy,signal:=c,gamma:=γ,
    reaction:=Creact,kappaRef:=κ,a_pos:=ha,rho_pos:=hρ,rho_lt_one:=hρ1,
    energy_pos:=hE,normBase_gt_one:=hB,signal_pos:=hc,gamma_gt_one:=hγ,
    reaction_pos:=hCreact,kappaRef_pos:=hκ,insert:=?_ }⟩
  intro level S gap hgap n
  let e := siblingReferenceMap I q (level+gap)
  have hT := (S.subdivision.trans (S.fine gap)).common_biLipschitz (S.host gap hgap)
  exact hinsert D (S.fine gap).realization (S.host gap hgap) (dyadic (level+gap))
    (dyadic_pos _) e (siblingReferenceMap_image S gap hgap q) hT
    (siblingReferenceMap_scaled_bounds I q hC hchange _) n

end RitzPk.Completion.Geometry.PersistentFixed
