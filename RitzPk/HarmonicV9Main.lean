import RitzPk.HarmonicV9Growth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Completion.Inputs Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

theorem separated (hd : 2 ≤ d) {B : Sequence Ω} {idx : ℕ → ℕ}
    {R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh}
    (h : Excluded B idx R) :
    Pairwise (fun i j => Disjoint ((B.realization (idx i)).mesh.T (R i).host).cell
      ((B.realization (idx j)).mesh.T (R j).host).cell) := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h
  have aux (i j : ℕ) (hij : i < j) :
      Disjoint ((B.realization (idx i)).mesh.T (R i).host).cell
        ((B.realization (idx j)).mesh.T (R j).host).cell := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have a := (hh i j hij).2.2.2 x hx x hy
    rw [dist_self] at a
    exact (mul_pos (by norm_num : (0:ℝ)<2)
      (Completion.Geometry.FixedChart.diameters_pos (by omega) (B.realization (idx j)).mesh).2).not_ge a.le
  intro i j hij
  rcases lt_or_gt_of_ne hij with l|l
  · exact aux i j l
  exact (aux j i l).symm

def Selected (B : IntrinsicApproximation.Sequence Ω) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ) : Prop :=
  ∃ F : IntrinsicStrongFamily Ω hd .nonnegative C ell Λ ν,
    ∃ idx : ℕ → ℕ, Tendsto idx atTop atTop ∧
    ∃ R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh,
      (∀ j, F.stage j = IntrinsicStage.ofMesh (R j).mesh (fun _ => k)) ∧
      (∀ j, (B.realization (idx j)).mesh.WholeMapAffine (R j).host) ∧
      (∀ j, tsupport (F.source j : E d → ℝ) ⊆
        ((B.realization (idx j)).mesh.T (R j).host).cell) ∧
      (∀ j, Λ*((B.realization (idx j)).mesh.maxDiameter)^ν ≤ (R j).mesh.minDiameter) ∧
      MeshApproximation (fun j => (R j).mesh) (fun _ _ => k) ∧
      MeshRitzConverges (fun j => (R j).mesh) (fun _ _ => k) hd ∧
      Excluded B idx R ∧
      (3 ≤ d → SumRate hd k (fun j => (R j).mesh) C (fun j => F.source j)) ∧
      (3 ≤ d → Selection.FixedOnMeshes hd k (fun j => (R j).mesh) C ell)

theorem select (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : IntrinsicApproximation.Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : IntrinsicApproximation.CatalogueFine B)
    (neighbors : IntrinsicApproximation.LocalNeighborComparability B)
    (bad : IntrinsicApproximation.VanishingBadVolume B)
    (clusters : IntrinsicApproximation.BoundedExceptionalClusters B) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν a q : ℝ, 0 < Λ → 1 < ν → 0 < a → q < ν →
      Windows (clusterSupply B fine) ell a q → Selected B k hd C ell Λ ν := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨P,x,r,hr,heq,hx,hrow⟩ := supported_row hd k hk S B.shape B.shape_pos Ω hne ell
  obtain ⟨N,hn⟩ := eventually_atTop.mp (choices (by omega) B fine neighbors bad hr hx)
  have happ := IntrinsicApproximation.allLaterDensity_of_boundedClusters
    (by omega) B k hk fine neighbors bad clusters
  refine ⟨P.C,?_⟩
  intro Λ ν a q hΛ hν ha hq hw
  obtain ⟨W₀⟩ := exists_clock hd (clusterSupply B fine) ell Λ (1+ν-q) P.a a q P.τ P.β
    hell hΛ (by linarith) P.ha ha P.hτ P.hβ hw N
  obtain ⟨W,hz⟩ := advance hd (P.ha) ha P.hτ P.hτ1 hell hr W₀
  let Q₀ := fun j (z : E d) => ∃ i, z ∈ ((B.realization (W.index j)).mesh.T i).cell ∧
    CleanHost (B.realization (W.index j)).mesh (closedBall x r) i
  obtain ⟨p,hp⟩ := recursive_pick (r := r) Q₀ (fun j => hn _ (W.ready j) j)
  choose i hp' hi using fun j => (hp j).2
  choose Q hQ hs hzdual using fun j => hrow _ (B.realization (W.index j)).faceToFace
    (B.shapes (W.index j)) (i j) (hi j) j
  obtain ⟨F,hF,he,hg⟩ := assemble_rows hd hell B fine hΛ hν W Q
  have hnew : MeshApproximation (fun j => (Q j).R.mesh) (fun _ _ => k) := by
    intro u ε hε
    filter_upwards [W.cofinal.eventually (happ u ε hε)] with j hj
    obtain ⟨v,hv⟩ := hj
    exact ⟨⟨v.val,(Q j).R.fullSpace_le k v.property⟩,hv⟩
  have hex : Excluded B W.index (fun j => (Q j).R) := by
    apply package hr hx (by omega) p hz
    intro j
    rw [hQ j]
    exact ⟨(hp j).1,hp' j,hi j⟩
  refine ⟨F,W.index,W.cofinal,fun j => (Q j).R,hF,fun j => (Q j).affine,
    fun j => ?_,hg,hnew,meshRitzConverges_of_approximation _ _ hd hnew,hex,?_,fun hd3 => Selection.unit hd3 F _ hF⟩
  · rw [he j,hQ j]
    exact (hs j).trans interior_subset
  intro hd3
  rw [show (fun j => (F.source j : E d → ℝ)) = fun j => ((Q j).cert.input : E d → ℝ) from funext he]
  refine rate hd Q ?_ ?_ ?_ (separated hd hex) (fun j =>
    (Q j).decay hd3 hell (W.time_nonneg j) (W.energyGate j))
  · intro j
    rw [hQ j]
    exact hs j
  · intro j
    rw [hQ j]
    exact hzdual j
  intro j
  rw [hQ j,heq]
  exact (hi j).1

theorem exclude_E2 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    {μ : ℝ} (hμ : 0 < μ) (hu : Uniform B μ)
    (bad : VanishingBadVolume B) (clusters : BoundedExceptionalClusters B) (hell : 0 < ell)
    (supply : (∃ (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ m ≥ N, ∃ i,
       a*dyadic m ≤ (B.realization i).mesh.maxDiameter ∧
       (B.realization i).mesh.maxDiameter ≤ b*dyadic m) ∨
      (∃ K A T : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ t ≥ T, ∃ i,
        t ≤ Real.log (1/(B.realization i).mesh.maxDiameter) ∧
        Real.log (1/(B.realization i).mesh.maxDiameter) ≤ K*t+A)) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → Selected B k hd C ell Λ ν := by
  obtain ⟨C,hC⟩ := select hd k hk B hne fine (neighbors hμ hu) bad clusters hell
  let S := clusterSupply B fine
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  rcases supply with ⟨a,b,N,ha,hb,h⟩|⟨K,A,T,hK,hA,h⟩
  · apply hC Λ ν (μ*a/b) 1 hΛ hν (by positivity) hν
    apply change_unit hd S hell
    apply late_dyadic hd S (mul_pos hμ ha) hb N
    intro m hm
    obtain ⟨i,hi,hi'⟩ := h m hm
    exact ⟨i,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hi hμ.le).trans (hu i),hi'⟩
  · apply hC Λ ν μ 1 hΛ hν hμ hν
    apply change_unit hd S hell
    apply natural_windows S (T := T) hK hA
    intro t ht
    obtain ⟨i,hi,hj⟩ := h t ht
    exact ⟨i,hi,hj,hu i⟩
end RitzPk.AffineInterior.Harmonic
end
