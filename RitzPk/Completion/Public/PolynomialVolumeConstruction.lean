import RitzPk.Completion.Public.PolynomialLowerConstruction
import RitzPk.Completion.Public.PolynomialModulusTransfer
import RitzPk.Completion.Public.VolumeNormalRate

/-!
# From fixed-domain grids to sharp moving histories

The error is evaluated on the actual volume maps. A single interpolation,
global displacement, and physical image pays every estimate at a stage.
The comparison with the original boundary modulus first enters when
selecting a schedule for a particular regularity class.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology
open NodalImage

variable {n k q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω q} {T : ReconstructedBoundaryReference P} {D : ℝ}

set_option maxHeartbeats 2200000 in
theorem volume_construction (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hD : 1 ≤ D)
    (grid : FineGrid T B k q (polynomialInterpolationError q (dilated T.realization q D))) :
    Nonempty (Construction hd T.realization T.core J.selected B k
      (everyClock q (polynomialInterpolationError q (dilated T.realization q D)))) := by
  let err := polynomialInterpolationError q (dilated T.realization q D)
  have hnn (h : ℝ) (hh : 0 < h) : 0 ≤ err h :=
    mul_nonneg (pow_nonneg hh.le _) (fullVolumeModulus_nonnegative T.realization q (D*h))
  have ht : Tendsto err (𝓝[>] 0) (𝓝 0) :=
    (VolumeOscillation.error_tends_zero T.realization reg D).mono_left nhdsWithin_le_nhds
  have hlo := mul_pos (show (0 : ℝ) < 2 by norm_num) grid.H.coarseLower_pos
  obtain ⟨G,m₀,cost,lift⟩ := uniform_budget (T := T) hd hq J err hnn ht
    (fun _ hC => volume_normal_rate hd hq J T reg hD hC)
    (fun S h => FineCurved S.mesh grid.up h) hB grid.shape_pos hlo (by
      intro L hL
      obtain ⟨A,F,I,hA,hF,hI,hjet⟩ :=
        modulus_chart (by omega) hq T.realization reg hD grid.shape_pos grid.upper_pos hL
      obtain ⟨C,hC,hglue⟩ := glue_errors_mod T hq A hA
      refine ⟨C,F,I,hC,hF,hI,?_⟩
      filter_upwards [hjet,self_mem_nhdsWithin] with h he hh
      intro S hs hsize
      have hh' : 0 < h := hh
      obtain ⟨hc,hj⟩ := he S hs hsize
      exact ⟨hglue S h (err h) hh'.le (hnn h hh') hc,hj⟩)
  exact grid.of_lifts hd J hΩ hb G m₀ cost lift

theorem common_volume_of_grids (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (tr : JetTransfer P T.realization)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hD : 1 ≤ D)
    (raw : ∀ k : ℕ, 1 ≤ k →
      Nonempty (FineGrid T B k q (polynomialInterpolationError q (dilated T.realization q D)))) :
    Nonempty (CommonVolume P J) := by
  let X : VolumeGeometry hd P J := {
    R := T, B := B, contains := hΩ, bounded := hb, D := D, dilation := hD,
    reg := reg, transfer := tr
    prepared := by
      intro k hk
      obtain ⟨grid⟩ := raw k hk
      exact volume_construction hd hq J reg hΩ hb hB hD grid }
  exact ⟨X.common hq⟩

/-- At the continuous endpoint even the one-sided jet transfer can
be omitted. The vanishing modulus is taken on the fine cells' parents. -/
theorem continuous_of_grid (hd : 2 ≤ n+1) (hq : 2 ≤ q) (J : P.MixedJoins q)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hD : 1 ≤ D)
    (grid : FineGrid T B k q (polynomialInterpolationError q (dilated T.realization q D)))
    {ell : ℝ} (hell : 0 < ell) :
    PolynomialStrong T.realization T.core J.selected B q k hd ell .topContinuous := by
  have hq' : 1 ≤ q := by omega
  obtain ⟨X⟩ := volume_construction hd hq' J reg hΩ hb hB hD grid
  let Z := X.supply hq'
  apply Z.strong hd hq' hell .topContinuous
  intro A ν hA hv s g
  exact continuous_levels T.realization hq reg (zero_lt_one.trans_le hD) hA Z.H.rho_pos hv.2 s g

end RitzPk.Completion.Public.PolynomialHistory
