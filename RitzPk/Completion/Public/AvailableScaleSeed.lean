import RitzPk.Completion.Public.AvailableHostReplacement
import RitzPk.Completion.Core.AvailableScaleBudgets

/-!
# Available affine hosts: unchanged contracts and actual seed producer

The original available-host data, boundary-parent control, structural
constants, completion and bank contracts are moved verbatim from
AvailableScaleSchedules. The actual seed-conditional producer uses one
mixed mesh and one supported certificate for every selected host/depth.
No generic seed dispatcher, nonlinear H10 or planar producer is imported.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open RitzPk.Completion.AvailableScales
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Exterior cells may be curved. Only the chosen actual host is affine.
There is no common localization, density, or scale-window premise. -/
structure AffineAvailableHosts (B : SuppliedMappedFamily Ω) where
  compatible : ∀ i, (B.mesh i).CompatibleMaps ∧ (B.mesh i).BoundaryFitted
  host : ∀ i, Fin (B.mesh i).n
  affine : ∀ i, (B.mesh i).WholeMapAffine (host i)

namespace AffineAvailableHosts
variable {B : SuppliedMappedFamily Ω} (H : AffineAvailableHosts B)
def maximum (_H : AffineAvailableHosts B) (i : ℕ) : ℝ := (B.mesh i).maxDiameter
def minimum (_H : AffineAvailableHosts B) (i : ℕ) : ℝ := (B.mesh i).minDiameter
def hostSize (i : ℕ) : ℝ := Metric.diam ((B.mesh i).T (H.host i)).cell
def time (ell : ℝ) (i : ℕ) : ℝ := log₂ (ell/H.maximum i)
def oldShortage (i : ℕ) : ℝ := log₂ (H.maximum i/H.minimum i)
def hostShortage (i : ℕ) : ℝ := log₂ (H.maximum i/H.hostSize i)

theorem minimum_le_host (i : ℕ) : H.minimum i ≤ H.hostSize i :=
  csInf_le (B.mesh i).diameterValues_finite.bddBelow ⟨H.host i,rfl⟩
theorem host_le_maximum (i : ℕ) : H.hostSize i ≤ H.maximum i :=
  le_csSup (B.mesh i).diameterValues_finite.bddAbove ⟨H.host i,rfl⟩

theorem diameters_pos (hd : 2 ≤ d) (i : ℕ) :
    0 < H.minimum i ∧ 0 < H.hostSize i ∧ 0 < H.maximum i := by
  letI : NeZero d := ⟨by omega⟩
  have hcell : ∀ j : Fin (B.mesh i).n, 0 < Metric.diam ((B.mesh i).T j).cell := by
    intro j
    have hne := (B.mesh i).interiorsNonempty j
    have hb := physicalInradius_le_half_diam (hne.mono interior_subset)
      ((B.mesh i).T j).compactCell.isBounded
    linarith [(B.shapeBound i j).1]
  obtain ⟨r,hr⟩ := (B.mesh i).diameterValues_finite.isCompact.exists_isLeast
    (B.mesh i).diameterValues_nonempty
  have hm : 0 < H.minimum i := by
    obtain ⟨j,hj⟩ := hr.1
    change 0 < sInf (B.mesh i).diameterValues
    rw [hr.csInf_eq,← hj]
    exact hcell j
  exact ⟨hm,hcell (H.host i),(hcell (H.host i)).trans_le (H.host_le_maximum i)⟩

theorem shortages_nonneg (hd : 2 ≤ d) (i : ℕ) :
    0 ≤ H.oldShortage i ∧ 0 ≤ H.hostShortage i := by
  have hp := H.diameters_pos hd i
  exact ⟨log₂_nonneg_of_ratio hp.1 ((H.minimum_le_host i).trans (H.host_le_maximum i)),
    log₂_nonneg_of_ratio hp.2.1 (H.host_le_maximum i)⟩

theorem time_cofinal (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    Tendsto (H.time ell) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  have hsmall := B.fine.eventually (gt_mem_nhds (div_pos hell (exp₂_pos R)))
  filter_upwards [hsmall] with i hi
  have hp := (H.diameters_pos hd i).2.2
  have hprod := (lt_div_iff₀ (exp₂_pos R)).mp hi
  have hratio : exp₂ R ≤ ell/H.maximum i :=
    (le_div_iff₀ hp).mpr (by simpa [maximum,mul_comm] using hprod.le)
  have hlog := Real.log_le_log (exp₂_pos R) hratio
  apply (le_div_iff₀ log_two_pos).mpr
  simpa only [time,log₂,exp₂,Real.log_exp,mul_comm] using hlog

end AffineAvailableHosts

theorem mapped_largest_cell {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D) :
    ∃ i : Fin M.n, Metric.diam (M.T i).cell = M.maxDiameter := by
  obtain ⟨r,hr⟩ := M.diameterValues_finite.isCompact.exists_isGreatest M.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  refine ⟨i,?_⟩
  rw [MappedMesh.maxDiameter,hr.csSup_eq]
  exact hi

def largestAffineAvailableHosts (B : SuppliedMappedFamily Ω)
    (compatible : ∀ i, (B.mesh i).CompatibleMaps ∧ (B.mesh i).BoundaryFitted)
    (affine : ∀ i j, (B.mesh i).WholeMapAffine j) : AffineAvailableHosts B where
  compatible := compatible
  host := fun i => Classical.choose (mapped_largest_cell (B.mesh i))
  affine := fun i => affine i _

theorem largestAffineAvailableHosts_size (B : SuppliedMappedFamily Ω)
    (compatible : ∀ i, (B.mesh i).CompatibleMaps ∧ (B.mesh i).BoundaryFitted)
    (affine : ∀ i j, (B.mesh i).WholeMapAffine j) (i : ℕ) :
    (largestAffineAvailableHosts B compatible affine).hostSize i =
      (largestAffineAvailableHosts B compatible affine).maximum i :=
  Classical.choose_spec (mapped_largest_cell (B.mesh i))

/-- M02's boundary-contact clause. The computed domain is already
unchanged by OneHostReplacement; this extra certificate identifies the
old boundary cell and pays the fixed transition size. Tiny amplifier
cells cannot meet the computational boundary. -/
structure BoundaryParentControl {D : TopologicalSpace.Opens (E d)}
    {old : MappedMesh D} (R : OneHostReplacement old) (cTr : ℝ) where
  positive : 0 < cTr
  atMostOne : cTr ≤ 1
  parentBoundary : ∀ j x, x ∈ frontier (R.mesh.T j).cell →
    x ∈ frontier (D : Set (E d)) → x ∈ frontier (old.T (R.parent j)).cell
  diameter : ∀ j, ((R.mesh.T j).cell ∩ frontier (D : Set (E d))).Nonempty →
    cTr*Metric.diam (old.T (R.parent j)).cell ≤ Metric.diam (R.mesh.T j).cell

def ElementwiseBoundaryRate (target D : TopologicalSpace.Opens (E d))
    (M : MappedMesh D) (eta : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ i x, x ∈ frontier (M.T i).cell → x ∈ frontier (D : Set (E d)) →
    infDist x (frontier (target : Set (E d))) ≤ C*eta (Metric.diam (M.T i).cell)

theorem M02_boundary_rate_transfer {D target : TopologicalSpace.Opens (E d)}
    {old : MappedMesh D} (R : OneHostReplacement old) {cTr : ℝ}
    (P : BoundaryParentControl R cTr) (eta : ℝ → ℝ) (heta : Monotone eta)
    (C : ℝ) (hC : 0 ≤ C) (hold : ElementwiseBoundaryRate target D old eta C) :
    ElementwiseBoundaryRate target D R.mesh (fun h => eta (h/cTr)) C := by
  intro j x hx hD
  have hparent := P.parentBoundary j x hx hD
  have hcell : x ∈ (R.mesh.T j).cell := by
    have hxclosure := frontier_subset_closure hx
    simpa only [(R.mesh.T j).compactCell.isClosed.closure_eq] using hxclosure
  have hdiam := P.diameter j ⟨x,hcell,hD⟩
  have hscale : Metric.diam (old.T (R.parent j)).cell ≤ Metric.diam (R.mesh.T j).cell/cTr :=
    (le_div_iff₀ P.positive).mpr (by simpa only [mul_comm] using hdiam)
  exact (hold (R.parent j) x hparent hD).trans
    (mul_le_mul_of_nonneg_left (heta hscale) hC)

/-- Structural constants of the affine retained insertion, chosen before
any loss sequence, cap, grading pair, or available index. beta belongs
to the SQUARED source energy, and is distinct from the depth cost b. -/
structure AvailableInsertionConstants where
  (signal gamma shape A b squaredEnergy beta transition : ℝ)
  signal_pos : 0 < signal
  gamma_gt_one : 1 < gamma
  shape_pos : 0 < shape
  A_nonneg : 0 ≤ A
  b_pos : 0 < b
  squaredEnergy_nonneg : 0 ≤ squaredEnergy
  beta_pos : 0 < beta
  transition_pos : 0 < transition
  transition_le_one : transition ≤ 1

structure AvailableHostCompletion (B : SuppliedMappedFamily Ω)
    (H : AffineAvailableHosts B) (k : ℕ) (C : AvailableInsertionConstants)
    (i n : ℕ) where
  replace : OneHostReplacement (B.mesh i)
  host_eq : replace.host = H.host i
  maximum_eq : replace.mesh.maxDiameter = H.maximum i
  minimum_lower : min (H.minimum i)
      (H.hostSize i*exp₂ (-(C.A+C.b*(n : ℝ)))) ≤ replace.mesh.minDiameter
  minimum_positive : 0 < replace.mesh.minDiameter
  shape : replace.mesh.ShapeBound C.shape
  certificate : SignedStageCertificate (replace.mesh.pkStage k)
    (interior ((B.mesh i).T (H.host i)).cell) (C.signal*C.gamma^n) 1
  squared_energy : 3 ≤ d →
    ‖H01_gradient (B.domain i) (H01_test _ certificate.input)‖^2 ≤
      C.squaredEnergy*(H.hostSize i)^(d-2)*C.beta^n
  boundary : BoundaryParentControl replace C.transition

structure AvailableHostBank (B : SuppliedMappedFamily Ω) (H : AffineAvailableHosts B)
    (k : ℕ) where
  constants : AvailableInsertionConstants
  complete : ∀ i n, 1 ≤ n → AvailableHostCompletion B H k constants i n

/-- The actual available-host bank from one enclosed all-degree seed.
The surrounding mixed mesh, complete mapped dual, every global probe,
all original replacement fields and both physical extrema are derived.
All structural constants precede every supplied index and generation. -/
theorem available_affine_host_bank_of_enclosedSeed (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (B : SuppliedMappedFamily Ω) (H : AffineAvailableHosts B) :
    Nonempty (AvailableHostBank B H k) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0<k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨center,ρ,hρ,a,b,κ,N,hcenter,ha,hb,hκ,hfamily⟩ :=
    S.availableHostFillings hkp I B.shape B.shape_pos
  obtain ⟨hA,hb',hlog⟩ := AvailableHost.canonical_logarithmic_minimum
    ha I.ratio_pos I.ratio_lt_one I.slope_pos I.intercept
  let C₀ := I.sourceGradient *
    ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
      (I.input 0).bounded.isCompact_closure‖
  let C : AvailableInsertionConstants := {
    signal := I.signal/I.reaction
    gamma := I.growth
    shape := max B.shape κ
    A := max 0 (-log₂ (a*I.ratio^(2*I.intercept)))
    b := -log₂ (I.ratio^(2*I.slope))
    squaredEnergy := ρ^((n+1)-2)*(C₀/I.ratio^(2*I.intercept))^2
    beta := AffineInsertionScale.energyBase I.ratio I.slope
    transition := min 1 a
    signal_pos := div_pos I.signal_pos I.reaction_pos
    gamma_gt_one := I.growth_gt_one
    shape_pos := B.shape_pos.trans_le (le_max_left _ _)
    A_nonneg := hA
    b_pos := hb'
    squaredEnergy_nonneg := mul_nonneg (pow_nonneg hρ.le _) (sq_nonneg _)
    beta_pos := AffineInsertionScale.energyBase_pos I.slope I.ratio_pos
    transition_pos := lt_min (by norm_num) ha
    transition_le_one := min_le_left _ _ }
  refine ⟨{constants := C,complete := ?_}⟩
  intro i J hJ
  let F := Classical.choice (hfamily (B.mesh i) (H.host i) (H.affine i)
    (B.shapeBound i (H.host i)) (H.diameters_pos hd i).2.1)
  let R := F.replacement hd (B.faceToFace i) (H.compatible i).1 (H.compatible i).2 J
  refine {
    replace := R
    host_eq := rfl
    maximum_eq := F.mappedMesh_maximum_eq hd J
    minimum_lower := ?_
    minimum_positive := ?_
    shape := F.mappedMesh_shape (B.shapeBound i) J
    certificate := F.mappedCertificate (B.faceToFace i) hd J
    squared_energy := fun _ => F.mappedCertificate_energy_generation (B.faceToFace i) hd J
    boundary := {
      positive := C.transition_pos
      atMostOne := C.transition_le_one
      parentBoundary := F.mappedMesh_parent_frontier J
      diameter := F.mappedMesh_boundary_parent_diameter J } }
  · have h := mul_le_mul_of_nonneg_left (hlog J) (H.diameters_pos hd i).2.1.le
    have hcost : H.hostSize i*exp₂ (-(C.A+C.b*(J : ℝ))) ≤
        a*Metric.diam ((B.mesh i).T (H.host i)).cell*I.ratio^(2*(I.intercept+I.slope*J)) := by
      simpa only [C,AffineAvailableHosts.hostSize,mul_assoc,mul_left_comm,mul_comm] using h
    exact (min_le_min le_rfl hcost).trans (F.mappedMesh_minimum_lower J)
  · exact (lt_min (H.diameters_pos hd i).1
      (mul_pos (mul_pos ha (H.diameters_pos hd i).2.1) (pow_pos I.ratio_pos _))).trans_le
      (F.mappedMesh_minimum_lower J)

end RitzPk.Completion.Public
