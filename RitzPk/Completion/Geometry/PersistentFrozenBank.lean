import RitzPk.Completion.Geometry.PersistentFrozenHosts
import RitzPk.Completion.Geometry.PersistentCommonInputInsertion
import RitzPk.Completion.Geometry.HostCutoff

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric MeasureTheory
open PersistentReference PersistentFixed PersistentCommonInput
open SuppliedFamily SuppliedNormalized
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

/-- Only a fixed basis comparison and an already constructed normalized
packet bank are stored. Neither a mesh history nor common-input growth
is a field. `packetBank_of_seed` constructs these data from the seed. -/
structure PacketBank (I : Grid.InitialReservoir R) (Seed : EnclosedSeed d k) where
  referenceBound : ℝ
  referenceBound_pos : 0<referenceBound
  basisBounds : ∀x y,
    dist x y/referenceBound≤
      dist (AffineSimplexNormalization.basisEquiv (canonicalReferenceBasis Seed) I.basis x)
        (AffineSimplexNormalization.basisEquiv (canonicalReferenceBasis Seed) I.basis y) ∧
    dist (AffineSimplexNormalization.basisEquiv (canonicalReferenceBasis Seed) I.basis x)
        (AffineSimplexNormalization.basisEquiv (canonicalReferenceBasis Seed) I.basis y)≤
      referenceBound*dist x y
  frozen : FrozenBank Seed (max 1 (FixedChart.commonChartBound R*referenceBound))

theorem packetBank_of_seed (I : Grid.InitialReservoir R) (Seed : EnclosedSeed d k)
    (hd : 2≤d) (hk : 1≤k) : Nonempty (PacketBank I Seed) := by
  obtain ⟨C,hC,hchange⟩ := basisChange_bounds (by omega : 0<d)
    (canonicalReferenceBasis Seed) I.basis
  obtain ⟨B⟩ := frozenBank_of_seed Seed hd hk
    (max 1 (FixedChart.commonChartBound R*C)) (le_max_left _ _)
  exact ⟨{referenceBound:=C,referenceBound_pos:=hC,basisBounds:=hchange,frozen:=B}⟩

namespace PacketBank
variable (G : PacketBank I Seed)

theorem anchor_referenceImage (m : ℕ) (hm : 0<m) :
    siblingReferenceMap I (canonicalReferenceBasis Seed) m ''
      affineBasisHull (canonicalReferenceBasis Seed)=(anchorCell I m hm).refCell := by
  simpa only [Nat.zero_add] using!
    siblingReferenceMap_image (ReservoirState.start I) m hm (canonicalReferenceBasis Seed)

theorem referenceMetric (m : ℕ) :
    ∀x y,(dyadic m/G.referenceBound)*dist x y≤
      dist (siblingReferenceMap I (canonicalReferenceBasis Seed) m x)
        (siblingReferenceMap I (canonicalReferenceBasis Seed) m y) ∧
      dist (siblingReferenceMap I (canonicalReferenceBasis Seed) m x)
        (siblingReferenceMap I (canonicalReferenceBasis Seed) m y)≤
        (dyadic m*G.referenceBound)*dist x y :=
  siblingReferenceMap_scaled_bounds I (canonicalReferenceBasis Seed)
    G.referenceBound_pos G.basisBounds m

/-- The normalized host is indexed by absolute level only; the seed and
initial reservoir were fixed before all exterior histories. -/
def normalizedHost (m : ℕ) (hm : 0<m) :
    OuterHostClass Seed.geometry.outer (Seed.geometry.completedMesh 0)
      (max 1 (FixedChart.commonChartBound R*G.referenceBound)) :=
  rawNormalizedHost (anchorRaw I m).realization (anchorIndex I m hm)
    (canonicalReferenceBasis Seed) Seed.geometry.outer (Seed.geometry.completedMesh 0)
    (canonicalReference_domain Seed)
    ((anchorRaw I m).common_biLipschitz (anchorIndex I m hm))
    G.referenceBound_pos (dyadic_pos m)
    (siblingReferenceMap I (canonicalReferenceBasis Seed) m)
    (anchor_referenceImage (I:=I) (Seed:=Seed) m hm) (G.referenceMetric m)

def anchorEmbedding (m : ℕ) (hm : 0<m) :
    HostEmbedding (anchorRaw I m).realization (anchorIndex I m hm)
      (G.normalizedHost m hm) (dyadic m) :=
  PersistentCommonInput.normalizedEmbedding
    (anchorRaw I m).realization (anchorIndex I m hm)
    (canonicalReferenceBasis Seed) Seed.geometry.outer (Seed.geometry.completedMesh 0)
    (canonicalReference_domain Seed)
    ((anchorRaw I m).common_biLipschitz (anchorIndex I m hm))
    G.referenceBound_pos (dyadic_pos m)
    (siblingReferenceMap I (canonicalReferenceBasis Seed) m)
    (anchor_referenceImage (I:=I) (Seed:=Seed) m hm) (G.referenceMetric m)

/-- Transfer changes only the exterior mesh. It reuses the very same
normalized host object, affine reference embedding and frozen packet. -/
def embedding {level : ℕ} (S : ReservoirState I level) (gap : ℕ) (hgap : 0<gap) :
    HostEmbedding (S.fine gap).realization (S.host gap hgap)
      (G.normalizedHost (level+gap) (by omega)) (dyadic (level+gap)) :=
  HostEmbedding.transferRaw (anchorRaw I (level+gap)) (fineRaw S gap)
    (anchorIndex I (level+gap) (by omega)) (S.host gap hgap)
    ((anchor_parent (I:=I) (level+gap) (by omega)).trans
      (fineRaw_host_parent S gap hgap).symm)
    (host_reference_eq_anchor S gap hgap).symm
    (G.anchorEmbedding (level+gap) (by omega))

@[simp] theorem embedding_reference {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    (G.embedding S gap hgap).reference=
      siblingReferenceMap I (canonicalReferenceBasis Seed) (level+gap) := rfl

theorem embedding_metric {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    ∀x y,(dyadic (level+gap)/G.referenceBound)*dist x y≤
      dist ((G.embedding S gap hgap).reference x) ((G.embedding S gap hgap).reference y) ∧
      dist ((G.embedding S gap hgap).reference x) ((G.embedding S gap hgap).reference y)≤
        (dyadic (level+gap)*G.referenceBound)*dist x y :=
  G.referenceMetric (level+gap)

def packet (m : ℕ) (hm : 0<m) (n : ℕ) := G.frozen.packet (G.normalizedHost m hm) n

def localHost (m : ℕ) (hm : 0<m) : TopologicalSpace.Opens (E d) :=
  SuppliedSimilarity.imageOpen 0 (dyadic_pos m) (G.normalizedHost m hm).host.U

theorem localHost_eq_anchor (m : ℕ) (hm : 0<m) :
    G.localHost m hm=anchorOpen I m hm := by
  apply SetLike.coe_injective
  exact (G.anchorEmbedding m hm).physical

def inside (m : ℕ) (hm : 0<m) : G.localHost m hm≤D :=
  (G.anchorEmbedding m hm).inside

def localInput (m : ℕ) (hm : 0<m) (n : ℕ) : TestFunction (G.localHost m hm) ℝ ⊤ :=
  (G.packet m hm n).localInput (G.anchorEmbedding m hm)

def localDual (m : ℕ) (hm : 0<m) (n : ℕ) : H01 (G.localHost m hm) :=
  (G.packet m hm n).localDual (G.anchorEmbedding m hm)

def input (m : ℕ) (hm : 0<m) (n : ℕ) : TestFunction D ℝ ⊤ :=
  affineExtendTest (G.inside m hm) (G.localInput m hm n)

def dual (m : ℕ) (hm : 0<m) (n : ℕ) : H01 D :=
  H01_inclusion (G.inside m hm) (G.localDual m hm n)

theorem localInput_nonnegative (m : ℕ) (hm : 0<m) (n : ℕ) (x : E d) :
    0≤G.localInput m hm n x :=
  (G.packet m hm n).certificate.nonnegative _

theorem input_nonnegative (m : ℕ) (hm : 0<m) (n : ℕ) (x : E d) :
    0≤G.input m hm n x := G.localInput_nonnegative m hm n x

theorem input_unit (hd : 2≤d) (m : ℕ) (hm : 0<m) (n : ℕ) :
    eLpNorm (G.input m hm n:E d→ℝ) ∞ (volume.restrict (D:Set (E d)))=1 :=
  ((G.packet m hm n).placed (G.anchorEmbedding m hm) hd G.frozen.reaction_pos.le).unit

/-- Essential unit normalization of an actual smooth profile controls
its pointwise range; no Sobolev point evaluation is used. -/
theorem localInput_range (hd : 2≤d) (m : ℕ) (hm : 0<m) (n : ℕ) (x : E d) :
    0≤G.localInput m hm n x ∧ G.localInput m hm n x≤1 := by
  have hb:=(Host.smoothTest_unit_bounds_peak D (G.input m hm n) (G.input_unit hd m hm n)).1 x
  have hpos:=G.localInput_nonnegative m hm n x
  change |G.localInput m hm n x|≤1 at hb
  exact ⟨hpos,by simpa only [abs_of_nonneg hpos] using hb⟩

/-- The nonnegative compact smooth profile attains its unit norm. -/
theorem localInput_peak (hd : 2≤d) (m : ℕ) (hm : 0<m) (n : ℕ) :
    ∃x,G.localInput m hm n x=1 := by
  obtain ⟨hb,σ,hσ,x,hx⟩ :=
    Host.smoothTest_unit_bounds_peak D (G.input m hm n) (G.input_unit hd m hm n)
  have h:=congrArg abs hx
  rw [abs_mul,hσ,one_mul,abs_of_nonneg (G.input_nonnegative m hm n x),abs_one] at h
  exact ⟨x,h⟩

theorem input_energySquared (hd : 2≤d) (m : ℕ) (hm : 0<m) (n : ℕ) :
    ‖H01_gradient D (H01_test D (G.input m hm n))‖^2≤
      (dyadic m)^(d-2)*(G.frozen.energy*G.frozen.normBase^n)^2 :=
  (G.packet m hm n).placed_energy (G.anchorEmbedding m hm) hd G.frozen.reaction_pos.le

theorem input_supported (m : ℕ) (hm : 0<m) (n : ℕ) :
    SupportedDual D (H01_test D (G.input m hm n)) (G.localHost m hm:Set (E d)) :=
  extendedTest_supported (G.inside m hm) (G.localInput m hm n)

theorem dual_supported (m : ℕ) (hm : 0<m) (n : ℕ) :
    SupportedDual D (G.dual m hm n) (G.localHost m hm:Set (E d)) :=
  inclusion_supported (G.inside m hm) (G.localDual m hm n)

theorem input_support (m : ℕ) (hm : 0<m) (n : ℕ) :
    tsupport (G.input m hm n:E d→ℝ)⊆I.support :=
  (extendedTest_support (G.inside m hm) (G.localInput m hm n)).trans
    (by rw [G.localHost_eq_anchor]; exact anchorOpen_subset_support m hm)

/-- Different degrees may use different packets on the same anchor
system. Distinct absolute levels are physically disjoint independently
of both degree choices and their normalized-host constants. -/
theorem localHost_disjoint (hd : 0<d) {k' : ℕ} {Seed' : EnclosedSeed d k'}
    (G' : PacketBank I Seed') {m n : ℕ} (hm : 0<m) (hn : 0<n) (hmn : m≠n) :
    Disjoint (G.localHost m hm:Set (E d)) (G'.localHost n hn:Set (E d)) := by
  rw [G.localHost_eq_anchor,G'.localHost_eq_anchor]
  exact anchorOpen_disjoint hd hm hn hmn

def insertion (hd : 2≤d) {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) (n : ℕ) :
    HostInsertion (S.fine gap).realization (S.host gap hgap) k
      (dyadic (level+gap)) n (G.frozen.minimum/G.referenceBound)
      G.frozen.rho G.frozen.energy G.frozen.normBase G.frozen.signal
      G.frozen.gamma G.frozen.reaction (G.referenceBound^2*G.frozen.kappa) :=
  (G.packet (level+gap) (by omega) n).insertion
    (G.embedding S gap hgap) hd G.frozen.reaction_pos.le
    (canonicalReference_domain Seed) G.referenceBound_pos (G.embedding_metric S gap hgap)

@[simp] theorem insertion_input (hd : 2≤d) {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) (n : ℕ) :
    (G.insertion hd S gap hgap n).certificate.input=
      G.input (level+gap) (by omega) n := rfl

@[simp] theorem insertion_dual (hd : 2≤d) {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) (n : ℕ) :
    ((G.insertion hd S gap hgap n).certificate.dual.val:H01 D)=
      G.dual (level+gap) (by omega) n := rfl

private theorem samePositiveLevel {α : Type*} (f : ∀ m : ℕ, 0 < m → α)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : m = n) : f m hm = f n hn := by
  subst n
  rfl

/-- Two independently evolving exteriors consume exactly the same
preselected physical source whenever their absolute host level and
source depth agree. No equality of their finite-element meshes is needed. -/
theorem insertion_input_same_level (hd : 2≤d) {level₀ level₁ : ℕ}
    (S₀ : ReservoirState I level₀) (S₁ : ReservoirState I level₁)
    (gap₀ gap₁ : ℕ) (hgap₀ : 0<gap₀) (hgap₁ : 0<gap₁) (n : ℕ)
    (hlevel : level₀+gap₀=level₁+gap₁) :
    @Eq (TestFunction D ℝ ⊤) (G.insertion hd S₀ gap₀ hgap₀ n).certificate.input
      (G.insertion hd S₁ gap₁ hgap₁ n).certificate.input := by
  exact (G.insertion_input hd S₀ gap₀ hgap₀ n).trans
    ((samePositiveLevel (fun m hm => G.input m hm n) (by omega) (by omega) hlevel).trans
      (G.insertion_input hd S₁ gap₁ hgap₁ n).symm)

/-- The equal-level identity retains the entire ambient dual, although
its two membership proofs refer to their own actual final full spaces. -/
theorem insertion_dual_same_level (hd : 2≤d) {level₀ level₁ : ℕ}
    (S₀ : ReservoirState I level₀) (S₁ : ReservoirState I level₁)
    (gap₀ gap₁ : ℕ) (hgap₀ : 0<gap₀) (hgap₁ : 0<gap₁) (n : ℕ)
    (hlevel : level₀+gap₀=level₁+gap₁) :
    @Eq (H01 D) (G.insertion hd S₀ gap₀ hgap₀ n).certificate.dual.val
      (G.insertion hd S₁ gap₁ hgap₁ n).certificate.dual.val := by
  exact (G.insertion_dual hd S₀ gap₀ hgap₀ n).trans
    ((samePositiveLevel (fun m hm => G.dual m hm n) (by omega) (by omega) hlevel).trans
      (G.insertion_dual hd S₁ gap₁ hgap₁ n).symm)

def toSiblingBank (hd : 2≤d) : SiblingBank I k where
  a:=G.frozen.minimum/G.referenceBound
  rho:=G.frozen.rho
  energy:=G.frozen.energy
  normBase:=G.frozen.normBase
  signal:=G.frozen.signal
  gamma:=G.frozen.gamma
  reaction:=G.frozen.reaction
  kappaRef:=G.referenceBound^2*G.frozen.kappa
  a_pos:=div_pos G.frozen.minimum_pos G.referenceBound_pos
  rho_pos:=G.frozen.rho_pos
  rho_lt_one:=G.frozen.rho_lt_one
  energy_pos:=G.frozen.energy_pos
  normBase_gt_one:=G.frozen.normBase_gt_one
  signal_pos:=G.frozen.signal_pos
  gamma_gt_one:=G.frozen.gamma_gt_one
  reaction_pos:=G.frozen.reaction_pos
  kappaRef_pos:=mul_pos (sq_pos_of_pos G.referenceBound_pos) G.frozen.kappa_pos
  insert:=fun _ S gap hgap n=>⟨G.insertion hd S gap hgap n⟩

end PacketBank
end RitzPk.Completion.Geometry.PersistentFrozen
