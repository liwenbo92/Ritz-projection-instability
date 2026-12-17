import RitzPk.RawSupplyHessian
import RitzPk.Completion.Geometry.SuppliedFamilyPreparation
import RitzPk.Completion.Public.SuppliedScheduleInterface

/-!
# Structural normalization of supplied polynomial meshes

The indices below are those of the original supply. A single translation
of the index, fixed before a solution degree or grading request, makes all
geometric hypotheses simultaneous. The minimum estimate for each p > 1
keeps its own tail. The ambient set may be any bounded open envelope.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Geometry Completion.Public Set Filter Metric
open scoped Topology

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

/-- Raw data for Theorem C. Early indices can be filled by repetition
of the first supplied mesh. Only tail conditions are required. -/
structure Data (O : TopologicalSpace.Opens (E d)) where
  ambient : TopologicalSpace.Opens (E d)
  bounded : Bornology.IsBounded (ambient : Set (E d))
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ m, MappedMesh (domain m)
  inside : ∀ᶠ m in atTop, domain m ≤ ambient
  exhaustive : ∀ K : Set (E d), IsCompact K → K ⊆ (O : Set (E d)) →
    ∀ᶠ m in atTop, K ⊆ (domain m : Set (E d))
  reference : AffineBasis (Fin (d+1)) ℝ (E d)
  q : ℕ
  q_pos : 1 ≤ q
  κ : ℝ
  κ_pos : 0 < κ
  C : ℕ → ℝ
  polynomial : ∀ᶠ m in atTop, PolynomialLevel (mesh m) reference κ q C
  ell : ℝ
  ell_pos : 0 < ell
  (lower upper : ℝ)
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  sizes : ∀ᶠ m in atTop,
    lower * ell * dyadic m ≤ (mesh m).maxDiameter ∧
      (mesh m).maxDiameter ≤ upper * ell * dyadic m
  subpower : ∀ p : ℝ, 1 < p → ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
    a * ((mesh m).maxDiameter)^p ≤ (mesh m).minDiameter

namespace Data
variable (S : Data O)

theorem originalInside : O ≤ S.ambient := by
  intro x hx
  obtain ⟨m,hm,hi⟩ := ((S.exhaustive {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)).and S.inside).exists
  exact hi (hm (mem_singleton _))

theorem fine (hd : 0 < d) : Tendsto (fun m => (S.mesh m).maxDiameter) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ)))
    (show Tendsto (fun m => S.upper * S.ell * dyadic m) atTop (𝓝 0) by
      simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (S.upper * S.ell))
  · exact Eventually.of_forall fun m => (FixedChart.diameters_pos hd (S.mesh m)).2.le
  · exact S.sizes.mono fun m hm => hm.2

/-- The threshold depends on the geometry alone. Its rows are the
literal original cells, including their given inverse representatives. -/
structure Plan (S : Data O) where
  shift : ℕ
  L : ℝ
  L_pos : 0 < L
  inside : ∀ m, S.domain (shift + m) ≤ S.ambient
  level : ∀ m, PolynomialLevel (S.mesh (shift + m)) S.reference S.κ S.q S.C
  cell : ∀ m i, CellBounds ((S.mesh (shift + m)).T i) L
  small : ∀ m, (S.mesh (shift+m)).maxDiameter ≤ 1
  sizes : ∀ m,
    S.lower * S.ell * dyadic (shift + m) ≤ (S.mesh (shift + m)).maxDiameter ∧
      (S.mesh (shift + m)).maxDiameter ≤ S.upper * S.ell * dyadic (shift + m)

theorem exists_plan (hd : 0 < d) : Nonempty S.Plan := by
  obtain ⟨η,L,hη,hL,h⟩ := uniform_threshold hd S.reference S.κ_pos
  have ht : Tendsto (fun m => effective S.q S.C 2 * (S.mesh m).maxDiameter)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (S.fine hd).const_mul (effective S.q S.C 2)
  have hs := (S.fine hd).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (S.inside.and (S.polynomial.and (S.sizes.and ((ht.eventually (gt_mem_nhds hη)).and hs))))
  have hrow (m : ℕ) := hN (N + m) (Nat.le_add_right N m)
  exact ⟨⟨N,L,hL,fun m => (hrow m).1, fun m => (hrow m).2.1,
    fun m => h S.q_pos (hrow m).2.1 (hrow m).2.2.2.1.le,
    fun m => (hrow m).2.2.2.2.le, fun m => (hrow m).2.2.1⟩⟩

def plan (hd : 0 < d) : S.Plan := Classical.choice (S.exists_plan hd)

namespace Plan
variable {S} (P : S.Plan)

theorem cofinal : Tendsto (fun m => P.shift + m) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_add_left m P.shift) tendsto_id

theorem normalized (m : ℕ) : (S.mesh (P.shift+m)).MetricBounds P.L :=
  ⟨P.L_pos,fun i => (P.cell m i).secants⟩

/-- No element map, inverse, reference carrier, physical carrier, finite
element degree or mesh topology is changed by this indexing. -/
def family (hd : 0 < d) : SuppliedMappedFamily S.ambient where
  domain m := S.domain (P.shift+m)
  mesh m := S.mesh (P.shift+m)
  inside := P.inside
  shape := S.κ
  shape_pos := S.κ_pos
  shapeBound m := (P.level m).shape
  faceToFace m := (P.level m).faceToFace
  individuallyBiLipschitz m i :=
    ⟨_,SuppliedFamily.closedCell_of_normalized hd _ (P.normalized m) i⟩
  fine := (S.fine hd).comp P.cofinal

def control (hd : 0 < d) : ControlledPolynomialSupply O (P.family hd) S.q where
  originalInside := S.originalInside
  ambientBounded := S.bounded
  compatible m := ⟨(P.level m).compatible,(P.level m).fitted⟩
  polynomial m := (P.level m).onReference
  L := P.L
  L_pos := P.L_pos
  normalized := P.normalized
  regular m i := (P.level m).regular hd P.L_pos i (P.cell m i) 2
  secondConstant := effective S.q S.C 2
  secondConstant_nonneg := (P.level 0).effective_nonneg hd 2
  secondDerivative m := (P.level m).second S.q_pos
  forwardConstant := effective S.q S.C
  forwardConstant_nonneg := (P.level 0).effective_nonneg hd
  forwardDerivative := by
    intro j hj hjq m i x hx
    rw [effective_eq hj hjq]
    exact (P.level m).higher j hj hjq i x hx
  exhaustive K hK hO := P.cofinal.eventually (S.exhaustive K hK hO)

def clock (hd : 0 < d) : DyadicSupply (P.family hd) S.ell where
  lower := S.lower * dyadic P.shift
  upper := S.upper * dyadic P.shift
  lower_pos := mul_pos S.lower_pos (dyadic_pos _)
  upper_pos := mul_pos S.upper_pos (dyadic_pos _)
  start := 0
  sizes m _ := by
    have hh (a : ℝ) :
        a * dyadic P.shift * S.ell * dyadic m = a * S.ell * dyadic (P.shift+m) := by
      unfold dyadic
      rw [pow_add]
      ring
    rw [hh, hh]
    exact P.sizes m

theorem subpower (hd : 0 < d) : (P.family hd).Subpower := by
  intro p hp
  obtain ⟨a,ha,ht⟩ := S.subpower p hp
  exact ⟨a,ha,P.cofinal.eventually ht⟩

end Plan

def family (hd : 0 < d) : SuppliedMappedFamily S.ambient := (S.plan hd).family hd

def control (hd : 0 < d) : ControlledPolynomialSupply O (S.family hd) S.q :=
  (S.plan hd).control hd

def clock (hd : 0 < d) : DyadicSupply (S.family hd) S.ell := (S.plan hd).clock hd

theorem family_subpower (hd : 0 < d) : (S.family hd).Subpower := (S.plan hd).subpower hd

theorem mesh_eq (hd : 0 < d) (m : ℕ) :
    (S.family hd).mesh m = S.mesh ((S.plan hd).shift+m) := rfl

theorem forward_eq (hd : 0 < d) {j : ℕ} (hj : 2 ≤ j) (hjq : j ≤ S.q) :
    (S.control hd).forwardConstant j = S.C j := effective_eq hj hjq

theorem second_eq_one (hd : 0 < d) (hq : S.q = 1) :
    (S.control hd).secondConstant = 0 := by
  change effective S.q S.C 2 = 0
  simp [hq,effective]

end Data
end RitzPk.RawSupply
