import RitzPk.Completion.Public.FlowStrip
import RitzPk.Completion.Geometry.MacroTrace
import RitzMain.Geometry.FirstOrderRemainder

/-!
# Fixed smooth maps for all macro faces, layers and shifted heights

The normalized time and the current height are separate coordinates.
Multiplication takes place inside one fixed smooth map per original
boundary face. Its derivative Lipschitz bound is chosen before any
refinement level, fine facet, layer number or admissible shift.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)

def atlasBox (z : Q.Flag) : Set (E d × ℝ × ℝ) :=
  Q.patch z ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (P.lower/2) P.upper)

def atlasMap (z : Q.Flag) (w : E d × ℝ × ℝ) : E d :=
  P.flow ((Q.initial.boundaryRegular z.val.1 z.val.2 z.property).map w.1,w.2.1 * w.2.2)

theorem atlas_eval (z : Q.Flag) (x : E d) (hx : x ∈ Q.patch z) (t h : ℝ) :
    P.atlasMap Q z (x,t,h) = P.flow (((Q.initial.mesh.T z.val.1).forward x),t*h) := by
  unfold atlasMap
  rw [(Q.initial.boundaryRegular z.val.1 z.val.2 z.property).agrees hx]

theorem atlas_compact (z : Q.Flag) : IsCompact (P.atlasBox Q z) :=
  (Q.patch_compact z).prod (isCompact_Icc.prod isCompact_Icc)

theorem atlas_convex (z : Q.Flag) : Convex ℝ (P.atlasBox Q z) :=
  (Q.patch_convex z).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (P.lower/2) P.upper))

/-- Restrict to the part of the macro extension whose output and actual
time belong to the open smooth neighborhood of the original flow. -/
theorem atlas_smooth (z : Q.Flag) :
    ∃ V : Set (E d × ℝ × ℝ), IsOpen V ∧ P.atlasBox Q z ⊆ V ∧
      ContDiffOn ℝ 2 (P.atlasMap Q z) V := by
  let e := Q.initial.boundaryRegular z.val.1 z.val.2 z.property
  let U : Set (E d × ℝ × ℝ) := Prod.fst ⁻¹' e.neighborhood
  let A : E d × ℝ × ℝ → E d × ℝ := fun w => (e.map w.1,w.2.1 * w.2.2)
  have hu : IsOpen U := e.neighborhood_open.preimage continuous_fst
  have he : ContDiffOn ℝ 2 e.map e.neighborhood := by simpa using e.regular
  have hb : ContDiffOn ℝ 2 (fun w : E d × ℝ × ℝ => e.map w.1) U :=
    he.comp contDiffOn_fst (fun _ hw => hw)
  have hs : ContDiff ℝ 2 (fun w : E d × ℝ × ℝ => w.2) :=
    (ContinuousLinearMap.snd ℝ (E d) (ℝ × ℝ)).contDiff
  have ht : ContDiff ℝ 2 (fun w : E d × ℝ × ℝ => w.2.1 * w.2.2) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hs).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hs)
  have hA : ContDiffOn ℝ 2 A U := hb.prodMk ht.contDiffOn
  let V := U ∩ A ⁻¹' P.smoothNeighborhood
  have hopen : IsOpen V :=
    hA.continuousOn.isOpen_inter_preimage hu P.smoothNeighborhood_open
  have hsub : P.atlasBox Q z ⊆ V := by
    rintro ⟨x,t,h⟩ ⟨hx,⟨ht₀,ht₁⟩,hh₀,hh₁⟩
    have hh : 0 ≤ h := (half_pos P.lower_pos).le.trans hh₀
    have hp : e.map x ∈ frontier (P.proxy : Set (E d)) := by
      rw [e.agrees hx]
      exact z.property ⟨x,hx,rfl⟩
    have htime : t*h ≤ P.upper :=
      ((mul_le_mul_of_nonneg_right ht₁ hh).trans_eq (one_mul _)).trans hh₁
    refine ⟨e.contains hx,?_⟩
    change (e.map x,t*h) ∈ P.smoothNeighborhood
    exact P.smoothNeighborhood_contains (P.strip_subset_tube ⟨hp,mul_nonneg ht₀ hh,htime⟩)
  have hf : ContDiffOn ℝ 2 P.flow P.smoothNeighborhood := P.smooth.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  exact ⟨V,hopen,hsub,hf.comp (hA.mono inter_subset_left) (fun _ hw => hw.2)⟩

/-- Only the finite set of original face flags is used for the maximum.
This controls ambient derivatives on the closed boxes, including the
product edges. Different flags can have different normal derivatives. -/
theorem atlas_uniform :
    ∃ K : ℝ≥0, ∀ z : Q.Flag,
      (∀ w ∈ P.atlasBox Q z, ContDiffAt ℝ 2 (P.atlasMap Q z) w) ∧
      LipschitzOnWith K (fderiv ℝ (P.atlasMap Q z)) (P.atlasBox Q z) := by
  have hlocal : ∀ z : Q.Flag, ∃ K : ℝ≥0,
      (∀ w ∈ P.atlasBox Q z, ContDiffAt ℝ 2 (P.atlasMap Q z) w) ∧
      LipschitzOnWith K (fderiv ℝ (P.atlasMap Q z)) (P.atlasBox Q z) := by
    intro z
    obtain ⟨V,hV,hsub,hg⟩ := P.atlas_smooth Q z
    obtain ⟨K,hK,_⟩ := exists_lipschitz_fderiv_and_quadratic_remainder
      hV (P.atlas_compact Q z) (P.atlas_convex Q z) hsub hg
    exact ⟨K,fun w hw => hg.contDiffAt (hV.mem_nhds (hsub hw)),hK⟩
  choose K hK using hlocal
  exact ⟨Finset.univ.sup K,fun z =>
    ⟨(hK z).1,(hK z).2.weaken (Finset.le_sup (Finset.mem_univ z))⟩⟩

/-- A single quadratic remainder constant in the fixed product
coordinates. An affine lift into the box pays only its diameter squared. -/
theorem atlas_remainder :
    ∃ K : ℝ≥0, ∀ z : Q.Flag, ∀ x ∈ P.atlasBox Q z, ∀ y ∈ P.atlasBox Q z,
      ‖P.atlasMap Q z y - P.atlasMap Q z x - fderiv ℝ (P.atlasMap Q z) x (y-x)‖ ≤
        (K : ℝ) * ‖y-x‖^2 := by
  obtain ⟨K,hK⟩ := P.atlas_uniform Q
  refine ⟨K,?_⟩
  intro z x hx y hy
  exact first_order_remainder_le_of_lipschitz_fderiv (P.atlas_convex Q z)
    (fun w hw => ((hK z).1 w hw).differentiableAt (by norm_num)) (hK z).2 hx hy

end RitzPk.Completion.Public.FixedFlowHeight
