import RitzPk.Completion.Public.FlowHeightC2
import RitzPk.Completion.Public.FacetAtlas
import RitzPk.Completion.Geometry.CellwiseLiftC2

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)

def actualBox (z : Q.Flag) : Set (E d × ℝ) :=
  Q.patch z ×ˢ Icc (0 : ℝ) 1

def actualMap (g : E d → ℝ) (z : Q.Flag) (w : E d × ℝ) : E d :=
  let p := (Q.initial.boundaryRegular z.val.1 z.val.2 z.property).map w.1
  P.flow (p,w.2 * g p)

theorem actual_eval (g : E d → ℝ) (z : Q.Flag) (x : E d) (hx : x ∈ Q.patch z) (t : ℝ) :
    P.actualMap Q g z (x,t) = P.flow (((Q.initial.mesh.T z.val.1).forward x),
      t * g ((Q.initial.mesh.T z.val.1).forward x)) := by
  simp only [actualMap,(Q.initial.boundaryRegular z.val.1 z.val.2 z.property).agrees hx]

theorem actual_smooth {g : E d → ℝ} {V : Set (E d)} (hV : IsOpen V)
    (hsub : frontier (P.proxy : Set (E d)) ⊆ V)
    (hg : ContDiffOn ℝ 2 g V) (he : EqOn g P.height (frontier (P.proxy : Set (E d))))
    (z : Q.Flag) (w : E d × ℝ) (hw : w ∈ P.actualBox Q z) :
    ContDiffAt ℝ 2 (P.actualMap Q g z) w := by
  rcases w with ⟨x,t⟩
  obtain ⟨hx,ht₀,ht₁⟩ := hw
  let e := Q.initial.boundaryRegular z.val.1 z.val.2 z.property
  have hc : ContDiffOn ℝ 2 e.map e.neighborhood := by simpa using e.regular
  have hp : e.map x ∈ frontier (P.proxy : Set (E d)) := by
    rw [e.agrees hx]
    exact z.property ⟨x,hx,rfl⟩
  have hb : ContDiffAt ℝ 2 (fun w : E d × ℝ => e.map w.1) (x,t) :=
    (hc.contDiffAt (e.neighborhood_open.mem_nhds (e.contains hx))).comp (x,t)
      (ContinuousLinearMap.fst ℝ (E d) ℝ).contDiff.contDiffAt
  have hh : ContDiffAt ℝ 2 (fun w : E d × ℝ => g (e.map w.1)) (x,t) :=
    (hg.contDiffAt (hV.mem_nhds (hsub hp))).comp (x,t) hb
  have hs : ContDiffAt ℝ 2 (fun w : E d × ℝ => w.2) (x,t) :=
    (ContinuousLinearMap.snd ℝ (E d) ℝ).contDiff.contDiffAt
  have hm : (e.map x,t*g (e.map x)) ∈ P.smoothNeighborhood := by
    rw [he hp]
    obtain ⟨h₁,h₂⟩ := P.heightRange _ hp
    have hn := P.lower_pos.le.trans h₁
    exact P.smoothNeighborhood_contains (P.strip_subset_tube
      ⟨hp,mul_nonneg ht₀ hn,((mul_le_mul_of_nonneg_right ht₁ hn).trans_eq (one_mul _)).trans h₂⟩)
  have hf : ContDiffOn ℝ 2 P.flow P.smoothNeighborhood := P.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (hf.contDiffAt (P.smoothNeighborhood_open.mem_nhds hm)).comp (x,t)
    (hb.prodMk (hs.mul hh))

theorem actual_uniform (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2) :
    ∃ (g : E d → ℝ) (K : ℝ≥0), EqOn g P.height (frontier (P.proxy : Set (E d))) ∧
      ∀ z : Q.Flag, (∀ w ∈ P.actualBox Q z, ContDiffAt ℝ 2 (P.actualMap Q g z) w) ∧
        LipschitzOnWith K (fderiv ℝ (P.actualMap Q g z)) (P.actualBox Q z) := by
  obtain ⟨g,V,hV,hsub,hg,he⟩ := P.height_extension_C2 hreg
  have hlocal : ∀ z : Q.Flag, ∃ K : ℝ≥0,
      LipschitzOnWith K (fderiv ℝ (P.actualMap Q g z)) (P.actualBox Q z) := by
    intro z
    obtain ⟨U,hU,hS,hf⟩ := CellwiseLift.open_C2 (P.actual_smooth Q hV hsub hg he z)
    obtain ⟨K,hK,_⟩ := exists_lipschitz_fderiv_and_quadratic_remainder
      hU ((Q.patch_compact z).prod isCompact_Icc)
      ((Q.patch_convex z).prod (convex_Icc (0 : ℝ) 1)) hS hf
    exact ⟨K,hK⟩
  choose K hK using hlocal
  exact ⟨g,Finset.univ.sup K,he,fun z =>
    ⟨P.actual_smooth Q hV hsub hg he z,(hK z).weaken (Finset.le_sup (Finset.mem_univ z))⟩⟩

end RitzPk.Completion.Public.FixedFlowHeight
