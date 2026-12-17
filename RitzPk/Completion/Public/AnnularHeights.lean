import RitzPk.Completion.Public.FlowHeightC1
import RitzPk.Completion.Public.FlowWithHierarchy
import RitzPk.Completion.Core.ExactBestErrorSelection
import RitzPk.Completion.Geometry.SurfaceLip
import RitzPk.Completion.Geometry.ProxyNodal

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Geometry
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)

def heightCost := (P.heightLip : ℝ)*Q.b
def annularHeight (m : ℕ) (p : E d) :=
  Q.nodal m P.height p - (3*P.heightCost Q+2)*heightScale m
def capSamples (m : ℕ) (p : E d) := P.flow (p,P.annularHeight Q m p)
def interfaceTrace (m : ℕ) := ProxyNodal.assembled (Q.mesh m) (P.capSamples Q m)

theorem surface_error (hd : 2 ≤ d) (m : ℕ) {p : E d}
    (hp : p ∈ frontier (P.proxy : Set (E d))) :
    Q.nodal m P.height p ∈ Icc (P.height p - P.heightCost Q*heightScale m)
      (P.height p + P.heightCost Q*heightScale m) := by
  have hD := oneSided_lipschitz_of_C1 (P.proxySmooth 1)
  obtain ⟨i,s,hs,hf,hx⟩ := SurfaceChart.actual_boundary_facet hd hD (Q.mesh m)
    (Q.boundary m) (SurfaceParent.forward_lipschitz (Q.unchanged m)) p hp
  exact Q.nodal_facet_lipschitz P.height P.heightLipschitz m i s hs hf p hx

theorem annular_gap (hd : 2 ≤ d) (m : ℕ) {p : E d}
    (hp : p ∈ frontier (P.proxy : Set (E d))) :
    (2*P.heightCost Q+2)*heightScale m ≤ P.height p - P.annularHeight Q m p ∧
    P.height p - P.annularHeight Q m p ≤ (4*P.heightCost Q+2)*heightScale m := by
  obtain ⟨hl,hu⟩ := P.surface_error Q hd m hp
  unfold annularHeight
  constructor <;> linarith only [hl,hu]

theorem annular_increment (hd : 2 ≤ d) (m : ℕ) {p : E d}
    (hp : p ∈ frontier (P.proxy : Set (E d))) :
    heightScale m ≤ P.annularHeight Q (m+1) p - P.annularHeight Q m p ∧
    P.annularHeight Q (m+1) p - P.annularHeight Q m p ≤
      (3*P.heightCost Q+1)*heightScale m := by
  obtain ⟨hl,hu⟩ := P.annular_gap Q hd m hp
  obtain ⟨hl',hu'⟩ := P.annular_gap Q hd (m+1) hp
  have he : heightScale (m+1) = heightScale m / 2 := by
    rw [heightScale,heightScale,pow_succ]
    ring
  rw [he] at hl' hu'
  constructor <;> linarith only [hl,hu,hl',hu']

theorem annular_range (hd : 2 ≤ d) :
    ∀ᶠ m in atTop, ∀ p ∈ frontier (P.proxy : Set (E d)),
      0 < P.annularHeight Q m p ∧ P.annularHeight Q m p < P.height p := by
  have hc : 0 ≤ P.heightCost Q := mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le
  have ht : Tendsto (fun m => (4*P.heightCost Q+2)*heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul (4*P.heightCost Q+2)
  filter_upwards [ht.eventually (Iio_mem_nhds P.lower_pos)] with m hm p hp
  obtain ⟨hl,hu⟩ := P.annular_gap Q hd m hp
  have hlt := hu.trans_lt (show (4*P.heightCost Q+2)*heightScale m < P.lower from hm)
  have hpos := (mul_pos (show 0 < 2*P.heightCost Q+2 by positivity) (heightScale_pos m)).trans_le hl
  exact ⟨by linarith only [hlt,(P.heightRange p hp).1],sub_pos.mp hpos⟩

theorem annular_uniform_lip (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, ∀ m, LipschitzOnWith C (P.annularHeight Q m)
      (frontier (P.proxy : Set (E d))) := by
  obtain ⟨C,h⟩ := Q.uniform_nodal_lipschitz hd (P.proxySmooth 2) P.height P.heightLipschitz
  refine ⟨C,?_⟩
  intro m
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  unfold annularHeight
  rw [Real.dist_eq,sub_sub_sub_cancel_right,← Real.dist_eq]
  exact (h m).dist_le_mul p hp q hq

theorem interface_value (m : ℕ) (i : Fin (Q.mesh m).n) (v : Fin (d+1)) :
    P.interfaceTrace Q m (CompatibleNodal.physicalVertex (Q.mesh m) i v) =
      P.capSamples Q m (CompatibleNodal.physicalVertex (Q.mesh m) i v) :=
  ProxyNodal.assembled_vertex _ (Q.unchanged m).faceToFace (Q.unchanged m).compatible i _ v

/-- The lower trace at the next resolution is obtained from the old
physical trace, even on a newly created facet vertex. -/
theorem interface_reproduction (m : ℕ) :
    EqOn (ProxyNodal.assembled (Q.mesh (m+1)) (P.interfaceTrace Q m))
      (P.interfaceTrace Q m) (closure (P.proxy : Set (E d))) := by
  let M := Q.mesh m
  let N := Q.mesh (m+1)
  let S := Q.consecutive m
  rw [N.cover]
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let H := ProxyNodal.referenceSecant M (P.capSamples Q m) (S.parent i)
  have he : EqOn (P.interfaceTrace Q m ∘ (N.T i).forward)
      (H.comp (S.reference i)) (N.T i).refCell := by
    intro u hu
    have hy := (N.T i).mapsForward hu
    have h := ProxyNodal.assembled_on_cell M (Q.unchanged m).faceToFace
      (Q.unchanged m).compatible (S.parent i) (P.capSamples Q m) (S.subset i hy)
    change P.interfaceTrace Q m ((N.T i).forward u) =
      H ((M.T (S.parent i)).inverse ((N.T i).forward u)) at h
    rw [S.coordinate i _ hy,(N.T i).leftInverse hu] at h
    exact h
  exact ProxyNodal.exact_on_cell N (Q.unchanged (m+1)).faceToFace
    (Q.unchanged (m+1)).compatible i (P.interfaceTrace Q m) _ he hi

end RitzPk.Completion.Public.FixedFlowHeight
