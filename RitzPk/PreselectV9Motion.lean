import RitzPk.PreselectV9Nodes
import RitzPk.PreselectV9Energy
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

namespace Row
variable (X : Row Ω B q)

def constant (j : ℕ) : ℝ := 2 * X.G.comparison * 2^j

structure MotionAt (i : ℕ) (t : ℝ) : Prop where
  lip : LipschitzWith 2 (X.Y i).home
  invLip : LipschitzWith 2 (X.Y i).home.symm
  image : (X.Y i).home '' (Ω : Set (E (n+1))) = ((X.Y i).domain : Set (E (n+1)))
  charts : HasUniformLipschitzBoundary ((X.Y i).domain : Set (E (n+1)))
    X.G.chartRadius X.G.chartSlope
  value : ∀ x, dist ((X.Y i).home x) x ≤ X.constant (q+1)*t^(q+1)
  secant : ∀ x y, dist ((X.Y i).home x-x) ((X.Y i).home y-y) ≤
    X.constant q*t^q * dist x y
  distances : hausdorffDist (frontier ((X.Y i).domain : Set (E (n+1)))) (frontier (Ω : Set (E (n+1)))) +
    hausdorffDist (closure ((X.Y i).domain : Set (E (n+1)))) (closure (Ω : Set (E (n+1)))) ≤
    X.constant (q+1)*t^(q+1)
  normals : ∃ E₀ : Set (E (n+1)), (Measure.hausdorffMeasure (n:ℝ)) E₀ = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E (n+1))), (X.Y i).home x ∉ E₀ →
      ∃ a b : E (n+1), IsOutwardNormal Ω x a ∧
        IsOutwardNormal (X.Y i).domain ((X.Y i).home x) b ∧
        ∀ p ∈ frontier (Ω : Set (E (n+1))),
          dist ((X.Y i).home x) p = infDist ((X.Y i).home x) (frontier (Ω : Set (E (n+1)))) →
          ∃ c, IsOutwardNormal Ω p c ∧ dist b a + dist b c ≤ X.constant q*t^q

theorem motion (i : ℕ) (R : OneHostReplacement (X.Y i).mesh) :
    X.MotionAt i R.mesh.maxDiameter := by
  have hc := X.controlled i
  have hn := (mul_pos X.positive.2.1 (dyadic_pos i)).le.trans (X.sizes i).1
  have he (j : ℕ) : 2*(X.G.comparison * (X.Y i).mesh.maxDiameter^j) ≤
      X.constant j * R.mesh.maxDiameter^j := by
    have hh := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp R.maximumLower
    rw [mul_comm] at hh
    unfold constant
    rw [mul_assoc (2*X.G.comparison),← mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hh j)
      (mul_nonneg (by norm_num) X.G.comparison_pos.le)
  have hp (j : ℕ) := mul_nonneg X.G.comparison_pos.le (pow_nonneg hn j)
  refine ⟨(X.Y i).lip,(X.Y i).invLip,rfl,hc.charts,fun x => (hc.value x).trans ?_,
    fun x y => (hc.secant x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg),?_,?_⟩
  · linarith only [he (q+1),hp (q+1)]
  · linarith only [he q,hp q]
  · obtain ⟨hf,hd⟩ := boundary_closure_rates (D := Ω) (D' := (X.Y i).domain)
      (X.Y i).home rfl (hp (q+1)) hc.value
    linarith only [hf,hd,he (q+1)]
  obtain ⟨E₀,h₀,h⟩ := hc.normals
  refine ⟨E₀,h₀,?_⟩
  intro x hx hn'
  have hxs : x ∈ frontier (Ω : Set (E (n+1))) \ X.joins.selected := by
    rw [X.empty,sdiff_empty]
    exact hx
  obtain ⟨b,hb,hba,hp'⟩ := h x hxs hn'
  refine ⟨X.joins.normal x,b,X.joins.normalValid x hxs,hb,?_⟩
  intro p hpt hd
  obtain ⟨hp'',hl⟩ := hp' p hpt hd
  exact ⟨_,hp'',by linarith only [he q,hba,hl]⟩

end Row
end RitzPk.Completion.Public.PolynomialHistory.V09
