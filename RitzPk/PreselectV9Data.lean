import RitzPk.PreselectV9Clock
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

theorem obtain_row (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ B : TopologicalSpace.Opens (E (n+1)), Bornology.IsBounded (B : Set (E (n+1))) ∧
      Nonempty (Row Ω B q) := by
  obtain ⟨P,hP⟩ := intrinsic_presentation hd q hq Ω hΩ hne hreg
  obtain ⟨J,hj⟩ := hP.2
  obtain ⟨B,hi,hb,buf⟩ := buffer_exists P.realization.mesh.bounded
  obtain ⟨Y⟩ := projected_catalogue hd hq P hne
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ (Y.subpower hP.1) 1 zero_lt_one
  have hz := first_supply hd hq J Y hi buf (Nat.le_refl 1)
  rw [single_dilation] at hz
  obtain ⟨Z⟩ := hz
  obtain ⟨X,_⟩ := preselect Z hj L
  exact ⟨B,hb,⟨X⟩⟩

namespace Row
variable (X : Row Ω B q)

theorem fine : Tendsto (fun i => (X.Y i).mesh.maxDiameter) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => (mul_pos X.positive.2.1 (dyadic_pos i)).le.trans (X.sizes i).1)
    (fun i => (X.sizes i).2)
  simpa using dyadic_tendsto_zero.const_mul X.u

theorem vanish (j : ℕ) (hj : 0 < j) :
    Tendsto (fun i => X.G.comparison * (X.Y i).mesh.maxDiameter ^ j) atTop (𝓝 0) := by
  simpa [zero_pow hj.ne'] using (X.fine.pow j).const_mul X.G.comparison

theorem exhaustive (K : Set (E (n+1))) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E (n+1)))) :
    ∀ᶠ i in atTop, K ⊆ ((X.Y i).domain : Set (E (n+1))) := by
  obtain ⟨r,hr,hb⟩ := hc.exists_cthickening_subset_open Ω.isOpen hi
  filter_upwards [(X.vanish (q+1) (by omega)).eventually (gt_mem_nhds hr)] with i h x hx
  let y := (X.Y i).home.symm x
  have hy : (X.Y i).home y = x := (X.Y i).home.apply_symm_apply _
  have hxy := (X.controlled i).value y
  rw [hy,dist_comm] at hxy
  exact ⟨y,hb (mem_cthickening_of_dist_le y x r K hx (hxy.trans h.le)),hy⟩

def data (hq : 1 ≤ q) (hb : Bornology.IsBounded (B : Set (E (n+1)))) : Data Ω where
  ambient := B
  bounded := hb
  domain i := (X.Y i).domain
  mesh i := (X.Y i).mesh
  inside := Eventually.of_forall fun i => (X.controlled i).inside
  exhaustive := X.exhaustive
  reference := FixedGrid.canonicalBasis (n+1)
  q := q
  q_pos := hq
  κ := X.κ
  κ_pos := X.positive.1
  C := X.G.forward
  polynomial := Eventually.of_forall fun i =>
    ⟨(X.Y i).mesh.refSimplex,X.shape i,(X.Y i).conforms.1,(X.Y i).conforms.2.1,(X.Y i).conforms.2.2,
      (X.Y i).degree,fun j hj hu => (X.controlled i).derivatives.1 j (by omega) hu⟩
  ell := 1
  ell_pos := zero_lt_one
  lower := X.l
  upper := X.u
  lower_pos := X.positive.2.1
  upper_pos := X.positive.2.2
  sizes := Eventually.of_forall fun i => by simpa only [mul_one] using X.sizes i
  subpower := X.lower

end Row
end RitzPk.Completion.Public.PolynomialHistory.V09
