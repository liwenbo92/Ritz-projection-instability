import RitzPk.BoundedV5Planar
import Mathlib.Analysis.Convex.KreinMilman
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.PlanarV5.Regular.Reduce
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} {ι : Type} [Fintype ι]
variable {n : ι → V} {b : ι → ℝ}

def Cuts (Ω : TopologicalSpace.Opens V) (n : ι → V) (b : ι → ℝ) : Prop :=
  ∀ x, x ∈ Ω ↔ ∀ i, b i < inner ℝ (n i) x

omit [Fintype ι] in
theorem closed_cuts (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty) (x : V) :
    x ∈ closure (Ω : Set V) ↔ ∀ i, b i ≤ inner ℝ (n i) x := by
  constructor
  · intro hx i
    exact closure_minimal (t := {z | b i ≤ inner ℝ (n i) z})
      (fun z hz => ((h z).mp hz i).le) (isClosed_le continuous_const
        (continuous_const.inner continuous_id)) hx
  intro hx
  obtain ⟨z,hz⟩ := hne
  let f : ℝ → V := fun t => (1-t) • x + t • z
  have hf : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [ContinuousWithinAt,f] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  apply mem_closure_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  apply (h _).mpr
  intro i
  change 0 < t at ht
  change t < 1 at hu
  simp only [f,inner_add_right,real_inner_smul_right]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (hx i)),
    mul_pos ht (sub_pos.mpr ((h z).mp hz i))]

theorem vertices (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ s : Finset V, closure (Ω : Set V) = convexHull ℝ (s : Set V) := by
  let K := closure (Ω : Set V)
  have hc : Convex ℝ K := by
    intro x hx y hy a c ha hc he
    apply (closed_cuts h hne _).mpr
    intro i
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    nlinarith [congrArg (fun v : ℝ => v * b i) he, mul_le_mul_of_nonneg_left ((closed_cuts h hne _).mp hx i) ha,
      mul_le_mul_of_nonneg_left ((closed_cuts h hne _).mp hy i) hc]
  let act := fun x : V => {i | inner ℝ (n i) x = b i}
  have hi : Set.InjOn act (K.extremePoints ℝ) := by
    intro x hx y hy he
    have ha : ∀ᶠ t : ℝ in 𝓝 0, (1+t) • x + (-t) • y ∈ K := by
      simp only [K,closed_cuts h hne,inner_add_right,real_inner_smul_right]
      apply eventually_all.mpr
      intro i
      by_cases ht : inner ℝ (n i) x = b i
      · have ht' : inner ℝ (n i) y = b i := show i ∈ act y from he ▸ (show i ∈ act x from ht)
        exact Eventually.of_forall fun t => by rw [ht,ht']; linarith
      · have hs := lt_of_le_of_ne ((closed_cuts h hne _).mp hx.1 i) (Ne.symm ht)
        have hh : Continuous (fun t : ℝ => (1+t)*inner ℝ (n i) x + -t*inner ℝ (n i) y) := by fun_prop
        exact (hh.continuousAt.eventually (lt_mem_nhds (by simpa using hs :
          b i < (1+(0:ℝ))*inner ℝ (n i) x + -0*inner ℝ (n i) y))).mono fun _ ht => le_of_lt ht
    have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,ha⟩ := (ht0.and (ha.filter_mono nhdsWithin_le_nhds)).exists
    change 0 < t at ht
    symm
    apply hx.2 hy.1 ha
    refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,by field_simp; ring,?_⟩
    rw [smul_add,smul_smul,smul_smul,add_left_comm,← add_smul,
      show t/(1+t) + 1/(1+t)* -t = 0 by field_simp; ring,
      show 1/(1+t)*(1+t) = 1 by field_simp,zero_smul,one_smul,add_zero]
  have hf := Set.Finite.of_injOn (f := act) (mapsTo_univ _ _) hi finite_univ
  have hk : IsCompact K := hb.isCompact_closure
  refine ⟨hf.toFinset,?_⟩
  rw [hf.coe_toFinset,← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact (closure_convexHull_extremePoints hk hc).symm

end RitzPk.PlanarV5.Regular.Reduce
end
