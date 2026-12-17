import RitzMain.Geometry.Coorientation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open Set Filter
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The local version used for a defining function whose actual-domain
identity is only given near the boundary point. No values outside that
neighborhood are used, even for a chord reaching a far-away facet vertex. -/
theorem derivative_eq_on_convex_chord_of_eventually
    {K : Set X} (hK : Convex ℝ K) {f g : X → Y}
    {x : X} (hx : x ∈ K)
    (he : ∀ᶠ z in 𝓝 x, z ∈ K → f z=g z) (hex : f x=g x)
    {A B : X →L[ℝ] Y}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x)
    {y : X} (hy : y ∈ K) : A (y-x)=B (y-x) := by
  let p : ℝ → X := fun t => x+t • (y-x)
  have hp : HasDerivAt p (y-x) 0 := by
    simpa only [p,one_smul,id_eq] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const (y-x)).const_add x
  have hpf : HasDerivAt (fun t => f (p t)) (A (y-x)) 0 := by
    simpa only [p,zero_smul,add_zero,Function.comp_def] using!
      hf.comp_hasDerivAt_of_eq 0 hp (by simp [p])
  have hpg : HasDerivAt (fun t => g (p t)) (B (y-x)) 0 := by
    simpa only [p,zero_smul,add_zero,Function.comp_def] using!
      hg.comp_hasDerivAt_of_eq 0 hp (by simp [p])
  have hpath : Tendsto p (𝓝[Ici 0] 0) (𝓝 x) := by
    simpa only [p,zero_smul,add_zero] using
      hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfg : HasDerivWithinAt (fun t => g (p t)) (A (y-x)) (Ici 0) 0 := by
    apply hpf.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ)<1)),
        hpath.eventually he] with t ht0 ht1 hte
      have hpt : p t ∈ K := by
        have ht : (1-t) • x+t • y=p t := by
          simp only [p,sub_smul,one_smul,smul_sub]
          abel
        rw [← ht]
        exact hK hx hy (sub_nonneg.mpr (le_of_lt ht1)) ht0 (by ring)
      exact (hte hpt).symm
    · simpa only [p,zero_smul,add_zero] using hex.symm
  have hUD : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 Set.self_mem_Ici
  exact (hfg.derivWithin hUD).symm.trans (hpg.hasDerivWithinAt.derivWithin hUD)

/-- The ray derivative along any chord of a convex carrier is determined
by the values on the carrier, including at an endpoint or corner. -/
theorem derivative_eq_on_convex_chord
    {K : Set X} (hK : Convex ℝ K) {f g : X → Y} (he : EqOn f g K)
    {x : X} (hx : x ∈ K) {A B : X →L[ℝ] Y}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x)
    {y : X} (hy : y ∈ K) : A (y-x) = B (y-x) := by
  exact derivative_eq_on_convex_chord_of_eventually hK hx
    (Filter.Eventually.of_forall (fun z hz => he hz)) (he hx) hf hg hy

/-- Full tangential agreement follows from all actual face chords. -/
theorem derivative_eq_on_convex_directions
    {K : Set X} (hK : Convex ℝ K) {f g : X → Y} (he : EqOn f g K)
    {x : X} (hx : x ∈ K) {A B : X →L[ℝ] Y}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    ∀ v ∈ Submodule.span ℝ {v | ∃ a ∈ K, ∃ b ∈ K, v=a-b}, A v=B v := by
  have hker : Submodule.span ℝ {v | ∃ a ∈ K, ∃ b ∈ K, v=a-b} ≤
      LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro v ⟨a,ha,b,hb,rfl⟩
    have hax := derivative_eq_on_convex_chord hK he hx hf hg ha
    have hbx := derivative_eq_on_convex_chord hK he hx hf hg hb
    have hab : a-b=(a-x)-(b-x) := by abel
    change A (a-b)-B (a-b)=0
    rw [hab, map_sub A (a-x) (b-x), map_sub B (a-x) (b-x), hax,hbx,sub_self]
  intro v hv
  have hzero := hker hv
  change A v-B v=0 at hzero
  exact sub_eq_zero.mp hzero

end RitzPk.Completion.Geometry.PieceNormal
