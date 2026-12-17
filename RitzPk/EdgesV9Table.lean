import RitzPk.EdgesV9Minimal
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

theorem parallel {a c v : V} (hv : v ≠ 0)
    (ha : inner ℝ a v = 0) (hc : inner ℝ c v = 0) (x y : V) :
    inner ℝ a x * inner ℝ c y = inner ℝ a y * inner ℝ c x := by
  have h (u w : V) := OrthonormalBasis.sum_inner_mul_inner B u w
  simp only [Fin.sum_univ_two] at h
  rw [← h] at ha hc
  have hdet : inner ℝ a (B 0)*inner ℝ c (B 1) - inner ℝ a (B 1)*inner ℝ c (B 0) = 0 := by
    by_cases h0 : inner ℝ (B 0) v = 0
    · have h1 : inner ℝ (B 1) v ≠ 0 := by
        intro h1
        apply hv
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [← h v v,h0,h1]; ring
      exact (mul_eq_zero.mp (show _ * inner ℝ (B 1) v = 0 by
        linear_combination inner ℝ a (B 0) * hc - inner ℝ c (B 0) * ha)).resolve_right h1
    exact (mul_eq_zero.mp (show _ * inner ℝ (B 0) v = 0 by
      linear_combination inner ℝ c (B 1) * ha - inner ℝ a (B 1) * hc)).resolve_right h0
  rw [← h a x,← h c y,← h a y,← h c x]
  linear_combination (inner ℝ (B 0) x*inner ℝ (B 1) y -
    inner ℝ (B 0) y*inner ℝ (B 1) x)*hdet

theorem tangent {a : V} (ha : a ≠ 0) : ∃ v : V, v ≠ 0 ∧ inner ℝ a v = 0 := by
  let u := inner ℝ a (B 0)
  let w := inner ℝ a (B 1)
  refine ⟨w • B 0 - u • B 1,?_,?_⟩
  · intro e
    have e0 := congrArg (inner ℝ (B 0)) e
    have e1 := congrArg (inner ℝ (B 1)) e
    simp only [inner_sub_right,real_inner_smul_right,OrthonormalBasis.inner_eq_ite,inner_zero_right] at e0 e1
    norm_num at e0 e1
    have ht := OrthonormalBasis.sum_inner_mul_inner B a a
    apply ha
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← ht,Fin.sum_univ_two]
    change u * _ + w * _ = _
    rw [e0,e1]; ring
  · simp only [w,u,inner_sub_right,real_inner_smul_right]; ring

theorem table (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V))
    (p : ι → V) (hp : ∀ i, inner ℝ (n i) (p i) = b i)
    (ho : ∀ i j, j ≠ i → b j < inner ℝ (n j) (p i)) :
    ∃ P : Polygon Ω ι, P.Sides ∧ ∀ i, P.n i = ‖n i‖⁻¹ • n i ∧ P.p i = p i := by
  obtain ⟨z,hz⟩ := hne
  have hi (i) := (h z).mp hz i
  have hn (i) : n i ≠ 0 := by
    intro he
    have hx := hi i
    rw [← hp i,he,inner_zero_left,inner_zero_left] at hx
    exact lt_irrefl _ hx
  let N := fun i => ‖n i‖⁻¹ • n i
  have hg (i) (x : V) : lin (N i) (p i) x = ‖n i‖⁻¹ * (inner ℝ (n i) x - b i) := by
    rw [lin,show N i = _ from rfl,real_inner_smul_left,inner_sub_right,hp]
  have he (i) (x : V) : lin (N i) (p i) x = 0 ↔ inner ℝ (n i) x = b i := by
    rw [hg,mul_eq_zero,or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (hn i))),sub_eq_zero]
  obtain ⟨s,hs⟩ := vertices h ⟨z,hz⟩ hb
  let P : Polygon Ω ι := {
    n := N, p := p, verts := s, hull := hs
    unit := fun i => by
      simp [N,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))]
    inside := fun x => by
      rw [h x]
      exact forall_congr' fun i => by rw [hg,mul_pos_iff_of_pos_left
        (inv_pos.mpr (norm_pos_iff.mpr (hn i))),sub_pos]
    side := fun i => (closed_cuts h ⟨z,hz⟩ _).mpr fun j => by
      by_cases e : j = i
      · subst j; exact (hp i).symm.le
      exact (ho i j e).le
    meet := by
      intro i j hij x _ y _ hx hy hx' hy'
      by_contra hxy
      have a := (he i x).mp hx
      have c := (he j x).mp hy
      have ha : inner ℝ (n i) (x-y) = 0 := by rw [inner_sub_right,a,(he i y).mp hx',sub_self]
      have hc : inner ℝ (n j) (x-y) = 0 := by rw [inner_sub_right,c,(he j y).mp hy',sub_self]
      have hh := parallel (sub_ne_zero.mpr hxy) ha hc (z-x) (p i-x)
      rw [inner_sub_right,inner_sub_right,inner_sub_right,inner_sub_right,a,c,hp,sub_self,zero_mul] at hh
      exact (mul_pos (sub_pos.mpr (hi i)) (sub_pos.mpr (ho i j hij.symm))).ne' hh }
  refine ⟨P,?_,fun i => ⟨rfl,rfl⟩⟩
  intro i
  obtain ⟨v,hv,ht⟩ := tangent (hn i)
  have hf : ∀ᶠ t : ℝ in 𝓝 0, p i + t • v ∈ closure (Ω : Set V) := by
    simp only [closed_cuts h ⟨z,hz⟩,inner_add_right,real_inner_smul_right]
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · subst j; simp [hp,ht]
    have hc : Continuous (fun t : ℝ => inner ℝ (n j) (p i) + t*inner ℝ (n j) v) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using ho i j e :
      b j < inner ℝ (n j) (p i) + 0*inner ℝ (n j) v))).mono fun _ hy => le_of_lt hy
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hf⟩ := (ht0.and (hf.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,hf,(he i _).mpr ?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,ht,hp,mul_zero,add_zero]
  · exact fun e => smul_ne_zero ht'.ne' hv (add_eq_left.mp e)

end RitzPk.PlanarV5.Regular.Reduce
end
