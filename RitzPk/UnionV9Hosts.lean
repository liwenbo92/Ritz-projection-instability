import RitzPk.OrbitV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

open RitzPk.FitV8.Step (p P target site separate)
open Filter
open scoped Topology
variable {m a b : ℕ} {lo up κ : ℝ}

open RitzPk.FitV8.Step (p_bounds p_gap)
variable {i j : ℕ}

theorem center_mem : (p : Fin (n+1) → ℝ) ∈ P (n+1) := by
  have hp : 0 < 1/(((n+1 : ℕ) : ℝ)+1) := by positivity
  constructor
  · intro i
    constructor <;> linarith [(p_bounds i).1,(p_bounds i).2]
  intro i j h
  change p j ≤ p i
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  linarith [p_gap h]

theorem target_inside (hm : n+1+5 ≤ m) : target (n+1) m 2 ⊆ P (n+1) := by
  have hp : 0 < 1/(((n+1 : ℕ) : ℝ)+1) := by positivity
  have hN : 3 * (((n+1 : ℕ) : ℝ)+1) ≤ (2:ℝ)^m := by
    have h : 3 * ((n+1)+1) ≤ 2^m := by
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      rw [pow_add] at ht
      have := Nat.lt_two_pow_self (n := n+1)
      norm_num at ht
      omega
    exact_mod_cast h
  have hd : dyadic m * 3 ≤ 1/(((n+1 : ℕ) : ℝ)+1) := by
    rw [dyadic,one_div,inv_pow,inv_mul_eq_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · intro i
    have h0 := (center_mem (n := n)).1 i
    simp only [site,Nat.cast_ofNat]
    refine ⟨add_nonneg h0.1 (mul_nonneg (dyadic_pos _).le (by linarith [(hx.1 i).1])),?_⟩
    have hh := mul_le_mul_of_nonneg_left (show 2 + x i - p i ≤ 3 by linarith [(hx.1 i).2])
      (dyadic_pos m).le
    linarith [(p_bounds i).2]
  intro i j h
  have hy : x j ≤ x i := hx.2 h
  have hz : p j ≤ p i := (center_mem (n := n)).2 h
  have hl : dyadic m ≤ 1 := by linarith [(p_bounds i).1,(p_bounds i).2]
  change site m 2 x j ≤ site m 2 x i
  unfold site
  nlinarith [dyadic_pos m]

def centerLimit (T : Chart I) := chart T p

theorem limit_inside (T : Chart I) : centerLimit T ∈ (Ω : Set (E (n+1))) :=
  I.support_inside ((Twin.frame_image T).subset (mem_image_of_mem _ center_mem))

theorem agree (T V : Chart I) (hm : n+1+5 ≤ m) : hostAt T m = hostAt V m := by
  rw [host_image,host_image]
  exact ((Twin.frame_agrees T V).mono (target_inside hm)).image_eq

theorem hostAt_subset (T : Chart I) (hm : n+1+5 ≤ m) : hostAt T m ⊆ I.support := by
  rw [host_image]
  exact (Set.image_mono (target_inside hm)).trans (Twin.frame_image T).subset

theorem hostAt_disjoint (T V : Chart I) (_hi : n+1+5 ≤ i) (hj : n+1+5 ≤ j) (hne : i ≠ j) :
    Disjoint (hostAt T i) (hostAt V j) := by
  rw [agree V T hj]
  exact hne.lt_or_gt.elim (disjoint T) (fun h => (disjoint T h).symm)

theorem limit_misses (T V : Chart I) (hm : n+1+5 ≤ m) : centerLimit T ∉ hostAt V m := by
  rw [agree V T hm,host_image]
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  have hu : site m 2 x = p := Twin.frame_inj T he
  let i : Fin (n+1) := 0
  have hv := congrFun hu i
  simp only [site,Nat.cast_ofNat] at hv
  linarith [mul_pos (dyadic_pos m) (show 0 < 2 + x i - p i by
    linarith [(hx.1 i).1,((center_mem (n := n)).1 i).2])]

theorem hostAt_finite (T : Chart I) (V : ℕ → Chart I) (level : ℕ → ℕ)
    (hl : ∀ j, n+1+5 ≤ level j) (hinj : Function.Injective level)
    (x : E (n+1)) (hx : x ≠ centerLimit T) :
    ∃ U : Set (E (n+1)), IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ∃ y ∈ U, y ∈ hostAt (V j) (level j)}.Finite := by
  obtain ⟨U,W,hU,hW,hxU,hpW,hsep⟩ := t2_separation hx
  refine ⟨U,hU,hxU,?_⟩
  have he : ∀ᶠ j in atTop, hostAt T j ⊆ W := by
    by_contra h
    have hf := frequently_iff_seq_forall.mp (not_eventually.mp h)
    obtain ⟨l,hl',hh⟩ := hf
    choose z hz hw using fun j => Set.not_subset.mp (hh j)
    obtain ⟨j,hj⟩ := ((accumulates_along T hl' hz).eventually (hW.mem_nhds hpW)).exists
    exact hw j hj
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  apply ((Set.finite_Iic M).preimage hinj.injOn).subset
  rintro j ⟨y,hy,h⟩
  rw [agree _ T (hl j)] at h
  exact le_of_not_ge (fun hg => Set.disjoint_left.mp hsep hy (hM _ hg h))

end RitzPk.Completion.Public.PolynomialHistory.Centered
