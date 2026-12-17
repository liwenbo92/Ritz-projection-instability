import RitzPk.Completion.Public.NormalizedStrip

/-!
# Preserving the normalized fibres through an ambient motion

Extend the prescribed map on the occupied subgraph. Its formula at
the missing top of the strip follows by continuity along each fibre.
The prescription composes exactly, including at the proxy seam.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev Set Filter Metric
open FixedFlowHeight
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {h u v δ : E d → ℝ} {W V : E d ≃ₜ E d}
  {c L r : ℝ}

structure FibreMove (P : FixedFlowHeight Ω) (h u : E d → ℝ) (W : E d ≃ₜ E d) : Prop where
  image : W '' P.subgraph h = P.subgraph u
  fixed : ∀ x ∈ (P.proxy : Set (E d)), W x = x
  fibre : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ t ∈ Ico (0:ℝ) 1,
    W (P.normalizedFlow h (p,t)) = P.normalizedFlow u (p,t)

namespace FibreMove

theorem refl (P : FixedFlowHeight Ω) (h : E d → ℝ) :
    FibreMove P h h (Homeomorph.refl _) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  change id '' P.subgraph h = P.subgraph h
  rw [Set.image_id]

theorem trans (H : FibreMove P h u W) (G : FibreMove P u v V) :
    FibreMove P h v (W.trans V) := by
  refine ⟨?_,?_,?_⟩
  · calc
      _ = V '' (W '' P.subgraph h) := by rw [Set.image_image] <;> rfl
      _ = _ := by rw [H.image,G.image]
  · intro x hx
    exact (congrArg V (H.fixed x hx)).trans (G.fixed x hx)
  · intro p hp t ht
    exact (congrArg V (H.fibre p hp t ht)).trans (G.fibre p hp t ht)

theorem symm (H : FibreMove P h u W) : FibreMove P u h W.symm := by
  refine ⟨?_,?_,?_⟩
  · rw [← H.image]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rwa [W.symm_apply_apply]
    · exact fun x hx => ⟨W x,⟨x,hx,rfl⟩,W.symm_apply_apply x⟩
  · intro x hx
    exact (congrArg W.symm (H.fixed x hx)).symm.trans (W.symm_apply_apply _)
  · intro p hp t ht
    rw [← H.fibre p hp t ht,W.symm_apply_apply]

theorem fixed_closure (H : FibreMove P h u W) :
    ∀ x ∈ closure (P.proxy : Set (E d)), W x = x := by
  rw [closure_eq_self_union_frontier]
  rintro x (hx | hx)
  · exact H.fixed x hx
  have ht := H.fibre x hx 0 ⟨le_rfl,zero_lt_one⟩
  rwa [P.normalized_zero h x hx,P.normalized_zero u x hx] at ht

private theorem cap_limit (P : FixedFlowHeight Ω) {h : E d → ℝ}
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (hh : h p ∈ Icc (0:ℝ) P.upper) :
    Tendsto (fun t : ℝ => P.normalizedFlow h (p,t)) (𝓝[<] 1)
      (𝓝 (P.normalizedFlow h (p,1))) := by
  let f := fun t : ℝ => (p,t*h p)
  have hf : Continuous f := continuous_const.prodMk (continuous_id.mul continuous_const)
  have ht : f 1 ∈ P.smoothNeighborhood := by
    change (p,(1:ℝ)*h p) ∈ _
    rw [one_mul]
    exact P.smoothNeighborhood_contains (P.strip_subset_tube ⟨hp,hh⟩)
  have hg : ContinuousAt P.flow (f 1) :=
    P.smooth.continuousOn.continuousAt (P.smoothNeighborhood_open.mem_nhds ht)
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := hf.continuousAt.continuousWithinAt
  exact hg.tendsto.comp hlim

theorem closed_chart (H : FibreMove P h u W)
    (hh : ∀ p ∈ frontier (P.proxy : Set (E d)), h p ∈ Icc (0:ℝ) P.upper)
    (hu : ∀ p ∈ frontier (P.proxy : Set (E d)), u p ∈ Icc (0:ℝ) P.upper) :
    ∀ x ∈ P.normalizedCylinder, W (P.normalizedFlow h x) = P.normalizedFlow u x := by
  rintro ⟨p,t⟩ ⟨hp,ht,ht'⟩
  change t ≤ 1 at ht'
  rcases ht'.lt_or_eq with hlt | he
  · exact H.fibre p hp t ⟨ht,hlt⟩
  subst t
  have hw := (W.continuous.tendsto _).comp (cap_limit P (h := h) p hp (hh p hp))
  refine tendsto_nhds_unique ?_ (cap_limit P (h := u) p hp (hu p hp))
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht₁ ht₀
  exact H.fibre p hp t ⟨(show 0 < t from ht₀).le,ht₁⟩

theorem of_step (D : P.FibreData h δ c L)
    (he : ∀ p ∈ frontier (P.proxy : Set (E d)), u p = h p-r*δ p)
    (hW : W '' P.subgraph h = P.subgraph u)
    (ha : EqOn W (P.motion h δ r) (P.subgraph h)) :
    FibreMove P h u W := by
  have hpos (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) : 0 < h p := D.positive hp
  refine ⟨hW,?_,?_⟩
  · intro x hx
    have hy : x ∈ P.subgraph h := by rw [P.strip_eq h hpos]; exact Or.inl hx
    exact (ha hy).trans (D.fixed r hx)
  · intro p hp t ht
    have hh := hpos p hp
    have hy : (p,t*h p) ∈ P.strip h :=
      ⟨hp,mul_nonneg ht.1 hh.le,(mul_lt_mul_of_pos_right ht.2 hh).trans_eq (one_mul _)⟩
    have hz : P.flow (p,t*h p) ∈ P.subgraph h := by
      rw [P.strip_eq h hpos]
      exact Or.inr ⟨_,hy,rfl⟩
    change W (P.flow (p,t*h p)) = P.flow (p,t*u p)
    rw [ha hz,D.prescribed r hy]
    apply congrArg P.flow
    refine Prod.ext ?_ ?_
    · rfl
    change t*h p-r*(t*h p*δ p/h p) = t*u p
    rw [mul_right_comm t (h p) (δ p),mul_div_cancel_right₀ _ hh.ne',he p hp]
    ring

/-- Each step can depend on the current subgraph. On the entire space
the sup displacements add and the two Lipschitz bounds multiply. -/
theorem join (P : FixedFlowHeight Ω) (g : ℕ → E d → ℝ) (N : ℕ) (B c : ℝ)
    (step : ∀ j : ℕ, j < N → ∃ W : E d ≃ₜ E d, FibreMove P (g j) (g (j+1)) W ∧
      (∀ x, dist (W x) x ≤ B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y)) :
    ∃ W : E d ≃ₜ E d, FibreMove P (g 0) (g N) W ∧
      (∀ x, dist (W x) x ≤ (N:ℝ)*B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2^N*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2^N*dist x y) := by
  induction N with
  | zero =>
    refine ⟨Homeomorph.refl _,refl P _,?_,?_,?_⟩
    · intro x
      change dist x x ≤ _
      simp
    · intro x y
      change dist x y ≤ _
      simp
    · intro x y
      change dist x y ≤ _
      simp
  | succ j ih =>
    obtain ⟨V,hV,hv,hf,hb⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨U,hU,hu,hf',hb'⟩ := step j (Nat.lt_succ_self j)
    refine ⟨V.trans U,hV.trans hU,?_,?_,?_⟩
    · intro x
      calc
        _ ≤ dist (U (V x)) (V x) + dist (V x) x := dist_triangle _ _ _
        _ ≤ B*c + (j:ℝ)*B*c := add_le_add (hu _) (hv _)
        _ = _ := by rw [Nat.cast_succ]; ring
    · intro x y
      calc
        _ ≤ 2*dist (V x) (V y) := hf' _ _
        _ ≤ 2*(2^j*dist x y) := mul_le_mul_of_nonneg_left (hf x y) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    · intro x y
      calc
        _ ≤ 2^j*dist (U.symm x) (U.symm y) := hb _ _
        _ ≤ 2^j*(2*dist x y) := mul_le_mul_of_nonneg_left (hb' x y) (by positivity)
        _ = _ := by rw [pow_succ]; ring

end FibreMove
end RitzPk.Completion.Public.QualitativeFlow
