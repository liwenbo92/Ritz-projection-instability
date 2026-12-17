import RitzPk.Geometry.PhysicalSimilarity
import RitzPk.Interface.MatchedLocalPk
import RitzMain.Realization.CompactLipschitzH01
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Same-domain H01 membership on an actual convex open patch.

The public field theorem assumes the actual open domain is the interior
of the compact convex cell union. It proves H01 membership from complete
matched polynomial data and zero values on the actual whole boundary.
The proof contracts the globally Lipschitz zero extension into the open
domain, then proves convergence in both actual L2 graph coordinates.

This is deliberately not a theorem on arbitrary cracked or nonconvex
domains. Equality of closed carriers alone never supplies its open-domain
hypothesis. No H01 membership or desired energy identity is a premise.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology ContDiff

variable {d : ℕ}

namespace BoundaryH01

private def ratio (n : ℕ) : ℝ := 1-(1/((n : ℝ)+1))/2

private theorem ratio_bounds (n : ℕ) : (1/2 : ℝ) ≤ ratio n ∧ ratio n < 1 := by
  have hden : 0 < (n : ℝ)+1 := by positivity
  have hpos : 0 < 1/((n : ℝ)+1) := one_div_pos.mpr hden
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hle : 1/((n : ℝ)+1) ≤ 1 := (div_le_one hden).mpr (by linarith)
  dsimp [ratio]
  constructor <;> linarith

private theorem ratio_pos (n : ℕ) : 0 < ratio n :=
  lt_of_lt_of_le (by norm_num) (ratio_bounds n).1

private theorem ratio_inv_le (n : ℕ) : (ratio n)⁻¹ ≤ 2 := by
  apply (inv_le_iff_one_le_mul₀ (ratio_pos n)).mpr
  linarith [(ratio_bounds n).1]

private theorem ratio_tendsto : Tendsto ratio atTop (𝓝 (1 : ℝ)) := by
  unfold ratio; simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)))

private theorem ratio_inv_tendsto :
    Tendsto (fun n => (ratio n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  simpa using ratio_tendsto.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

private def shift (c : E d) (n : ℕ) : E d := (1-ratio n) • c

private def shrink (c : E d) (n : ℕ) : E d → E d :=
  similarityMap (LinearIsometryEquiv.refl ℝ (E d)) (shift c n) (ratio n)

private def expand (c : E d) (n : ℕ) : E d → E d :=
  similarityInv (LinearIsometryEquiv.refl ℝ (E d)) (shift c n) (ratio n)

private def approx (c : E d) (n : ℕ) (f : E d → ℝ) : E d → ℝ :=
  similarityTransport (LinearIsometryEquiv.refl ℝ (E d)) (shift c n) (ratio n) f

private theorem expand_eq (c : E d) (n : ℕ) (x : E d) :
    expand c n x = c+(ratio n)⁻¹ • (x-c) := by
  change (ratio n)⁻¹ • (x-(1-ratio n) • c) = _
  simp only [smul_sub, smul_smul, mul_sub, mul_one,
    inv_mul_cancel₀ (ratio_pos n).ne', sub_smul, one_smul]
  abel

private theorem expand_tendsto (c x : E d) :
    Tendsto (fun n => expand c n x) atTop (𝓝 x) := by
  simp_rw [expand_eq]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).add (ratio_inv_tendsto.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x-c) atTop (𝓝 (x-c)))))

private theorem shrink_mem_interior {K : Set (E d)} (hK : Convex ℝ K)
    (c : E d) (hc : c ∈ interior K) (n : ℕ) {x : E d} (hx : x ∈ K) :
    shrink c n x ∈ interior K := by
  exact hK.combo_interior_self_mem_interior hc hx
    (sub_pos.mpr (ratio_bounds n).2) (ratio_pos n).le (by ring)

private theorem approx_lipschitz {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (c : E d) (n : ℕ) :
    LipschitzWith (2*C) (approx c n f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd : dist (expand c n x) (expand c n y) = (ratio n)⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : expand c n x-expand c n y = (ratio n)⁻¹ • (x-y) := by
      rw [expand_eq,expand_eq]
      simp only [smul_sub]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ratio_pos n))]
  change dist (f (expand c n x)) (f (expand c n y)) ≤ _
  calc
    dist (f (expand c n x)) (f (expand c n y)) ≤ C * dist (expand c n x) (expand c n y) :=
      hf.dist_le_mul _ _
    _ = ((C : ℝ)*(ratio n)⁻¹)*dist x y := by rw [hd]; ring
    _ ≤ ((C : ℝ)*2)*dist x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ratio_inv_le n) C.coe_nonneg) dist_nonneg
    _ = (↑(2*C : ℝ≥0))*dist x y := by push_cast; ring

private theorem approx_compact {f : E d → ℝ} (hs : HasCompactSupport f)
    (c : E d) (n : ℕ) : HasCompactSupport (approx c n f) :=
  similarityTransport_hasCompactSupport _ _ (ratio_pos n).ne' hs

private theorem approx_support {f : E d → ℝ} (hs : HasCompactSupport f)
    (c : E d) (n : ℕ) : tsupport (approx c n f) ⊆ shrink c n '' tsupport f :=
  similarityTransport_tsupport_subset _ _ (ratio_pos n).ne' hs

/-- Only genuine local smoothness is used at a.e. points. In particular,
an a.e. assertion is not evaluated at unrelated moving inverse points. -/
private theorem approx_gradient_tendsto_at {f : E d → ℝ} (c x : E d)
    (hloc : ∃ p : E d → ℝ, ContDiff ℝ 1 p ∧ f =ᶠ[𝓝 x] p) :
    Tendsto (fun n => gradient (approx c n f) x) atTop (𝓝 (gradient f x)) := by
  obtain ⟨p,hp,heq⟩ := hloc
  obtain ⟨U,hUeq,hUopen,hxU⟩ := _root_.mem_nhds_iff.mp heq
  have hpc : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hp.continuous_fderiv (by norm_num))
  have hxgrad : gradient f x = gradient p x := by
    unfold gradient
    rw [heq.fderiv_eq]
  have hevent : (fun n => gradient (approx c n f) x) =ᶠ[atTop]
      (fun n => (ratio n)⁻¹ • gradient p (expand c n x)) := by
    filter_upwards [(expand_tendsto c x).eventually (hUopen.mem_nhds hxU)] with n hn
    have hnear : approx c n f =ᶠ[𝓝 x] approx c n p := by
      have hInv : ContinuousAt (expand c n) x :=
        (similarityInv_continuous (LinearIsometryEquiv.refl ℝ (E d))
          (shift c n) (ratio n)).continuousAt
      filter_upwards [hInv.tendsto.eventually (hUopen.mem_nhds hn)] with y hy
      exact hUeq hy
    have hg : gradient (approx c n f) x = gradient (approx c n p) x := by
      unfold gradient
      rw [hnear.fderiv_eq]
    rw [hg]
    exact similarityTransport_gradient _ _ _ x (hp.differentiable (by norm_num) _)
  have hlim := ratio_inv_tendsto.smul (hpc.continuousAt.tendsto.comp (expand_tendsto c x))
  have hlim' : Tendsto (fun n => (ratio n)⁻¹ • gradient p (expand c n x))
      atTop (𝓝 (gradient p x)) := by simpa only [one_smul, Function.comp_apply] using hlim
  rw [hxgrad]
  exact hlim'.congr' hevent.symm

private theorem gradient_eq_zero_of_notMem_tsupport {f : E d → ℝ} {x : E d}
    (hx : x ∉ tsupport f) : gradient f x = 0 := by
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]

private theorem integral_sq_error_tendsto {F : Type*} [NormedAddCommGroup F]
    {a : ℕ → E d → F} {b : E d → F} {B : ℝ} {K : Set (E d)}
    (hK : volume K < ⊤)
    (ha : ∀ n, AEStronglyMeasurable (a n) volume) (hb : AEStronglyMeasurable b volume)
    (hbounda : ∀ n x, ‖a n x‖ ≤ B) (hboundb : ∀ x, ‖b x‖ ≤ B)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x in K, ‖a n x-b x‖^2) atTop (𝓝 (0 : ℝ)) := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK⟩
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => ‖a n x-b x‖^2) (volume.restrict K) :=
    (((ha n).sub hb).norm.pow 2).restrict
  have hB (n : ℕ) : ∀ᵐ x ∂volume.restrict K, ‖‖a n x-b x‖^2‖ ≤ (2*B)^2 := by
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le _ _).trans (by linarith [hbounda n x,hboundb x]))
  have hl : ∀ᵐ x ∂volume.restrict K,
      Tendsto (fun n => ‖a n x-b x‖^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hlim] with x hx
    simpa using ((hx.sub_const (b x)).norm.pow 2)
  simpa using tendsto_integral_of_dominated_convergence (fun _ : E d => (2*B)^2)
    hm (integrable_const _) hB hl

/-- A compact Lipschitz field locally C1 a.e. and supported on a compact
convex body belongs to H01 of that body's actual interior. -/
theorem compactLipschitzGraph_mem_interior_H01
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (K : Set (E d)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (c : E d) (hc : c ∈ interior K) (hsK : tsupport f ⊆ K)
    (hloc : ∀ᵐ x ∂volume, ∃ p : E d → ℝ, ContDiff ℝ 1 p ∧ f =ᶠ[𝓝 x] p) :
    compactLipschitzGraph hf hs ∈ H01 (⟨interior K,isOpen_interior⟩ : TopologicalSpace.Opens (E d)) := by
  let Ω : TopologicalSpace.Opens (E d) := ⟨interior K,isOpen_interior⟩
  let fₙ : ℕ → E d → ℝ := fun n => approx c n f
  have hLip (n : ℕ) : LipschitzWith (2*C) (fₙ n) := approx_lipschitz hf c n
  have hComp (n : ℕ) : HasCompactSupport (fₙ n) := approx_compact hs c n
  have hIn (n : ℕ) : tsupport (fₙ n) ⊆ (Ω : Set (E d)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := approx_support hs c n hx
    exact shrink_mem_interior hconv c hc n (hsK hy)
  have hKall (n : ℕ) : tsupport (fₙ n) ⊆ K := (hIn n).trans interior_subset
  have hMem (n : ℕ) : compactLipschitzGraph (hLip n) (hComp n) ∈ H01 Ω :=
    compactLipschitzGraph_mem_H01 (hLip n) (hComp n) Ω (hIn n)
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hvlim := integral_sq_error_tendsto (a := fₙ) (b := f) (B := B) hK.measure_lt_top
    (fun n => (hLip n).continuous.aestronglyMeasurable) hf.continuous.aestronglyMeasurable
    (fun n x => hB (expand c n x)) hB
    (Eventually.of_forall (fun x => hf.continuous.continuousAt.tendsto.comp (expand_tendsto c x)))
  have hgradlim : ∀ᵐ x ∂volume,
      Tendsto (fun n => gradient (fₙ n) x) atTop (𝓝 (gradient f x)) := by
    filter_upwards [hloc] with x hx
    exact approx_gradient_tendsto_at c x hx
  have hgb (n : ℕ) (x : E d) : ‖gradient (fₙ n) x‖ ≤ (2*C : ℝ≥0) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using
      norm_fderiv_le_of_lipschitz ℝ (hLip n) (x₀ := x)
  have hgf (x : E d) : ‖gradient f x‖ ≤ (2*C : ℝ≥0) := by
    have h : ‖gradient f x‖ ≤ (C : ℝ) := by
      simpa only [gradient,LinearIsometryEquiv.norm_map] using
        norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
    exact h.trans (by push_cast; nlinarith [C.coe_nonneg])
  have hglim := integral_sq_error_tendsto (a := fun n => gradient (fₙ n))
    (b := gradient f) (B := (2*C : ℝ≥0)) hK.measure_lt_top
    (fun n => (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient (hLip n) (hComp n) 2).1)
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2).1 hgb hgf hgradlim
  have hglobalv (n : ℕ) : (∫ x in K, ‖fₙ n x-f x‖^2) = ∫ x : E d, ‖fₙ n x-f x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hfn : fₙ n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hKall n h))
    have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsK h))
    simp [hfn,hf₀]
  have hglobalg (n : ℕ) : (∫ x in K, ‖gradient (fₙ n) x-gradient f x‖^2) =
      ∫ x : E d, ‖gradient (fₙ n) x-gradient f x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [gradient_eq_zero_of_notMem_tsupport (fun h => hx (hKall n h)),
      gradient_eq_zero_of_notMem_tsupport (fun h => hx (hsK h))]
    simp
  have herror : Tendsto (fun n => (∫ x : E d, ‖fₙ n x-f x‖^2)+
      (∫ x : E d, ‖gradient (fₙ n) x-gradient f x‖^2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hglobalv,hglobalg,zero_add] using hvlim.add hglim
  have hclosure : compactLipschitzGraph hf hs ∈ closure (H01 Ω : Set (GraphL2 d)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (herror.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
    have hv := norm_toLp_two_sq_eq_integral
      (((hLip n).continuous.memLp_of_hasCompactSupport (hComp n)).sub
        (hf.continuous.memLp_of_hasCompactSupport hs))
    have hg := norm_toLp_two_sq_eq_integral
      ((RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient (hLip n) (hComp n) 2).sub
        (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2))
    rw [MemLp.toLp_sub ((hLip n).continuous.memLp_of_hasCompactSupport (hComp n))
      (hf.continuous.memLp_of_hasCompactSupport hs)] at hv
    rw [MemLp.toLp_sub (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient (hLip n) (hComp n) 2)
      (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)] at hg
    have hv' : ‖(compactLipschitzGraph (hLip n) (hComp n)).1-(compactLipschitzGraph hf hs).1‖^2 =
        ∫ x : E d, ‖fₙ n x-f x‖^2 := hv
    have hg' : ‖(compactLipschitzGraph (hLip n) (hComp n)).2-(compactLipschitzGraph hf hs).2‖^2 =
        ∫ x : E d, ‖gradient (fₙ n) x-gradient f x‖^2 := hg
    rw [← hv',← hg'] at hn
    refine ⟨compactLipschitzGraph (hLip n) (hComp n),hMem n,?_⟩
    rw [dist_comm,dist_eq_norm,Prod.norm_def]
    refine max_lt ?_ ?_
    · apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hn
    · apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt hn
  rw [(H01_isClosed Ω).closure_eq] at hclosure
  exact hclosure

end BoundaryH01

section MatchedFields
variable {ι : Type*} [Fintype ι]

/-- A.e. local polynomial smoothness is obtained on full cell interiors;
the exceptional cell frontiers are null by their actual convexity. -/
theorem gluedPk_ae_locally_contDiff {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (p : matchedLocalPk degree cells) :
    ∀ᵐ x ∂volume, ∃ f : E d → ℝ, ContDiff ℝ 1 f ∧ gluedPk p =ᶠ[𝓝 x] f := by
  have hi (i : ι) : ∀ᵐ x ∂volume, x ∈ cells i → x ∈ interior (cells i) := by
    apply (ae_restrict_iff' (hcompact i).measurableSet).mp
    rw [convex_restrictVolume_eq_interior (cells i) (hconv i)]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hall : ∀ᵐ x ∂volume, ∀ i, x ∈ cells i → x ∈ interior (cells i) :=
    ae_all_iff.mpr hi
  filter_upwards [hall] with x hx
  by_cases hmem : x ∈ ⋃ i, cells i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    refine ⟨(p.val i).val,(totalDegree_contDiff (p.val i).property).of_le (by simp),?_⟩
    filter_upwards [isOpen_interior.mem_nhds (hx i hi)] with y hy
    exact gluedPk_on_cell p i (interior_subset hy)
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    have hclosed : IsClosed (⋃ i, cells i) := (isCompact_iUnion hcompact).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with y hy
    exact gluedPk_zero_outside_union p hy

/-- Same-domain membership for the actual convex interior. Zero values
are imposed on the whole cell part outside that open set, not just on a
selected list of vertices. -/
theorem exists_H01_of_boundaryZeroMatchedPk_convex
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (hcellconv : ∀ i, Convex ℝ (cells i))
    (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hInt : (interior K).Nonempty)
    (hUnion : (⋃ i, cells i) = K) (hΩ : (Ω : Set (E d)) = interior K)
    (p : matchedLocalPk degree cells)
    (hzero : ∀ i x, x ∈ cells i → x ∉ (Ω : Set (E d)) → (p.val i).val x = 0) :
    ∃ u : H01 Ω, (H01_value Ω u : E d → ℝ) =ᵐ[volume] gluedPk p ∧
      (H01_gradient Ω u : E d → E d) =ᵐ[volume] gradient (gluedPk p) := by
  have hcover : (Ω : Set (E d)) ⊆ ⋃ i, cells i := by rw [hUnion,hΩ]; exact interior_subset
  let p' : supportedMatchedPk degree cells (Ω : Set (E d)) := ⟨p,hzero⟩
  have hcont := gluedPk_supported_continuous (fun i => (hcompact i).isClosed)
    Ω hcover (subset_refl _) p'
  obtain ⟨L,hL⟩ := gluedPk_lipschitz_of_continuous hcompact p hcont
  have hsK : tsupport (gluedPk p) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (gluedPk_zero_outside_union p (by simpa only [hUnion] using h))
  have hs : HasCompactSupport (gluedPk p) := hK.of_isClosed_subset isClosed_closure hsK
  obtain ⟨c,hc⟩ := hInt
  have hmem := BoundaryH01.compactLipschitzGraph_mem_interior_H01 hL hs K hK hKconv c hc hsK
    (gluedPk_ae_locally_contDiff hcompact hcellconv p)
  have hOpens : Ω = (⟨interior K,isOpen_interior⟩ : TopologicalSpace.Opens (E d)) :=
    SetLike.coe_injective hΩ
  rw [← hOpens] at hmem
  exact ⟨⟨compactLipschitzGraph hL hs,hmem⟩,
    MemLp.coeFn_toLp (hL.continuous.memLp_of_hasCompactSupport hs),
    MemLp.coeFn_toLp (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hL hs 2)⟩

/-- The whole-boundary hypothesis suffices because the actual domain is
explicitly the convex body's interior. Its closure equality is proved
from convexity and nonempty interior, not used to infer the open set. -/
theorem exists_H01_of_matchedPk_zero_on_frontier_convex
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (hcellconv : ∀ i, Convex ℝ (cells i))
    (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hInt : (interior K).Nonempty)
    (hUnion : (⋃ i, cells i) = K) (hΩ : (Ω : Set (E d)) = interior K)
    (p : matchedLocalPk degree cells)
    (hboundary : ∀ i x, x ∈ cells i → x ∈ frontier (Ω : Set (E d)) → (p.val i).val x = 0) :
    ∃ u : H01 Ω, (H01_value Ω u : E d → ℝ) =ᵐ[volume] gluedPk p ∧
      (H01_gradient Ω u : E d → E d) =ᵐ[volume] gradient (gluedPk p) := by
  have hclosure : closure (Ω : Set (E d)) = K := by
    rw [hΩ,hKconv.closure_interior_eq_closure_of_nonempty_interior hInt,hK.isClosed.closure_eq]
  apply exists_H01_of_boundaryZeroMatchedPk_convex hcompact hcellconv Ω K hK hKconv hInt hUnion hΩ p
  intro i x hx hnot
  apply hboundary i x hx
  change x ∈ closure (Ω : Set (E d)) ∧ x ∉ interior (Ω : Set (E d))
  constructor
  · rw [hclosure,← hUnion]
    exact mem_iUnion.mpr ⟨i,hx⟩
  · simpa only [Ω.isOpen.interior_eq] using hnot

/-- Every whole-boundary-zero matched tuple is realized in the full
same-domain cellwise polynomial trial space. The output retains both its
actual value and actual weak-gradient representatives. -/
theorem exists_fullAffineP_of_matchedPk_zero_on_frontier_convex
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hcompact : ∀ i, IsCompact (cells i)) (hcellconv : ∀ i, Convex ℝ (cells i))
    (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hInt : (interior K).Nonempty)
    (hUnion : (⋃ i, cells i) = K) (hΩ : (Ω : Set (E d)) = interior K)
    (p : matchedLocalPk degree cells)
    (hboundary : ∀ i x, x ∈ cells i → x ∈ frontier (Ω : Set (E d)) → (p.val i).val x = 0) :
    ∃ u : fullAffineP Ω degree cells (fun i => (hcompact i).measurableSet)
        (fun i => (hcompact i).isBounded),
      (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume] gluedPk p ∧
      (H01_gradient Ω (u : H01 Ω) : E d → E d) =ᵐ[volume] gradient (gluedPk p) := by
  obtain ⟨u,hu,hg⟩ := exists_H01_of_matchedPk_zero_on_frontier_convex
    hcompact hcellconv Ω K hK hKconv hInt hUnion hΩ p hboundary
  have hmem : u ∈ fullAffineP Ω degree cells (fun i => (hcompact i).measurableSet)
      (fun i => (hcompact i).isBounded) := by
    apply (mem_fullAffineP_iff Ω degree cells _ _ u).mpr
    intro i
    obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp (p.val i).property
    refine ⟨c,?_⟩
    rw [hc]
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (hcompact i).measurableSet] with x hx hxi
    exact hx.trans (gluedPk_on_cell p i hxi)
  exact ⟨⟨u,hmem⟩,hu,hg⟩

end MatchedFields
end RitzPk
