import RitzPk.FitV8Compact
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev Set Metric FixedFlowHeight
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {h u : E d → ℝ} {L : ℝ≥0}

namespace FibreMove

theorem join_compact (A : Set (E d)) (P : FixedFlowHeight Ω) (g : ℕ → E d → ℝ) (N : ℕ) (B c : ℝ)
    (step : ∀ j : ℕ, j < N → ∃ W : E d ≃ₜ E d, EqOn W id A ∧ FibreMove P (g j) (g (j+1)) W ∧
      (∀ x, dist (W x) x ≤ B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y)) :
    ∃ W : E d ≃ₜ E d, EqOn W id A ∧ FibreMove P (g 0) (g N) W ∧
      (∀ x, dist (W x) x ≤ (N:ℝ)*B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2^N*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2^N*dist x y) := by
  induction N with
  | zero =>
    refine ⟨Homeomorph.refl _,fun _ _ => rfl,refl P _,?_,?_,?_⟩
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
    obtain ⟨V,ev,hV,hv,hf,hb⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨U,eu,hU,hu,hf',hb'⟩ := step j (Nat.lt_succ_self j)
    refine ⟨V.trans U,fun x hx => (congrArg U (ev hx)).trans (eu hx),hV.trans hU,?_,?_,?_⟩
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

private theorem path_data_fixed (H : P.TubeHeight h L) (U : P.TubeHeight u L)
    {c : ℝ} (hsmall : c ≤ P.lower/2)
    (hg : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ h p-u p ∧ h p-u p ≤ c)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    P.FibreData (fun p => h p-s*(h p-u p)) (fun p => h p-u p) c
      ((L:ℝ)+((L:ℝ)+(L:ℝ))) := by
  let δ := fun p => h p-u p
  have hδ (x) (hx : x ∈ frontier (P.proxy : Set (E d))) (y)
      (hy : y ∈ frontier (P.proxy : Set (E d))) :
      |δ x-δ y| ≤ ((L:ℝ)+(L:ℝ))*dist x y := by
    have h₁ := H.lip.dist_le_mul x hx y hy
    have h₂ := U.lip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h₁ h₂
    rw [show δ x-δ y = (h x-h y)-(u x-u y) by unfold δ; ring,add_mul]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine ⟨hsmall,?_,hg,?_,?_⟩
  · intro p hp
    have hlow := mul_le_of_le_one_left (hg p hp).1 hs.2
    refine ⟨?_,(sub_le_self _ (mul_nonneg hs.1 (hg p hp).1)).trans (H.range p hp).2⟩
    linarith only [hlow,(U.range p hp).1]
  · intro x hx y hy
    have h₁ := H.lip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h₁
    change |h x-s*δ x-(h y-s*δ y)| ≤ _
    rw [show h x-s*δ x-(h y-s*δ y) = (h x-h y)-s*(δ x-δ y) by ring,add_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hs.1]
    exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hδ x hx y hy))
  · intro x hx y hy
    exact (hδ x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left L.coe_nonneg) dist_nonneg)

set_option maxHeartbeats 1200000 in
/-- The number of steps is fixed by the extension threshold before
choosing either height. The intermediate maps retain the fibre formula. -/
theorem descend_compact (P : FixedFlowHeight Ω) (hd : 0 < d) (L : ℝ≥0) :
    ∃ M R : ℝ, 0 < M ∧ ∀ (h u : E d → ℝ) (c : ℝ), 0 ≤ c → c ≤ P.lower/2 →
      P.TubeHeight h L → P.TubeHeight u L →
      (∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ h p-u p ∧ h p-u p ≤ c) →
      ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧ FibreMove P h u W ∧
        (∀ x, dist (W x) x ≤ M*c) ∧
        (∀ x y, dist (W x) (W y) ≤ M*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ M*dist x y) := by
  obtain ⟨K,hK,hbound⟩ := P.motion_bound ((L:ℝ)+((L:ℝ)+(L:ℝ))) (by positivity)
  obtain ⟨a,B,ha,_,hsmall⟩ := P.small_compact hd K hK
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  let N := n+1
  have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
  have hwidth : 1/(N : ℝ) ≤ a := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using hn.le
  let s := fun j : ℕ => (j : ℝ)/(N : ℝ)
  have hs₀ : s 0 = 0 := by simp [s]
  have hs₁ : s N = 1 := div_self hN.ne'
  have hs (j : ℕ) (hj : j ≤ N) : s j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg j) hN.le,?_⟩
    exact (div_le_one hN).mpr (by exact_mod_cast hj)
  have hdiff (j : ℕ) : s (j+1)-s j = 1/(N : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left]
  let M := max ((N : ℝ)*B) ((2 : ℝ)^N)
  have hM : (2 : ℝ)^N ≤ M := le_max_right _ _
  obtain ⟨b,hb⟩ := P.height_ball
  let t := (N:ℝ)*P.lower
  let R := b+t
  refine ⟨M,R,lt_of_lt_of_le (by positivity : 0 < (2 : ℝ)^N) hM,?_⟩
  intro h u c hc hc' H U hg
  let δ := fun p => h p-u p
  let g := fun j p => h p-s j*δ p
  have hg₀ : g 0 = h := by funext p; simp [g,hs₀]
  have hg₁ : g N = u := by funext p; simp [g,hs₁,δ]
  have hstep : ∀ j : ℕ, j < N → ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧ FibreMove P (g j) (g (j+1)) W ∧
      (∀ x, dist (W x) x ≤ B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) := by
    intro j hj
    let r := s (j+1)-s j
    have hpos : 0 ≤ r := by unfold r; rw [hdiff]; positivity
    have hle : r ≤ a := (hdiff j).le.trans hwidth
    have hr : r ≤ 1 := (sub_le_self _ (hs j hj.le).1).trans (hs (j+1) hj).2
    have D := path_data_fixed H U hc' hg _ (hs j hj.le)
    have D' := path_data_fixed H U hc' hg _ (hs (j+1) hj)
    have he (p : E d) (_ : p ∈ frontier (P.proxy : Set (E d))) :
        g (j+1) p = g j p-r*δ p := by unfold g r; ring
    have him : P.motion (g j) δ r '' P.subgraph (g j) = P.subgraph (g (j+1)) :=
      D.image (r := r) (u := g (j+1)) (fun _ hp => D'.positive hp) he
    obtain ⟨hm,hres⟩ := hbound (g j) δ c r D hc hpos hr
    have hct : c ≤ r*t := by
      unfold r t
      rw [hdiff,← mul_assoc,one_div,inv_mul_cancel₀ hN.ne',one_mul]
      linarith only [P.lower_pos,hc']
    obtain ⟨W,hout,hW,hmove,hf,hb',ha⟩ :=
      hsmall r c hpos hle hc _ _ _ him hm hres b t (hb _ (fun _ hp => (D.range _ hp).2))
        (mul_pos hN P.lower_pos) hct
    exact ⟨W,hout,of_step D he hW ha,hmove,hf,hb'⟩
  obtain ⟨W,hout,hW,hmove,hf,hb⟩ := join_compact _ P g N B c hstep
  rw [hg₀,hg₁] at hW
  refine ⟨W,hout,hW,?_,?_,?_⟩
  · intro x
    exact (hmove x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
  · intro x y
    exact (hf x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)
  · intro x y
    exact (hb x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)

end FibreMove
end RitzPk.Completion.Public.QualitativeFlow
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry FixedFlowHeight
open scoped Classical NNReal Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {K H : ℝ} {W : E d ≃ₜ E d}

set_option maxHeartbeats 1400000 in
/-- Both heights descend to P.height minus the common value budget.
The inverse motion on the way back has the same sup displacement as
the forward motion. -/
theorem compact_two_sided (P : FixedFlowHeight Ω) (hd : 0 < d) (L : ℝ≥0) :
    ∃ K R : ℝ, 0 < K ∧ ∀ (u : E d → ℝ) (c : ℝ), 0 ≤ c → 2*c ≤ P.lower/2 →
      LipschitzOnWith L u (frontier (P.proxy : Set (E d))) →
      (∀ p ∈ frontier (P.proxy : Set (E d)), dist (u p) (P.height p) ≤ c ∧
        u p ≤ P.upper) →
      ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧ GraphTransport P u K c W := by
  let B := max P.heightLip L
  obtain ⟨M,R,hM,lower⟩ := FibreMove.descend_compact P hd B
  let K := max (4*M) (M*M)
  have hK : M*M ≤ K := le_max_right _ _
  refine ⟨K,R,(mul_pos hM hM).trans_le hK,?_⟩
  intro u c hc hc' hlip hgap
  let w := fun p => P.height p-c
  have h₁ : P.TubeHeight P.height B := by
    refine ⟨P.heightLipschitz.weaken (le_max_left _ _),?_⟩
    intro p hp
    exact ⟨(half_le_self P.lower_pos.le).trans (P.heightRange p hp).1,(P.heightRange p hp).2⟩
  have hw : P.TubeHeight w B := by
    refine ⟨?_,?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro p hp z hz
      unfold w
      rw [dist_sub_right]
      exact h₁.lip.dist_le_mul p hp z hz
    · intro p hp
      unfold w
      exact ⟨by linarith only [hc,hc',(P.heightRange p hp).1],
        (sub_le_self _ hc).trans (P.heightRange p hp).2⟩
  have hg (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      0 ≤ u p-w p ∧ u p-w p ≤ 2*c := by
    have h := (hgap p hp).1
    rw [Real.dist_eq,abs_le] at h
    unfold w
    constructor <;> linarith only [h.1,h.2]
  have h₂ : P.TubeHeight u B :=
    ⟨hlip.weaken (le_max_right _ _),fun p hp =>
      ⟨(hw.range p hp).1.trans (sub_nonneg.mp (hg p hp).1),(hgap p hp).2⟩⟩
  obtain ⟨A,hA,ha,ha₀,ha₁,ha₂⟩ := lower P.height w (2*c) (by positivity) hc' h₁ hw (by
    intro p hp
    unfold w
    constructor <;> linarith only [hc])
  obtain ⟨D,hD,hd',hd₀,hd₁,hd₂⟩ := lower u w (2*c) (by positivity) hc' h₂ hw hg
  have hm := ha.trans hd'.symm
  have him : (A.trans D.symm) '' (Ω : Set (E d)) = P.subgraph u := by
    have hdom : (Ω : Set (E d)) = P.subgraph P.height := P.domain_eq
    rw [hdom]
    exact hm.image
  refine ⟨A.trans D.symm,fun x hx => (congrArg D.symm ((hA hx).trans (hD hx).symm)).trans (D.symm_apply_apply x),him,hm.fixed_closure,hm.closed_chart
    (fun p hp => ⟨(h₁.pos p hp).le,(h₁.range p hp).2⟩)
    (fun p hp => ⟨(h₂.pos p hp).le,(h₂.range p hp).2⟩),?_,?_,?_,h₂.pos⟩
  · intro x
    have h : dist (D.symm (A x)) (A x) ≤ M*(2*c) := by
      have ht := hd₀ (D.symm (A x))
      rwa [D.apply_symm_apply,dist_comm] at ht
    calc
      _ ≤ dist (D.symm (A x)) (A x) + dist (A x) x := dist_triangle _ _ _
      _ ≤ M*(2*c)+M*(2*c) := add_le_add h (ha₀ x)
      _ = 4*M*c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hc
  · intro x y
    apply (hd₂ (A x) (A y)).trans
    apply (mul_le_mul_of_nonneg_left (ha₁ x y) hM.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK dist_nonneg
  · intro x y
    apply (ha₂ (D x) (D y)).trans
    apply (mul_le_mul_of_nonneg_left (hd₁ x y) hM.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK dist_nonneg

theorem compact_transport (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ K R : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧
      GraphTransport P (globalHeight P Q m q) K (heightScale m) W := by
  obtain ⟨C,hC,L,hg⟩ := globalHeight_bounds P Q hd hq
  obtain ⟨B,R,hB,make⟩ := compact_two_sided (wider P) (by omega) L
  have hlim : Tendsto (fun m => 2*(C*heightScale m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (heightScale_tendsto_zero.const_mul C).const_mul 2
  let K := max B (B*C)
  have hK : B ≤ K := le_max_left _ _
  refine ⟨K,R,hB.trans_le hK,?_⟩
  filter_upwards [hg,hlim.eventually (Iio_mem_nhds (half_pos P.lower_pos))] with m hm hs
  obtain ⟨W,ho,hW⟩ := make (globalHeight P Q m q) (C*heightScale m)
    (mul_pos hC (heightScale_pos m)).le (le_of_lt hs) hm.1
    (fun p hp => ⟨(hm.2 p hp).1,(hm.2 p hp).2.2.le⟩)
  refine ⟨W,ho,hW.image,hW.fixed,hW.chart,?_,?_,?_,hW.positive⟩
  · intro x
    apply (hW.move x).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (heightScale_pos m).le
  · intro x y
    exact (hW.forward x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  · intro x y
    exact (hW.back x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)

end RitzPk.Completion.Public.QualitativeFlow
