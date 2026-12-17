import RitzPk.Completion.Public.LipschitzR64Fibres

/-!
# Stacking finite bands up to the true scalar height

All bands use one common time coordinate. A vertical estimate telescopes
without an additional factor at a seam. The last endpoint is obtained
from the actual annular gap estimate, with no differentiability premise
on a seam or at the limiting height.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzPk.Completion.Geometry
open Set Metric Filter
open scoped Classical Topology NNReal

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {Q : SurfaceP1Hierarchy P.proxy} {K a b : ℝ} {low high : E d → ℝ}

structure Band (P : FixedFlowHeight Ω) (low high : E d → ℝ) (a b K : ℝ) where
  value : E d → ℝ → ℝ
  left : ∀ p ∈ frontier (P.proxy : Set (E d)), value p a = low p
  right : ∀ p ∈ frontier (P.proxy : Set (E d)), value p b = high p
  along : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    s ≤ t → t-s ≤ K * (value p t - value p s) ∧ value p t - value p s ≤ K * (t-s)
  across : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ q ∈ frontier (P.proxy : Set (E d)),
    ∀ t ∈ Icc a b, dist (value p t) (value q t) ≤ K * dist p q

abbrev Body (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) (K : ℝ) :=
  Band P (fun _ => 0) (P.annularHeight Q m) 0 (1-heightScale m) K

abbrev Layer (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m j : ℕ) (K : ℝ) :=
  Band P (P.annularHeight Q (m+j)) (P.annularHeight Q (m+(j+1)))
    (1-heightScale (m+j)) (1-heightScale (m+(j+1))) K

namespace Band
variable (B : Band P low high a b K) {p : E d}

theorem mono (hk : 0 < K) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    MonotoneOn (B.value p) (Icc a b) := by
  intro s hs t ht hst
  apply sub_nonneg.mp
  refine le_of_mul_le_mul_left ?_ hk
  rw [mul_zero]
  exact (sub_nonneg.mpr hst).trans (B.along p hp s hs t ht hst).1

theorem metric (hk : 0 < K) (hp : p ∈ frontier (P.proxy : Set (E d)))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist s t ≤ K * dist (B.value p s) (B.value p t) ∧
      dist (B.value p s) (B.value p t) ≤ K * dist s t := by
  have aux (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (h : y ≤ x) :
      dist x y ≤ K * dist (B.value p x) (B.value p y) ∧
      dist (B.value p x) (B.value p y) ≤ K * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (B.mono hk hp hy hx h))]
    exact B.along p hp y hy x hx h
  rcases le_total t s with h | h
  · exact aux s hs t ht h
  · rw [dist_comm s t,dist_comm (B.value p s)]
    exact aux t ht s hs h

theorem onto (hk : 0 < K) (hab : a ≤ b) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    SurjOn (B.value p) (Icc a b) (Icc (low p) (high p)) := by
  have h : LipschitzOnWith ⟨K,hk.le⟩ (B.value p) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun _ hs _ ht => (B.metric hk hp hs ht).2
  rw [← B.left p hp,← B.right p hp]
  exact intermediate_value_Icc hab h.continuousOn

end Band

namespace Paste

variable {u : ℕ → ℝ} {v : ℕ → E d → ℝ}
  (A : ∀ i, Band P (v i) (v (i+1)) (u i) (u (i+1)) K)

private theorem ordered (hu : Monotone u) {p : E d} (hp : p ∈ frontier (P.proxy : Set (E d)))
    (i : ℕ) (s : ℝ) (hs : s ∈ Icc (u i) (u (i+1))) (j : ℕ) (hij : i ≤ j) :
    ∀ t ∈ Icc (u j) (u (j+1)), s ≤ t →
      t-s ≤ K * ((A j).value p t - (A i).value p s) ∧
      (A j).value p t - (A i).value p s ≤ K * (t-s) := by
  induction j, hij using Nat.le_induction with
  | base => exact (A i).along p hp s hs
  | succ j hij ih =>
    intro t ht _
    have h₁ := ih (u (j+1)) ⟨hu (Nat.le_succ j),le_rfl⟩
      (hs.2.trans (hu (Nat.succ_le_succ hij)))
    have h₂ := (A (j+1)).along p hp (u (j+1)) ⟨le_rfl,hu (Nat.le_succ _)⟩ t ht ht.1
    rw [(A j).right p hp] at h₁
    rw [(A (j+1)).left p hp] at h₂
    constructor
    · linarith only [h₁.1,h₂.1]
    · linarith only [h₁.2,h₂.2]

private theorem same (hu : Monotone u) (hk : 0 < K) {p : E d}
    (hp : p ∈ frontier (P.proxy : Set (E d))) {t : ℝ} {i j : ℕ}
    (hi : t ∈ Icc (u i) (u (i+1))) (hj : t ∈ Icc (u j) (u (j+1))) (hij : i ≤ j) :
    (A i).value p t = (A j).value p t := by
  obtain ⟨h₁,h₂⟩ := ordered A hu hp i t hi j hij t hj le_rfl
  rw [sub_self] at h₁ h₂
  rw [mul_zero] at h₂
  exact le_antisymm (sub_nonneg.mp (le_of_mul_le_mul_left
    (by rw [mul_zero]; exact h₁) hk)) (sub_nonpos.mp h₂)

/-- Every finite seam is in both adjacent closed bands. Arbitrary
selection of a containing interval gives the prescribed trace on both. -/
private theorem paste (hu : Monotone u) (hzero : u 0 = 0) (hz : v 0 = fun _ => 0)
    (hb : ∀ j, u (j+1) < 1) (ht : Tendsto (fun j => u (j+1)) atTop (𝓝 1))
    (hv : ∀ p ∈ frontier (P.proxy : Set (E d)),
      Tendsto (fun j => v (j+1) p) atTop (𝓝 (P.height p)))
    (hk : 0 < K) (hl : (P.heightLip : ℝ) ≤ K) :
    ∃ H : Band P (fun _ => 0) P.height 0 1 K, ∀ i p, p ∈ frontier (P.proxy : Set (E d)) →
      EqOn (H.value p) ((A i).value p) (Icc (u i) (u (i+1))) := by
  let covers (t : ℝ) := ∃ i, t ∈ Icc (u i) (u (i+1))
  have cover (t : ℝ) (hs : 0 ≤ t) (he : t < 1) : covers t := by
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds he)).exists
    have h : t ≤ u (n+1) := (show t < u (n+1) from hn).le
    clear hn
    induction n with
    | zero => exact ⟨0,hzero.trans_le hs,h⟩
    | succ j ih =>
      rcases le_total t (u (j+1)) with h' | h'
      · exact ih h'
      · exact ⟨j+1,h',h⟩
  let f (p : E d) (t : ℝ) :=
    if h : covers t then (A (Classical.choose h)).value p t else P.height p
  have agree (i : ℕ) (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      EqOn (f p) ((A i).value p) (Icc (u i) (u (i+1))) := by
    intro t ht'
    have h : covers t := ⟨i,ht'⟩
    unfold f
    rw [dif_pos h]
    rcases le_total (Classical.choose h) i with hle | hle
    · exact same A hu hk hp (Classical.choose_spec h) ht' hle
    · exact (same A hu hk hp ht' (Classical.choose_spec h) hle).symm
  have ends (p : E d) : f p 1 = P.height p := by
    have h : ¬ covers 1 := by
      rintro ⟨j,hj⟩
      exact (hb j).not_ge hj.2
    unfold f
    rw [dif_neg h]
  have finite (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) (s : ℝ) (hs : 0 ≤ s)
      (t : ℝ) (ht' : t < 1) (hst : s ≤ t) :
      t-s ≤ K * (f p t-f p s) ∧ f p t-f p s ≤ K * (t-s) := by
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨i,hi⟩ := cover s hs (hlt.trans ht')
    obtain ⟨j,hj⟩ := cover t (hs.trans hlt.le) ht'
    have hij : i ≤ j := by
      by_contra! h
      exact hlt.not_ge (hj.2.trans ((hu h).trans hi.1))
    rw [agree i p hp hi,agree j p hp hj]
    exact ordered A hu hp i s hi j hij t hj hlt.le
  refine ⟨⟨f,?_,fun p _ => ends p,?_,?_⟩,agree⟩
  · intro p hp
    have h : f p (u 0) = v 0 p :=
      (agree 0 p hp ⟨le_rfl,hu (Nat.le_succ _)⟩).trans ((A 0).left p hp)
    rwa [hzero,hz] at h
  · intro p hp s hs t ht' hst
    rcases ht'.2.eq_or_lt with he | he
    · subst t
      rcases hst.eq_or_lt with he | hlt
      · subst s
        simp
      have hlim : ∀ᶠ j in atTop, u (j+1)-s ≤ K * (v (j+1) p - f p s) ∧
          v (j+1) p - f p s ≤ K * (u (j+1)-s) := by
        filter_upwards [ht.eventually (lt_mem_nhds hlt)] with j hj
        have h := finite p hp s hs.1 _ (hb j) (show s < u (j+1) from hj).le
        rw [agree j p hp (show u (j+1) ∈ Icc (u j) (u (j+1)) from
          ⟨hu (Nat.le_succ _),le_rfl⟩),(A j).right p hp] at h
        exact h
      rw [ends]
      have hx := ht.sub_const s
      have hy := (hv p hp).sub_const (f p s)
      exact ⟨le_of_tendsto_of_tendsto hx (hy.const_mul K) (hlim.mono fun _ h => h.1),
        le_of_tendsto_of_tendsto hy (hx.const_mul K) (hlim.mono fun _ h => h.2)⟩
    · exact finite p hp s hs.1 t he hst
  · intro p hp q hq t ht'
    rcases ht'.2.eq_or_lt with he | he
    · subst t
      rw [ends,ends]
      exact (P.heightLipschitz.dist_le_mul p hp q hq).trans
        (mul_le_mul_of_nonneg_right hl dist_nonneg)
    obtain ⟨i,hi⟩ := cover t ht'.1 he
    rw [agree i p hp hi,agree i q hq hi]
    exact (A i).across p hp q hq t hi

end Paste

private theorem top_profile (hk : 0 < K) (H : Band P (fun _ => 0) P.height 0 1 K)
    (he : ∀ j p, p ∈ frontier (P.proxy : Set (E d)) →
      H.value p (1-heightScale (m+j)) = P.annularHeight Q (m+j) p) :
    ∃ V : Profile P Q m, V.Rates K ∧ ∀ p r, V.time p r = H.value p (1-heightScale m*r) := by
  let t (r : ℝ) := 1-heightScale m*r
  have hp := heightScale_pos m
  have hm : heightScale m ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : t r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hr.2).trans hm),
      sub_le_self _ (mul_nonneg hp.le hr.1)⟩
  let V : Profile P Q m := {
    time := fun p r => H.value p (t r)
    zero := fun p h => by simpa only [t,mul_zero,sub_zero] using H.right p h
    dyadic := fun p h j => by
      have hscale : heightScale (m+j) = heightScale m * heightScale j := pow_add _ _ _
      simpa only [t,hscale] using he j p h
    order := by
      intro p h r hr s hs hrs
      exact H.mono hk h (ht hs) (ht hr)
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hrs hp.le) _) }
  refine ⟨V,⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro p h r hr s hs
    have hdist : dist (t r) (t s) = heightScale m * dist r s := by
      rw [Real.dist_eq,Real.dist_eq,show t r-t s = heightScale m * (s-r) by unfold t; ring,
        abs_mul,abs_of_pos hp,abs_sub_comm s r]
    rw [← hdist]
    exact H.metric hk h (ht hr) (ht hs)
  · intro p h q hq r hr
    exact H.across p h q hq (t r) (ht hr)

/-- The body and every finite layer retain their exact values on both
closed ends. The limiting graph is the original hitting height. -/
theorem stack (hd : 2 ≤ d) (hm : 0 < m) (hk : 0 < K) (hl : (P.heightLip : ℝ) ≤ K)
    (B : Body P Q m K) (A : ∀ j, Layer P Q m j K) :
    ∃ H : Band P (fun _ => 0) P.height 0 1 K,
      (∀ p ∈ frontier (P.proxy : Set (E d)),
        EqOn (H.value p) (B.value p) (Icc 0 (1-heightScale m))) ∧
      (∀ j p, p ∈ frontier (P.proxy : Set (E d)) →
        EqOn (H.value p) ((A j).value p)
          (Icc (1-heightScale (m+j)) (1-heightScale (m+(j+1))))) ∧
      ∃ V : Profile P Q m, V.Rates K ∧ ∀ p r, V.time p r = H.value p (1-heightScale m*r) := by
  let u : ℕ → ℝ := fun n =>
    Nat.casesOn (motive := fun _ => ℝ) n 0 (fun j => 1-heightScale (m+j))
  let v : ℕ → E d → ℝ := fun n =>
    Nat.casesOn (motive := fun _ => E d → ℝ) n (fun _ => 0) (fun j => P.annularHeight Q (m+j))
  let W : ∀ i, Band P (v i) (v (i+1)) (u i) (u (i+1)) K := fun n =>
    Nat.casesOn (motive := fun i => Band P (v i) (v (i+1)) (u i) (u (i+1)) K) n B A
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero =>
      change 0 ≤ 1-heightScale m
      have hlt : heightScale m < 1 :=
        pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega)
      exact sub_nonneg.mpr hlt.le
    | succ j =>
      change 1-heightScale (m+j) ≤ 1-heightScale (m+j+1)
      rw [heightScale_succ]
      exact sub_le_sub_left (half_le_self (heightScale_pos _).le) _
  have hd₀ : Tendsto (fun j => heightScale (m+j)) atTop (𝓝 0) :=
    heightScale_tendsto_zero.comp (show StrictMono (fun j => m+j) from
      fun _ _ h => Nat.add_lt_add_left h _).tendsto_atTop
  have ht : Tendsto (fun j => u (j+1)) atTop (𝓝 1) := by
    change Tendsto (fun j => 1-heightScale (m+j)) atTop (𝓝 1)
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using hc.sub hd₀
  have hv (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      Tendsto (fun j => v (j+1) p) atTop (𝓝 (P.height p)) := by
    change Tendsto (fun j => P.annularHeight Q (m+j) p) atTop (𝓝 (P.height p))
    have hc : 0 ≤ P.heightCost Q := mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le
    have hgap : Tendsto (fun j => P.height p - P.annularHeight Q (m+j) p) atTop (𝓝 0) := by
      apply squeeze_zero (fun j => le_trans (mul_nonneg
        (show 0 ≤ 2*P.heightCost Q+2 by positivity) (heightScale_pos (m+j)).le)
        (P.annular_gap Q hd (m+j) hp).1) (fun j => (P.annular_gap Q hd (m+j) hp).2)
      simpa only [mul_zero] using hd₀.const_mul (4*P.heightCost Q+2)
    have h : Tendsto (fun _ : ℕ => P.height p) atTop (𝓝 (P.height p)) := tendsto_const_nhds
    simpa only [sub_sub_cancel,sub_zero] using h.sub hgap
  obtain ⟨H,hH⟩ := Paste.paste W hu rfl rfl (fun j =>
    sub_lt_self _ (heightScale_pos (m+j))) ht hv hk hl
  refine ⟨H,hH 0,fun j => hH (j+1),top_profile hk H ?_⟩
  intro j p hp
  have hsame := hH (j+1) p hp (show u (j+1) ∈ Icc (u (j+1)) (u (j+1+1)) from
    ⟨le_rfl,hu (Nat.le_succ (j+1))⟩)
  exact hsame.trans ((A j).left p hp)

end RitzPk.Completion.Public.Annular
