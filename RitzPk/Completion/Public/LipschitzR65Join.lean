import RitzPk.Completion.Public.LipschitzR65Supply

/-!
# Realizing the global time function with closed-interval P1 traces

Use one segment of length 2^m-1 for the body. At each subsequent
refinement only the penultimate interval is used. Its two exact sheets
are the old and new annular heights. Thus no choice of nodal data
outside a segment can change the traces required at a seam.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.Completion.Geometry FixedFlowHeight
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {L : ℝ≥0} {K C : ℝ}

private theorem last_time {i : ℕ} (hi : i+1 = 2^m) :
    dyadicTime m i = 1-heightScale m := by
  rw [eq_sub_iff_add_eq,← dyadicTime_step,hi,dyadicTime_end]

private theorem join_body (S : SegmentSupply P Q L K C) (hm : 0 < m)
    (W : Cutting P Q m)
    (hr : ∀ p ∈ frontier (P.proxy : Set (E d)), P.annularHeight Q m p ≤ P.upper)
    (hb : ∀ i : ℕ, i+1 < 2^m →
      SheetBounds P Q m L K (bodySheet P Q m i) (bodySheet P Q m (i+1))) :
    ∃ B : Body P Q m C, Samples P W.R B.value 0 (1-heightScale m) := by
  let b : ℕ := 2^m-1
  have ht : 1 < (2 : ℕ)^m := by
    cases m with
    | zero => omega
    | succ n =>
      have h : 0 < (2 : ℕ)^n := by positivity
      rw [pow_succ]
      omega
  have he : b+1 = 2^m := by unfold b; omega
  have hlo := bodySheet_zero P Q m
  have hup := bodySheet_last P Q hm he
  have h := S.get W 0 b (bodySheet P Q m) (by omega) (by omega)
    (by intro p hp; rw [hlo,hup]; exact ⟨le_rfl,hr p hp⟩)
    (fun i _ hi => hb i (by omega))
  have hz : dyadicTime m 0 = 0 := by simp [dyadicTime]
  rw [hlo,hup,hz,last_time he] at h
  exact h

private theorem join_strip (S : SegmentSupply P Q L K C) (W : Cutting P Q (m+1))
    (hr : ∀ p ∈ frontier (P.proxy : Set (E d)),
      0 ≤ P.annularHeight Q m p ∧ P.annularHeight Q (m+1) p ≤ P.upper)
    (hs : SheetBounds P Q (m+1) L K (P.annularHeight Q m) (P.annularHeight Q (m+1))) :
    ∃ B : Band P (P.annularHeight Q m) (P.annularHeight Q (m+1))
      (1-heightScale m) (1-heightScale (m+1)) C,
      Samples P W.R B.value (1-heightScale m) (1-heightScale (m+1)) := by
  let a : ℕ := 2^(m+1)-2
  have he : a+1+1 = 2^(m+1) := by
    have h : 0 < (2 : ℕ)^m := by positivity
    unfold a
    rw [pow_succ]
    omega
  have ht := last_time he
  have hz : dyadicTime (m+1) a = 1-heightScale m := by
    rw [dyadicTime_step] at ht
    linarith only [ht,heightScale_succ m]
  let U (i : ℕ) := if i = a then P.annularHeight Q m else P.annularHeight Q (m+1)
  have hlo : U a = P.annularHeight Q m := by simp [U]
  have hup : U (a+1) = P.annularHeight Q (m+1) := by simp [U]
  have h := S.get W a (a+1) U (Nat.lt_succ_self _) (by omega)
    (by rw [hlo,hup]; exact hr) (by
      intro i hi hi'
      have hi₀ : i = a := by omega
      rw [hi₀,hlo,hup]
      exact hs)
  rw [hlo,hup,hz,ht] at h
  exact h

private theorem transfer_samples {R : FixedRealization Ω} {a b : ℝ}
    {h f : E d → ℝ → ℝ} (hf : Samples P R f a b)
    (he : ∀ p ∈ frontier (P.proxy : Set (E d)), EqOn (h p) (f p) (Icc a b)) :
    Samples P R h a b := by
  obtain ⟨g,hg⟩ := hf
  exact ⟨g,fun p hp t ht => (he p hp ht).trans (hg p hp t ht)⟩

theorem join_segments (hd : 2 ≤ d) (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (W : ∀ m : ℕ, 0 < m → Cutting P Q m)
    (get : ∀ (L : ℝ≥0) (K : ℝ), 0 < K → ∃ C, SegmentSupply P Q L K C) :
    ∃ K : ℝ, ∀ᶠ m in atTop, ∃ (hm : 0 < m) (h : E d → ℝ → ℝ),
      Reparam P h K ∧ Joined P Q W m hm h := by
  obtain ⟨L,K,hK,hs⟩ := sheet_bounds hd P Q
  obtain ⟨C,S⟩ := get L K hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.and (P.annular_range Q hd))
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),eventually_ge_atTop N] with m hm hn
  have hu (i : ℕ) (hi : N ≤ i) (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      P.annularHeight Q i p ≤ P.upper :=
    ((hN i hi).2 p hp).2.le.trans (P.heightRange p hp).2
  obtain ⟨B,hB⟩ := join_body S hm (W m hm) (hu m hn) (hN m hn).1.2
  have hc (j : ℕ) : ∃ A : Layer P Q m j C, Samples P (W (m+(j+1)) (by omega)).R
      A.value (1-heightScale (m+j)) (1-heightScale (m+(j+1))) := by
    have hj : N ≤ m+j := by omega
    exact join_strip (m := m+j) S (W (m+(j+1)) (by omega))
      (fun p hp => ⟨((hN _ hj).2 p hp).1.le,hu (m+j+1) (by omega) p hp⟩) (hN _ hj).1.1
  choose A hA using hc
  obtain ⟨H,hb,ha,V,_,hv⟩ := stack hd hm S.pos S.lip B A
  refine ⟨hm,H.value,⟨S.pos,H.left,H.right,H.along,?_⟩,
    transfer_samples hB hb,fun j => transfer_samples (hA j) (ha j),V,hv⟩
  exact fun t ht p hp q hq => H.across p hp q hq t ht

end RitzPk.Completion.Public.Annular
