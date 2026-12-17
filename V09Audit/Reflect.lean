import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Vandermonde

/-! Finite reflection across a linear hyperplane. The shifted moments vanish,
so the same extrapolation works on each derivative without choosing an
ambient germ for the original function. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Reflect
open Filter Set
open scoped Topology ContDiff Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem weights (q : ℕ) :
    ∃ c : Fin (q+1) → ℝ, (∑ i, c i) = 1 ∧
      ∀ j : ℕ, j < q → ∑ i, c i * (-((i.val:ℝ)+2))^(j+1) = 0 := by
  let w (i : Fin (q+1)) := -((i.val:ℝ)+2)
  let V := Matrix.vandermonde w
  have hi : Function.Injective w := by
    intro i j h
    apply Fin.ext
    simpa [w] using h
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  have h (j : Fin (q+1)) := congrArg (fun A => A 0 j) (Matrix.nonsing_inv_mul V hv)
  refine ⟨fun i => V⁻¹ 0 i,?_,?_⟩
  · simpa [V,Matrix.mul_apply,Matrix.vandermonde_apply] using h 0
  · intro j hj
    let k : Fin (q+1) := ⟨j+1,Nat.succ_lt_succ hj⟩
    have hk : (0 : Fin (q+1)) ≠ k := by simp [Fin.ext_iff,k]
    simpa [V,Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply,hk,w,k] using h k

private theorem glue {f : E → F} {df : E → E →L[ℝ] F}
    (φ : E →L[ℝ] ℝ) (t : Set E)
    (p : ∀ x ∈ t ∩ {y | 0 ≤ φ y}, HasFDerivWithinAt f (df x) (t ∩ {y | 0 ≤ φ y}) x)
    (n : ∀ x ∈ t ∩ {y | φ y ≤ 0}, HasFDerivWithinAt f (df x) (t ∩ {y | φ y ≤ 0}) x) :
    ∀ x ∈ t, HasFDerivWithinAt f (df x) t x := by
  intro x hx
  rcases lt_trichotomy (φ x) 0 with hu|hu|hu
  · apply (n x ⟨hx,hu.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (φ.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds hu)))
  · apply ((p x ⟨hx,hu.ge⟩).union (n x ⟨hx,hu.le⟩)).mono
    exact fun y hy => (le_total 0 (φ y)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)
  · apply (p x ⟨hx,hu.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (φ.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds hu)))

variable {ι : Type} [Fintype ι] (φ : E →L[ℝ] ℝ) (v : E)
    (w c : ι → ℝ)

private def mirror (i : ι) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + w i • φ.smulRight v

private def splice (f : E → F) (x : E) : F :=
  if 0 ≤ φ x then (∑ i, c i) • f x
  else ∑ i, c i • f (mirror φ v w i x)

private theorem splice_pos {x : E} (f : E → F) (hx : 0 ≤ φ x) :
    splice φ v w c f x = (∑ i, c i) • f x := if_pos hx

private theorem splice_neg {x : E} (f : E → F) (hx : φ x ≤ 0) :
    splice φ v w c f x = ∑ i, c i • f (mirror φ v w i x) := by
  unfold splice
  split_ifs with h
  · simp [mirror,hx.antisymm h,Finset.sum_smul]
  · rfl

private theorem splice_cont {s t : Set E} (f : E → F) (hf : ContinuousOn f s)
    (ht : ∀ x ∈ t, 0 ≤ φ x → x ∈ s)
    (hr : ∀ i x, x ∈ t → φ x ≤ 0 → mirror φ v w i x ∈ s) :
    ContinuousOn (splice φ v w c f) t := by
  have p : ContinuousOn (splice φ v w c f) (t ∩ {y | 0 ≤ φ y}) :=
    ((hf.mono (fun x hx => ht x hx.1 hx.2)).const_smul (∑ i, c i)).congr
      (fun _ hx => splice_pos φ v w c f hx.2)
  have n : ContinuousOn (splice φ v w c f) (t ∩ {y | φ y ≤ 0}) := by
    refine ContinuousOn.congr (f := fun x => ∑ i, c i • f (mirror φ v w i x)) ?_
      (fun _ hx => splice_neg φ v w c f hx.2)
    exact continuousOn_finsetSum _ (fun i _ =>
      (hf.comp (mirror φ v w i).continuous.continuousOn
        (fun _ hx => hr i _ hx.1 hx.2)).const_smul (c i))
  intro x hx
  rcases lt_trichotomy (φ x) 0 with hu|hu|hu
  · apply (n x ⟨hx,hu.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (φ.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds hu)))
  · apply ((p x ⟨hx,hu.ge⟩).union (n x ⟨hx,hu.le⟩)).mono
    exact fun y hy => (le_total 0 (φ y)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)
  · apply (p x ⟨hx,hu.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (φ.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds hu)))

private def jet (df : E → E →L[ℝ] F) (x : E) :=
  splice φ v w c df x + (splice φ v w (fun i => c i * w i) df x).comp (φ.smulRight v)

private theorem jet_neg (df : E → E →L[ℝ] F) (x : E) (hx : φ x ≤ 0) :
    jet φ v w c df x =
      ∑ i, c i • (df (mirror φ v w i x)).comp (mirror φ v w i) := by
  unfold jet
  rw [splice_neg _ _ _ _ _ hx,splice_neg _ _ _ _ _ hx]
  ext y
  simp only [_root_.add_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,_root_.smul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show mirror φ v w i y = y + w i • (φ.smulRight v) y from rfl,
    map_add,map_smul,smul_add,mul_smul]

private theorem splice_deriv {s t : Set E} (f : E → F) (df : E → E →L[ℝ] F)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (df x) s x)
    (ht : ∀ x ∈ t, 0 ≤ φ x → x ∈ s)
    (hr : ∀ i x, x ∈ t → φ x ≤ 0 → mirror φ v w i x ∈ s)
    (hc : ∑ i, c i * w i = 0) :
    ∀ x ∈ t, HasFDerivWithinAt (splice φ v w c f) (jet φ v w c df x) t x := by
  apply glue φ
  · intro x hx
    have he : jet φ v w c df x = (∑ i, c i) • df x := by
      unfold jet
      rw [splice_pos _ _ _ _ _ hx.2,splice_pos _ _ _ _ _ hx.2,hc]
      simp
    rw [he]
    exact (((hf x (ht x hx.1 hx.2)).mono (fun _ hy => ht _ hy.1 hy.2)).const_smul
      (∑ i, c i)).congr (fun _ hy => splice_pos φ v w c f hy.2) (splice_pos φ v w c f hx.2)
  · intro x hx
    rw [jet_neg _ _ _ _ _ x hx.2]
    exact (HasFDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun i y => c i • f (mirror φ v w i y))
      (A' := fun i => c i • (df (mirror φ v w i x)).comp (mirror φ v w i))
      (fun i _ => ((hf _ (hr i x hx.1 hx.2)).comp x
        (mirror φ v w i).hasFDerivAt.hasFDerivWithinAt
        (fun _ hy => hr i _ hy.1 hy.2)).const_smul (c i))).congr
        (fun _ hy => splice_neg φ v w c f hy.2) (splice_neg φ v w c f hx.2)

private theorem splice_smooth {s t : Set E} (hs : UniqueDiffOn ℝ s)
    (ht : ∀ x ∈ t, 0 ≤ φ x → x ∈ s)
    (hr : ∀ i x, x ∈ t → φ x ≤ 0 → mirror φ v w i x ∈ s)
    (q : ℕ) (hc : ∀ j : ℕ, j < q → ∑ i, c i * w i ^ (j+1) = 0)
    (f : E → F) (hf : ContDiffOn ℝ q f s) :
    ContDiffOn ℝ q (splice φ v w c f) t := by
  induction q generalizing F c with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact splice_cont φ v w c f hf.continuousOn ht hr
  | succ q ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hs] at hf
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    have h0 := ih c (fun j hj => hc j (by omega)) _ hf.2.2
    have h1 := ih (fun i => c i * w i) (by
      intro j hj
      simpa only [pow_succ, mul_assoc,mul_left_comm,mul_comm] using hc (j+1) (by omega)) _ hf.2.2
    intro x hx
    rw [insert_eq_of_mem hx]
    refine ⟨t,self_mem_nhdsWithin,by simp,jet φ v w c (fderivWithin ℝ f s),?_,?_⟩
    · exact splice_deriv φ v w c f _ (fun y hy => (hf.1 y hy).hasFDerivWithinAt)
        ht hr (by simpa using hc 0 (by omega))
    · exact h0.add (h1.clm_comp contDiffOn_const)

/-- Extend a finite-order map across one hyperplane. It suffices
that the reflected sample points belong to the source. -/
theorem extend (q : ℕ) (φ : E →L[ℝ] ℝ) (v : E) {s t : Set E}
    (hs : UniqueDiffOn ℝ s) (ht : ∀ x ∈ t, 0 ≤ φ x → x ∈ s)
    (hr : ∀ i : Fin (q+1), ∀ x ∈ t, φ x ≤ 0 →
      x + (-((i.val:ℝ)+2) * φ x) • v ∈ s)
    {f : E → F} (hf : ContDiffOn ℝ q f s) :
    ∃ g : E → F, ContDiffOn ℝ q g t ∧ EqOn g f (t ∩ {x | 0 ≤ φ x}) := by
  obtain ⟨a,ha,hm⟩ := weights q
  let b := fun i : Fin (q+1) => -((i.val:ℝ)+2)
  refine ⟨splice φ v b a f, splice_smooth φ v b a hs ht ?_ q hm f hf,?_⟩
  · intro i x hx h
    simpa only [mirror,b,_root_.add_apply,ContinuousLinearMap.id_apply,
      _root_.smul_apply,ContinuousLinearMap.smulRight_apply,mul_smul] using hr i x hx h
  · intro x hx
    rw [splice_pos _ _ _ _ _ hx.2,ha,one_smul]

end RitzPk.Reflect
end
