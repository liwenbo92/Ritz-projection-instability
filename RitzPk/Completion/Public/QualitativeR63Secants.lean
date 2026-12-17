import RitzPk.Completion.Public.QualitativeR63Nodes
import RitzPk.Completion.Public.PolynomialC1Secants
import RitzPk.Completion.Public.PolynomialInverseRates

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical NNReal

variable {d q : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem interp_degree (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d) :
    VectorPolynomial q (interp b q f) :=
  fun l => (latticeLift b (fun a : BaryIndex d q => f (latticeNode b a) l)).property

theorem graph_poly (hq : 0 < q) (T : E d →ᵃ[ℝ] V) {w : E d → ℝ}
    (hw : w ∈ totalDegreeSpace d q) (L : V × ℝ →L[ℝ] ℝ) :
    (fun x => L (T x,w x)) ∈ totalDegreeSpace d q := by
  let u := (L.comp (ContinuousLinearMap.inl ℝ V ℝ)).toLinearMap.toAffineMap.comp T
  have he : (fun x => L (T x,w x)) = (fun x => u x) + L (0,1) • w := by
    funext x
    have ht : (T x,w x) = (T x,(0 : ℝ)) + w x • ((0 : V),(1 : ℝ)) := by
      ext <;> simp
    rw [ht,map_add,map_smul,smul_eq_mul,mul_comm (w x)]
    rfl
  rw [he]
  exact (totalDegreeSpace d q).add_mem
    (totalDegreeSpace_mono hq (affineMap_mem_totalDegree_one u))
    ((totalDegreeSpace d q).smul_mem _ hw)

local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

/-- The constant precedes all choices of cells and outer maps. In the
flow model take v = (scaled affine base and time, heightPiece F p b q). Absorb the
fixed proxy parametrization and time product into G. -/
theorem composition_secants (hq : 0 < q) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ (K : Set V) (G : V → E d) (v : E d → V),
      (∀ L : V →L[ℝ] ℝ, (fun x => L (v x)) ∈ totalDegreeSpace d q) →
      MapsTo v Δ K → Convex ℝ K →
      (∀ t ∈ K, DifferentiableAt ℝ G t) →
      (∀ a ∈ K, ∀ b ∈ K, ‖fderiv ℝ G a - fderiv ℝ G b‖ ≤ A * H) →
      (∀ x ∈ Δ, ∀ y ∈ Δ, dist (v x) (v y) ≤ A * H * dist x y) →
      ∀ x ∈ Δ, ∀ y ∈ Δ,
        dist (interp (FixedGrid.canonicalBasis d) q (G ∘ v) x - G (v x))
          (interp (FixedGrid.canonicalBasis d) q (G ∘ v) y - G (v y)) ≤
            C * H^2 * dist x y := by
  let b := FixedGrid.canonicalBasis d
  let R := 1 + diam (affineBasisHull b)
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one diam_nonneg
  obtain ⟨C,hC,hr⟩ := canonical_node_rates (d := d) hq
  have hc₁ := hC 1
  refine ⟨A^2*(1+R*C 1),by positivity,?_⟩
  intro H hH K G v hv hm hc hd ho hl
  let z := b 0
  have hz : z ∈ affineBasisHull b := subset_convexHull ℝ _ ⟨0,rfl⟩
  let D := fderiv ℝ G (v z)
  let u := G (v z) - D (v z)
  let p (x : E d) := u + D (v x)
  have hp : VectorPolynomial q p := by
    intro t
    exact (totalDegreeSpace d q).add_mem (const_mem d q (u t))
      (hv ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t).comp D))
  have hs (x) (hx : x ∈ affineBasisHull b) (y) (hy : y ∈ affineBasisHull b) :
      dist (p x-G (v x)) (p y-G (v y)) ≤ A*H*(A*H*dist x y) := by
    have ht (a) (ha : a ∈ K) :
        HasFDerivWithinAt (fun w => u+D w-G w) (D-fderiv ℝ G a) K a :=
      ((D.hasFDerivAt.const_add u).sub (hd a ha).hasFDerivAt).hasFDerivWithinAt
    apply le_trans _ (mul_le_mul_of_nonneg_left (hl x hx y hy) (mul_pos hA hH).le)
    simpa only [dist_eq_norm,p] using
      hc.norm_image_sub_le_of_norm_hasFDerivWithin_le ht
        (fun t ht => ho _ (hm hz) t ht) (hm hy) (hm hx)
  let a := A*H*(A*H*R)
  have ha : 0 < a := by unfold a; positivity
  let r (x : E d) := a⁻¹ • (interp b q (G ∘ v) x - p x)
  have hpoly : VectorPolynomial q r := by
    intro t
    exact (totalDegreeSpace d q).smul_mem (a⁻¹)
      ((totalDegreeSpace d q).sub_mem (interp_degree (q := q) b (G ∘ v) t) (hp t))
  have hnodes (i : BaryIndex d q) : ‖r (latticeNode b i)‖ ≤ 1 := by
    have hi := latticeNode_mem b hq i
    have he : p z = G (v z) := sub_add_cancel _ _
    have hw := hs _ hi _ hz
    rw [he,sub_self,dist_zero_right,← dist_eq_norm,dist_comm (p _)] at hw
    unfold r
    rw [interp_node b _ hq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ← div_eq_inv_mul,div_le_iff₀ ha,one_mul,← dist_eq_norm]
    have hb : dist (latticeNode b i) z ≤ R :=
      (dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded hi hz).trans
        (le_add_of_nonneg_left zero_le_one)
    exact hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (mul_pos hA hH).le)
      (mul_pos hA hH).le)
  have he (x) : interp b q (G ∘ v) x - G (v x) = (p x-G (v x)) + a • r x := by
    unfold r
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  intro x hx y hy
  have hw : dist (a • r x) (a • r y) ≤ a * (C 1 * dist x y) := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (C1.canonical_secant hr hpoly hnodes hx hy) ha.le
  rw [he x,he y]
  apply (dist_add_add_le _ _ _ _).trans
  apply (add_le_add (hs x hx y hy) hw).trans_eq
  unfold a
  ring

end RitzPk.Completion.Public.QualitativeFlow
