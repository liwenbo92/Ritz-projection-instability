import RitzPk.Completion.Public.QualitativeR64TransportGluing

/-!
# Prescribing the identity on the exterior of a fixed ball

For a motion determined on the ball of radius R, include the exterior of
the ball of radius 3R in the prescription. The resulting Lipschitz
budget for the displacement does not increase if there is a fixed
point inside the prescribed set. The same holds for an O(H²) residual
with O(H) secants when H is small.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter FixedFlowHeight
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {R : ℝ}

def Exterior (R : ℝ) (W : E d ≃ₜ E d) : Prop := ∀ x, R ≤ ‖x‖ → W x = x

theorem Exterior.comp {V W : E d ≃ₜ E d} (hV : Exterior R V) (hW : Exterior R W) :
    Exterior R (V.trans W) := by
  intro x hx
  change W (V x) = x
  rw [hV x hx,hW x hx]

theorem Exterior.inv {W : E d ≃ₜ E d} (h : Exterior R W) : Exterior R W.symm := by
  intro x hx
  exact W.symm_apply_eq.mpr (h x hx).symm

structure Envelope (P : FixedFlowHeight Ω) (R : ℝ) : Prop where
  unit : 1 ≤ R
  bounds : ∀ u : E d → ℝ, (∀ p ∈ frontier (P.proxy : Set (E d)), u p ≤ P.R) →
    ∀ x ∈ P.subgraph u, ‖x‖ ≤ R

theorem envelope_exists (P : FixedFlowHeight Ω) : ∃ R : ℝ, Envelope P R := by
  have hf : IsCompact (frontier (P.proxy : Set (E d))) :=
    P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi := (hf.prod (isCompact_Icc (a := -P.a) (b := P.R))).image_of_continuousOn
    (P.smooth.continuousOn.mono P.smoothNeighborhood_contains)
  obtain ⟨B,_,hB⟩ := (P.coreCompact.union hi).isBounded.exists_pos_norm_le
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro u hu x hx
  refine (hB x ?_).trans (le_max_right _ _)
  rcases hx with hx | ⟨z,⟨hp,ha,hz⟩,rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨z,⟨hp,ha.le,hz.le.trans (hu z.1 hp)⟩,rfl⟩

theorem Envelope.domain (h : Envelope P R) : ∀ x ∈ (Ω : Set (E d)), ‖x‖ ≤ R := by
  rw [P.domain_eq]
  exact h.bounds P.height (fun p hp => (P.heightRange p hp).2.trans P.upper_R.le)

theorem Envelope.wider (h : Envelope P R) : Envelope (QualitativeFlow.wider P) R :=
  ⟨h.unit,h.bounds⟩

theorem prescribe {S : Set (E d)} {F : E d → E d} {A L : ℝ} (hr : 0 < R)
    (hs : ∀ x ∈ S, ‖x‖ ≤ R) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (hv : ∀ x ∈ S, dist (F x) x ≤ A)
    (hd : ∀ x ∈ S, dist (F x) x ≤ L * (2*R))
    (hk : ∀ x ∈ S, ∀ y ∈ S, dist (F x-x) (F y-y) ≤ L*dist x y) :
    ∃ Y : E d → E d, EqOn Y F S ∧ (∀ x, 3*R ≤ ‖x‖ → Y x = x) ∧
      (∀ x ∈ S ∪ {x | 3*R ≤ ‖x‖}, dist (Y x) x ≤ A) ∧
      (∀ x ∈ S ∪ {x | 3*R ≤ ‖x‖}, ∀ y ∈ S ∪ {x | 3*R ≤ ‖x‖},
        dist (Y x-x) (Y y-y) ≤ L*dist x y) := by
  let Y := fun x => if x ∈ S then F x else x
  have hin : EqOn Y F S := fun _ hx => if_pos hx
  have hout (x : E d) (hx : 3*R ≤ ‖x‖) : Y x = x :=
    if_neg (fun h => by linarith only [hx,hs x h,hr])
  have cross (x) (hx : x ∈ S) (y : E d) (hy : 3*R ≤ ‖y‖) :
      dist (Y x-x) (Y y-y) ≤ L*dist x y := by
    rw [hin hx,hout y hy,sub_self,dist_zero_right,← dist_eq_norm]
    apply (hd x hx).trans
    apply mul_le_mul_of_nonneg_left _ hl
    have ht := dist_triangle y x (0:E d)
    rw [dist_zero_right,dist_zero_right,dist_comm y] at ht
    linarith only [hy,hs x hx,ht]
  refine ⟨Y,hin,hout,?_,?_⟩
  · rintro x (hx | hx)
    · rw [hin hx]
      exact hv x hx
    · rw [hout x hx,dist_self]
      exact ha
  · rintro x (hx | hx) y (hy | hy)
    · rw [hin hx,hin hy]
      exact hk x hx y hy
    · exact cross x hx y hy
    · rw [dist_comm,dist_comm x]
      exact cross y hy x hx
    · rw [hout x hx,hout y hy,sub_self,sub_self,dist_self]
      exact mul_nonneg hl dist_nonneg

theorem prescribed_anchor {S : Set (E d)} {F : E d → E d} {L : ℝ}
    (hs : ∀ x ∈ S, ‖x‖ ≤ R) (hl : 0 ≤ L)
    (hk : ∀ x ∈ S, ∀ y ∈ S, dist (F x-x) (F y-y) ≤ L*dist x y)
    {z : E d} (hz : z ∈ S) (hf : F z = z) :
    ∀ x ∈ S, dist (F x) x ≤ L * (2*R) := by
  intro x hx
  have h := hk x hx z hz
  rw [hf,sub_self,dist_zero_right,← dist_eq_norm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hl
  have ht := dist_triangle x 0 z
  rw [dist_zero_right,dist_zero_left] at ht
  linarith only [ht,hs x hx,hs z hz]

end RitzPk.Completion.Public.QualitativeFlow
