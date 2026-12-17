import RitzPk.MovingSibling
import RitzPk.MovingFilling

/-!
# A uniform supply of affine physical copies on moving siblings

Choose one family of collar bounds before inserting anything. A previous
bank is used only for the common geometric budget of the raw recursion.
The physical certificate is always constructed from the new copy.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric
open Geometry Geometry.PersistentFixed Geometry.PersistentReference
open scoped Classical

variable {d k n : ℕ}

def reduceBank {D : TopologicalSpace.Opens (E d)} {V : FixedRealization D}
    {I : Grid.InitialReservoir V} (B : SiblingBank I k) {a r κ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hκ : 0 < κ) : SiblingBank I k where
  a := min B.a a
  rho := min B.rho r
  energy := B.energy
  normBase := B.normBase
  signal := B.signal
  gamma := B.gamma
  reaction := B.reaction
  kappaRef := max B.kappaRef κ
  a_pos := lt_min B.a_pos ha
  rho_pos := lt_min B.rho_pos hr
  rho_lt_one := lt_of_le_of_lt (min_le_left _ _) B.rho_lt_one
  energy_pos := B.energy_pos
  normBase_gt_one := B.normBase_gt_one
  signal_pos := B.signal_pos
  gamma_gt_one := B.gamma_gt_one
  reaction_pos := B.reaction_pos
  kappaRef_pos := hκ.trans_le (le_max_right _ _)
  insert := by
    intro p X g hg j
    obtain ⟨H⟩ := B.insert p X g hg j
    refine ⟨⟨H.filling,H.boundary,?_,?_,H.certificate,H.positive,H.energySquared⟩⟩
    · apply le_trans _ H.minimumReference
      exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (dyadic_pos _).le)
        (pow_le_pow_left₀ (le_min B.rho_pos.le hr.le) (min_le_left _ _) _)
        (pow_nonneg (le_min B.rho_pos.le hr.le) _) (mul_pos B.a_pos (dyadic_pos _)).le
    · exact fun s => ⟨(H.shapeReference s).1,(H.shapeReference s).2.trans (le_max_left _ _)⟩

variable {Ω : TopologicalSpace.Opens (E (n+1))}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R}

structure Supply (B : SiblingBank I k) (K : S.CanonicalInputs hk) where
  (lower upper : ℝ)
  lo : 0 < lower
  hi : 0 < upper
  fill : ∀ p (X : ReservoirState I p) g (hg : 0 < g) (V : FixedRealization Ω)
    (i : Fin V.mesh.n), (V.mesh.T i).refCell = ((X.fine g).mesh.T (X.host g hg)).refCell →
    (∀ t, ClosedCellBiLipschitz (V.mesh.T t) (bound R)) → V.mesh.WholeMapAffine i →
    ∀ j, ∃ (N : BoundaryFittedMesh (FixedHost.referenceOpen V.mesh i))
      (P : Copy K j (FixedHost.mesh V i N)),
      simplexBoundaryComplex (FixedChart.referenceBasis V.mesh i) ≤ N.complex ∧
      B.a * dyadic (p+g) * B.rho^j ≤ N.minDiameter ∧ N.ShapeBound B.kappaRef ∧
      P.body ⊆ (V.mesh.T i).cell ∧
      dyadic (p+g) * lower ≤ P.radius ∧ P.radius ≤ dyadic (p+g) * upper

set_option maxHeartbeats 2700000 in
theorem supply_exists (hd : 2 ≤ n+1) (I : Grid.InitialReservoir R) (K : S.CanonicalInputs hk) :
    ∃ B : SiblingBank I k, Nonempty (Supply B K) := by
  obtain ⟨B₀⟩ := siblingBank_of_seed I S hd hk
  obtain ⟨l,u,C,hl,hu,hC,hsize⟩ := sibling_measurements (by omega) I
  obtain ⟨c,ρ,hρ,a,b,κ,N,_,ha,_,hκ,hfill⟩ := S.availableHostFillings hk K C hC
  let w := (1/bound R) * (a*l) * K.ratio^(2*(K.intercept+K.slope))
  let r := K.ratio^(2*K.slope)
  have hw : 0 < w := mul_pos (mul_pos (one_div_pos.mpr (bound_pos R)) (mul_pos ha hl))
    (pow_pos K.ratio_pos _)
  have hr : 0 < r := pow_pos K.ratio_pos _
  have hc : 0 < (bound R)^2*κ := mul_pos (sq_pos_of_pos (bound_pos R)) hκ
  let B := reduceBank B₀ hw hr hc
  refine ⟨B,⟨⟨l*ρ,u*ρ,mul_pos hl hρ,mul_pos hu hρ,?_⟩⟩⟩
  intro p X g hg V i he hm haff j
  obtain ⟨hs,hL,hU⟩ := hsize p X g hg V i he hm
  have hD : 0 < diam (V.mesh.T i).cell := (mul_pos (dyadic_pos (p+g)) hl).trans_le hL
  obtain ⟨F⟩ := hfill V.mesh i haff hs hD
  have ht := Back.estimates haff (hm i) _ (F.mesh_shape (j+1))
  refine ⟨Back.mesh haff (F.mesh (j+1)),returnedCopy F j,returned_boundary F j,?_,?_,
    returned_body F j,?_,?_⟩
  · apply le_trans _ ht.1
    have hB : B.a ≤ w := min_le_right _ _
    have hR : B.rho ≤ r := min_le_right _ _
    calc
      _ ≤ w * dyadic (p+g) * r^j :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB (dyadic_pos _).le)
          (pow_le_pow_left₀ B.rho_pos.le hR _) (pow_nonneg B.rho_pos.le _)
          (mul_pos hw (dyadic_pos _)).le
      _ = (1/bound R) * (a * (dyadic (p+g)*l) *
            K.ratio^(2*(K.intercept+K.slope*(j+1)))) := by
        rw [show 2*(K.intercept+K.slope*(j+1)) =
          2*(K.intercept+K.slope)+(2*K.slope)*j by ring,
          pow_add,pow_mul K.ratio (2*K.slope) j]
        unfold w r
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL ha.le)
          (pow_nonneg K.ratio_pos.le _)).trans (F.mesh_minimum_lower _))
        (one_div_pos.mpr (bound_pos R)).le
  · exact fun s => ⟨(ht.2 s).1,(ht.2 s).2.trans (le_max_right _ _)⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL hρ.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hU hρ.le

end RitzPk.Completion.Public.RegularPhysical.Moving
