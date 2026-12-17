import RitzPk.IntrinsicCellBounds

/-!
# Perturbation and volume estimates for arbitrary whole components
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem chosen_piece (M : MappedMesh Ω) (g : E d → ℝ) {x : E d}
    (hx : x ∈ ⋃ i, (M.T i).cell) :
    ∃ i, x ∈ (M.T i).cell ∧ interpolant M g x = piece M g i x := by
  have hi := mem_iUnion.mp hx
  exact ⟨hi.choose,hi.choose_spec,by rw [interpolant,dif_pos hi]⟩

theorem bad_gradient (R : Frame Ω) (f : E d → ℝ) (a : BadCell R.mesh) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T a.val).cell,
      gradient (interpolant R.mesh (ExceptionalClusterNodal.assigned R.mesh f)) x=0 :=
  gradient_zero R _ a.val (f (point R.mesh a))
    (ExceptionalClusterNodal.assigned_bad_vertex R.mesh f a)

open ExceptionalClusterNodal
variable {N : ℕ}

theorem clustered_value_error_le (R : Frame Ω) (f : E d → ℝ)
    {B : ℝ≥0} (hf : LipschitzWith B f) {H : ℝ} (hH : 0≤H)
    (hdiam : ∀ i, diam (R.mesh.T i).cell≤H)
    (K U : Set (E d)) (hKΩ : K⊆(Ω : Set (E d))) (hfK : tsupport f⊆K)
    (hfU : tsupport f⊆U)
    (hcard : ∀ a : BadCell R.mesh, ((R.mesh.T a.val).cell∩U).Nonempty →
      (exceptionalCluster R.mesh a).card≤N)
    (hstar : ∀ (i : Fin R.mesh.n) (v : Fin (d+1)),
      assigned R.mesh f (physicalVertex R.mesh i v)≠0 → (R.mesh.T i).cell⊆K) :
    ∀ x, ENNReal.ofReal (‖CompatibleNodal.interpolant R.mesh (assigned R.mesh f) x-f x‖^2) ≤
      K.indicator (fun _ => ENNReal.ofReal (((B : ℝ)*((N : ℝ)+1)*H)^2)) x := by
  intro x
  by_cases hxK : x∈K
  · rw [Set.indicator_of_mem hxK]
    have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hxi,hp⟩ := chosen_piece R.mesh (assigned R.mesh f) hxClosure
    have hdata (v : Fin (d+1)) := assigned_value_error R.mesh f hf hH hdiam U hfU hcard
      (physicalVertex R.mesh i v)
    have hnorm : ‖CompatibleNodal.interpolant R.mesh (assigned R.mesh f) x-f x‖≤
        (B : ℝ)*((N : ℝ)+1)*H := by
      rw [hp]
      calc
        _ ≤ ‖CompatibleNodal.piece R.mesh (assigned R.mesh f) i x-
            CompatibleNodal.piece R.mesh f i x‖+‖CompatibleNodal.piece R.mesh f i x-f x‖ :=
          by simpa only [sub_add_sub_cancel] using (norm_add_le
            (CompatibleNodal.piece R.mesh (assigned R.mesh f) i x-CompatibleNodal.piece R.mesh f i x)
            (CompatibleNodal.piece R.mesh f i x-f x))
        _ ≤ (B : ℝ)*(N : ℝ)*H+(B : ℝ)*H := add_le_add
          (piece_value_perturbation R.mesh i f (assigned R.mesh f) hdata hxi)
          ((piece_value_error R.mesh i hf hxi).trans
            (mul_le_mul_of_nonneg_left (hdiam i) B.coe_nonneg))
        _ = _ := by ring
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)
  · have hI := IntrinsicApproximation.interpolant_zero_outside R (assigned R.mesh f) K hstar hxK
    have hf₀ := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [hI,hf₀,Pi.zero_apply,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

theorem clustered_gradient_error_le (R : Frame Ω) (f : E d → ℝ)
    {B C Γ : ℝ≥0} (hf : LipschitzWith B f) (hfD : Differentiable ℝ f)
    (hC : LipschitzWith C (fderiv ℝ f)) (hshape : R.mesh.ShapeBound Γ)
    (S : Set (E d)) (hS : IsCompact S) {r δ H Q : ℝ}
    (hr : 0≤r) (hH : 0≤H) (hQ : 1≤Q) (hsmall : r+((N : ℝ)+1)*H≤δ)
    (hdiam : ∀ i, diam (R.mesh.T i).cell≤H)
    (hcard : ∀ a : BadCell R.mesh, ((R.mesh.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster R.mesh a).card≤N)
    (hneighbor : ∀ i t, ((R.mesh.T i).cell∩cthickening δ S).Nonempty →
      VertexNeighbors R.mesh i t → diam (R.mesh.T t).cell≤Q*diam (R.mesh.T i).cell)
    (hK : IsCompact (cthickening r S)) (hKΩ : cthickening r S⊆(Ω : Set (E d)))
    (hfK : tsupport f⊆cthickening r S)
    (hstar : ∀ (i : Fin R.mesh.n) (v : Fin (d+1)),
      assigned R.mesh f (physicalVertex R.mesh i v)≠0 → (R.mesh.T i).cell⊆cthickening r S) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh (assigned R.mesh f)) x-
        gradient f x‖^2) ≤
      (cthickening r S).indicator (fun _ => ENNReal.ofReal
        ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)) x+
      (influenceRegion R.mesh (cthickening δ S)).indicator
        (fun _ => ENNReal.ofReal ((gradientBound d N Γ B Q)^2)) x := by
  let g := assigned R.mesh f
  let D : ℝ := (B : ℝ)*(N : ℝ)*Q^(N+1)
  have hQ0 : 0≤Q := (by norm_num : (0 : ℝ)≤1).trans hQ
  have hD : 0≤D := by dsimp only [D]; positivity
  have hbound0 : 0≤gradientBound d N Γ B Q := gradientBound_nonneg Γ.coe_nonneg B.coe_nonneg hQ0
  have hperturb : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈cthickening r S → R.mesh.WholeMapAffine i →
      ‖gradient (CompatibleNodal.interpolant R.mesh g) x-
        gradient (CompatibleNodal.interpolant R.mesh f) x‖≤((d+1 : ℕ) : ℝ)*(Γ : ℝ)*D := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · by_cases hmeet : ((R.mesh.T i).cell∩cthickening r S).Nonempty
      · have hdata := assigned_local_nodal_change R.mesh f hf S hS hr hH hQ hsmall
          hdiam hcard hneighbor i hmeet
        exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
          (IntrinsicApproximation.ae_affine_gradient_perturbation R i ha hshape f g hD hdata)).mono (fun _ hx hi _ _ => hx hi)
      · exact Eventually.of_forall (fun x hi hx _ => (hmeet ⟨x,hi,hx⟩).elim)
    · exact Eventually.of_forall (fun _ _ _ h => (ha h).elim)
  have hgood : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
      ‖gradient (CompatibleNodal.interpolant R.mesh f) x‖≤((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(B : ℝ) := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (ae_affine_gradient_norm R i ha hshape hf)).mono (fun _ hx hi _ => hx hi)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have htaylor : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
      ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖≤
        ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (affine_error R i ha hshape hfD hC (hdiam i))).mono (fun _ hx hi _ => hx hi)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have hzero : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → ¬ R.mesh.WholeMapAffine i →
      gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact Eventually.of_forall (fun _ _ h => (h ha).elim)
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (bad_gradient R f ⟨i,ha⟩)).mono (fun _ hx hi _ => hx hi)
  have hinterior : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈interior (R.mesh.T i).cell := fun i =>
    (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp (IntrinsicApproximation.ae_cell_interior R i)
  have hfgrad (x : E d) : ‖gradient f x‖≤(B : ℝ) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitz ℝ hf
  filter_upwards [ae_all_iff.mpr hperturb,ae_all_iff.mpr hgood,ae_all_iff.mpr htaylor,
    ae_all_iff.mpr hzero,ae_all_iff.mpr hinterior] with x hxp hxg hxt hxz hxi
  by_cases hxK : x∈cthickening r S
  · have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    by_cases ha : R.mesh.WholeMapAffine i
    · by_cases hxU : x∈influenceRegion R.mesh (cthickening δ S)
      · have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖≤
            gradientBound d N Γ B Q := by
          calc
            _ ≤ ‖gradient (CompatibleNodal.interpolant R.mesh g) x-
                gradient (CompatibleNodal.interpolant R.mesh f) x‖+
                ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖ :=
              by simpa only [sub_add_sub_cancel] using (norm_add_le
                (gradient (CompatibleNodal.interpolant R.mesh g) x-
                  gradient (CompatibleNodal.interpolant R.mesh f) x)
                (gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x))
            _ ≤ ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*D+
                (((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(B : ℝ)+(B : ℝ)) :=
              add_le_add (hxp i hi hxK ha) ((norm_sub_le _ _).trans
                (add_le_add (hxg i hi ha) (hfgrad x)))
            _ = _ := by simp only [gradientBound,D]; ring
        rw [Set.indicator_of_mem hxU]
        exact (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hbound0).mpr hnorm)).trans (le_add_of_nonneg_left bot_le)
      · have hnodes := assigned_nodes_eq_of_outside_influence R.mesh f S hS hr hH hsmall
          hdiam hcard i hi hxK hxU
        have hloc : CompatibleNodal.interpolant R.mesh g =ᶠ[𝓝 x]
            CompatibleNodal.interpolant R.mesh f :=
          interior_nodes R i g f hnodes (hxi i hi)
        have he : gradient (CompatibleNodal.interpolant R.mesh g) x=
            gradient (CompatibleNodal.interpolant R.mesh f) x := by
          simp only [gradient,hloc.fderiv_eq]
        rw [Set.indicator_of_mem hxK]
        apply (show ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh g) x-
          gradient f x‖^2)≤ENNReal.ofReal
            ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2) from ?_).trans
              (le_add_of_nonneg_right bot_le)
        rw [he]
        exact ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hxt i hi ha))
    · have hxU := bad_cell_subset_influence_of_inner_meeting R.mesh S hS hr hH hsmall
        hdiam hcard ⟨i,ha⟩ ⟨x,hi,hxK⟩ hi
      have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖≤
          gradientBound d N Γ B Q := by
        rw [hxz i hi ha,zero_sub,norm_neg]
        exact (hfgrad x).trans (by
          dsimp only [gradientBound]
          exact le_add_of_nonneg_left (by positivity))
      rw [Set.indicator_of_mem hxU]
      exact (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hbound0).mpr hnorm)).trans (le_add_of_nonneg_left bot_le)
  · have hs := IntrinsicApproximation.interpolant_tsupport_subset R g (cthickening r S) hstar hK.isClosed
    have hI₀ : gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hs h)),map_zero]
    have hf₀ : gradient f x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h)),map_zero]
    dsimp only [g] at hI₀
    simp only [hI₀,hf₀,sub_self,norm_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero]
    exact bot_le

end RitzPk.Completion.IntrinsicApproximation
