import RitzPk.Completion.Geometry.SuppliedFamilyPreparation
import RitzPk.Completion.Geometry.FixedHostReplacementMesh
import RitzPk.Completion.Geometry.HostOpenGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open FixedGrid
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem original_cell_closure_interior_image (M : MappedMesh Ω) (i : Fin M.n) :
    closure ((M.T i).forward '' interior (M.T i).refCell)=(M.T i).cell := by
  have hc : closure (interior (M.T i).refCell)=(M.T i).refCell :=
    FixedHost.referenceOpen_closure M i
  calc
    _=(M.T i).forward '' closure (interior (M.T i).refCell) :=
      (Host.image_closure (M.T i) hc.subset).symm
    _=(M.T i).forward '' (M.T i).refCell := by rw [hc]
    _=(M.T i).cell := FixedChart.forward_image M i

/-- A genuine original reference-interior point whose physical image is
in the requested open set. No point is selected from an assumed host. -/
theorem original_referenceInterior_meets_open (M : MappedMesh Ω)
    (W : Set (E d)) (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W⊆(Ω:Set (E d))) :
    ∃ (i : Fin M.n) (y : E d), y∈interior (M.T i).refCell ∧
      (M.T i).forward y∈W := by
  obtain ⟨x,hx⟩ := hne
  have hxcover : x∈closure (Ω:Set (E d)) := subset_closure (hsub hx)
  rw [M.cover] at hxcover
  obtain ⟨i,hxi⟩ := mem_iUnion.mp hxcover
  have hcl : x∈closure ((M.T i).forward '' interior (M.T i).refCell) := by
    rw [original_cell_closure_interior_image]
    exact hxi
  obtain ⟨z,hzW,y,hy,hyz⟩ := mem_closure_iff.1 hcl W hW hx
  exact ⟨i,y,hy,hyz.symm ▸ hzW⟩

/-- At all later resolutions, one actual raw top cell lies in a fixed
reference-interior neighborhood and its whole physical image lies in W.
The raw and normalized preparations have exactly these same images. -/
theorem dyadic_interior_carriers (hd : 0<d) (R : FixedRealization Ω)
    (W : Set (E d)) (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W⊆(Ω:Set (E d))) :
    ∃ j₀ : ℕ, ∀ j≥j₀,
      ∃ a : Index R.mesh (2^j) (pow_pos (by norm_num : (0:ℕ)<2) j),
        carrier R.mesh (2^j) (pow_pos (by norm_num : (0:ℕ)<2) j) a
            ⊆interior (R.mesh.T a.1).refCell ∧
        (cell R.mesh (2^j) (pow_pos (by norm_num : (0:ℕ)<2) j) a).cell⊆W := by
  obtain ⟨i,y,hy,hyW⟩ := original_referenceInterior_meets_open R.mesh W hW hne hsub
  let U : Set (E d) := interior (R.mesh.T i).refCell ∩ (R.mesh.T i).forward ⁻¹' W
  have hU : IsOpen U :=
    ((R.mesh.T i).forwardCont.mono interior_subset).isOpen_inter_preimage
      isOpen_interior hW
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hU y ⟨hy,hyW⟩
  obtain ⟨a,b,κ,ha,hb,hκ,hbounds⟩ := reference_bounds hd R.mesh
  have hpow : Tendsto (fun j : ℕ => (2:ℝ)⁻¹^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hlim : Tendsto (fun j : ℕ => b*(2:ℝ)⁻¹^j) atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul b
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨j₀,?_⟩
  intro j hj
  let hN : 0<(2^j:ℕ) := pow_pos (by norm_num : (0:ℕ)<2) j
  have hyref : y∈(R.mesh.T i).refCell := interior_subset hy
  rw [← referenceCover R.mesh i (2^j) hN] at hyref
  obtain ⟨s,hys⟩ := mem_iUnion.mp hyref
  let v : Index R.mesh (2^j) hN := ⟨i,s⟩
  have hsmall : diam (carrier R.mesh (2^j) hN v)<ε :=
    ((hbounds (2^j) hN v).2.2.1).trans_lt (by
      simpa only [Nat.cast_pow,Nat.cast_ofNat,inv_pow] using hj₀ j hj)
  have hinside : carrier R.mesh (2^j) hN v⊆U := by
    intro z hz
    apply hball
    exact (dist_le_diam_of_mem (carrier_compact R.mesh (2^j) hN v).isBounded
      hz hys).trans_lt hsmall
  refine ⟨v,fun z hz => (hinside hz).1,?_⟩
  rintro z ⟨x,hx,rfl⟩
  exact (hinside hx).2

/-- Affine reference reparametrization preserves an already proved
two-sided interior identity. Its physical cell is literally unchanged. -/
theorem reparametrize_interior_image (T : MappedCell d) (A : E d≃ᵃ[ℝ]E d)
    (h : T.forward '' interior T.refCell=interior T.cell) :
    (Host.reparametrizeCell T A).forward ''
        interior (Host.reparametrizeCell T A).refCell=
      interior (Host.reparametrizeCell T A).cell := by
  have href : A '' (Host.reparametrizeCell T A).refCell=T.refCell := by
    change A '' (A.symm '' T.refCell)=T.refCell
    rw [image_image]
    simp only [AffineEquiv.apply_symm_apply,image_id']
  have hi : A '' interior (Host.reparametrizeCell T A).refCell=interior T.refCell := by
    exact (A.toHomeomorphOfFiniteDimensional.image_interior _).trans (congrArg interior href)
  calc
    _=T.forward '' (A '' interior (Host.reparametrizeCell T A).refCell) := by
      rw [image_image] <;> rfl
    _=T.forward '' interior T.refCell := by rw [hi]
    _=interior (Host.reparametrizeCell T A).cell := h

/-- The exact prepared mesh has a whole cell in W at every later level,
with both interior-map directions and its fixed canonical reference.
The cell index may vary with the level; the meshes themselves do not. -/
theorem dyadic_interior_host_exists (hd : 0<d) (R : FixedRealization Ω)
    (W : Set (E d)) (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W⊆(Ω:Set (E d))) :
    ∃ j₀ : ℕ, ∀ j≥j₀, ∃ host : Fin (dyadicMesh R j).n,
      ((dyadicMesh R j).T host).cell⊆W ∧
      ((dyadicMesh R j).T host).refCell=affineBasisHull (canonicalBasis d) ∧
      ((dyadicMesh R j).T host).forward ''
          interior ((dyadicMesh R j).T host).refCell=
        interior ((dyadicMesh R j).T host).cell := by
  obtain ⟨j₀,hj₀⟩ := dyadic_interior_carriers hd R W hW hne hsub
  refine ⟨j₀,?_⟩
  intro j hj
  obtain ⟨a,hinside,hWcell⟩ := hj₀ j hj
  let hN : 0<(2^j:ℕ) := pow_pos (by norm_num : (0:ℕ)<2) j
  let host : Fin (dyadicMesh R j).n := enumeration R.mesh (2^j) hN a
  have he : (dyadicMesh R j).T host=normalCell R.mesh (2^j) hN a := by
    dsimp only [host,dyadicMesh,normalMesh]
    rw [Equiv.symm_apply_apply]
  refine ⟨host,?_,?_,?_⟩
  · rw [he]
    exact hWcell
  · rw [he]
    exact normalCell_reference R.mesh (2^j) hN a
  · rw [he]
    apply reparametrize_interior_image
    exact FixedChart.image_interior_of_inside R.mesh R.faceToFace R.boundaryFitted
      a.1 hinside

theorem cell_regular_of_interior_image (M : MappedMesh Ω) (i : Fin M.n)
    (h : (M.T i).forward '' interior (M.T i).refCell=interior (M.T i).cell) :
    closure (interior (M.T i).cell)=(M.T i).cell := by
  rw [← h]
  exact original_cell_closure_interior_image M i

end RitzPk.Completion.Geometry.SuppliedFamily
