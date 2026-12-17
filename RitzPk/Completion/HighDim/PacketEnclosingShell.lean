import RitzPk.Completion.HighDim.PacketPreparedShear
import RitzMain.Geometry.PolytopeDoubleBuffer
import RitzMain.Geometry.CenteredSimplexBoundary
import RitzMain.Geometry.InterpolationScaling

/-!
# A protected enclosing-simplex shell for the actual common collar

The outer interface selected with the common root mesh is preserved
literally.  An enclosing simplex is chosen around four times that fixed
convex interface body; the verified prescribed double-buffer constructor
fills the intervening shell.  Canonical compression is identically the
identity on the shell, because its complete moving box lies strictly
inside the existing inner-collar envelope.  This shell introduces no new
frame/network subdivision and no dependence on positive h.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.HighDim
open scoped Classical Pointwise

variable {n M : ℕ}

/-- The preserved enclosing-simplex proof in the packet product space.
Only its finite-dimensional affine geometry is used here, not its norm
as a substitute for physical Euclidean energy. -/
theorem exists_packet_simplex_enclosing_bounded
    (S : Set (Ambient n)) (hS : Bornology.IsBounded S) :
    ∃ b : AffineBasis (Fin (n+3)) ℝ (Ambient n),
      S ⊆ interior (convexHull ℝ (range b)) := by
  obtain ⟨b₀⟩ : Nonempty (AffineBasis (Fin ((n+2)+1)) ℝ (Ambient n)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional
      (by simp [Ambient,Z,Module.finrank_prod,Module.finrank_pi])
  let c := centeredMacroBasis b₀
  have h0 : (0 : Ambient n) ∈ interior (convexHull ℝ (range c)) :=
    zero_mem_interior_centeredMacroBasis b₀
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : Ambient n)).mp hS
  let L := (|R|+1)/r
  have hL : 0 < L := by dsimp [L]; positivity
  let b := scaledTranslatedBasis c (0 : Ambient n) L hL
  have hrange : range b=L • range c := by
    ext x
    simp only [mem_range,b,scaledTranslatedBasis_apply,zero_add,mem_smul_set]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨c i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
  refine ⟨b,?_⟩
  intro x hx
  rw [hrange,convexHull_smul,interior_smul₀ hL.ne']
  refine ⟨L⁻¹ • x,hball ?_,smul_inv_smul₀ hL.ne' x⟩
  have hxR : ‖x‖ < R := by simpa only [mem_ball,dist_zero_right] using hR hx
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),
    inv_mul_eq_div,div_lt_iff₀ hL]
  have hLR : r*L=|R|+1 := by dsimp [L]; rw [mul_div_cancel₀ _ hr.ne']
  linarith [le_abs_self R]

/-- The entire moving support has strict clearance from the outer
interface.  The taper radius is fixed at one before the mesh is chosen. -/
theorem movingBox_inside_innerCollarOuter (hp : 0 < n) (hlarge : 100*100^n < M) :
    movingBox n M (routingSlabWidth M) 1 ⊆ interior (innerCollarOuter n M) := by
  intro x hx
  rw [innerCollarOuter,interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨(1/2 : ℝ) • x,?_,by norm_num [smul_smul]⟩
  rw [outerClosedBox_interior]
  constructor
  · intro j
    have hj := hx.1 j
    have hA := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hp hlarge).2.2 j
    change 4 ≤ parentWidth n M j at hA
    change |x.1 j| ≤ parentWidth n M j+1 at hj
    change |(1/2 : ℝ)*x.1 j| < parentWidth n M j
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith
  · have hs : |x.2| ≤ 2*routingSlabWidth M :=
      abs_le.mpr ⟨by rw [← neg_mul]; exact hx.2.1,hx.2.2⟩
    have ht := (scale_small_of_large hp hlarge).2.1
    have hw := (routingSlabWidth_bounds hp hlarge).2
    change |(1/2 : ℝ)*x.2| < 2
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith

/-- Identity on the entire closed exterior of the existing interface,
not only on the vertices of the later outer shell. -/
theorem packetPhysicalCompression_fixed_outside_inner
    (hp : 0 < n) (hlarge : 100*100^n < M)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) {x : E (n+2)}
    (hx : splitCoord n x ∉ interior (innerCollarOuter n M)) :
    packetPhysicalCompression hp hlarge (routingSlabWidth M) 1 h
      (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh' x=x := by
  have hout : splitCoord n x ∉ movingBox n M (routingSlabWidth M) 1 :=
    fun hm => hx (movingBox_inside_innerCollarOuter hp hlarge hm)
  change joinCoord n (ambientCompression hp hlarge (routingSlabWidth M) 1 h
    (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh' (splitCoord n x))=x
  rw [ambientCompression_fixed_outside hp hlarge (routingSlabWidth M) 1 h
    (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh' _ hout,join_split]

/-- Outer-only construction data.  The complete existing interface mesh
is an input because it was selected jointly with the root/child source;
the shell, enclosing simplex and all compatibility are constructed. -/
structure PacketEnclosingShell (hp : 0 < n) (hlarge : 100*100^n < M)
    (O : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) where
  basis : AffineBasis (Fin (n+3)) ℝ (Ambient n)
  originInterior : (0 : Ambient n) ∈ interior (convexHull ℝ (range basis))
  innerInside : innerCollarOuter n M ⊆ interior (convexHull ℝ (range basis))
  shell : _root_.Geometry.SimplicialComplex ℝ (Ambient n)
  finite : shell.faces.Finite
  space : shell.space=convexHull ℝ (range basis) \ interior (innerCollarOuter n M)
  innerRestriction : restrictComplex shell (frontier (innerCollarOuter n M))=O
  outerRestriction : restrictComplex shell (frontier (convexHull ℝ (range basis)))=
    simplexBoundaryComplex basis
  inner_le : O ≤ shell
  outer_le : simplexBoundaryComplex basis ≤ shell

theorem packetEnclosingShell_exists (hp : 0 < n) (hlarge : 100*100^n < M)
    (O : _root_.Geometry.SimplicialComplex ℝ (Ambient n))
    (hO : O.space=frontier (innerCollarOuter n M)) (hOfin : O.faces.Finite)
    (hOsub : ∀ s ∈ O.faces, ∃ G ∈ properSupportingFaces (innerCollarOuter n M),
      convexHull ℝ (s : Set (Ambient n)) ⊆ G) :
    Nonempty (PacketEnclosingShell hp hlarge O) := by
  obtain ⟨W,hW⟩ := innerCollarOuter_finite_vertex_hull hp hlarge
  obtain ⟨b,hb⟩ := exists_packet_simplex_enclosing_bounded
    (convexHull ℝ (scaledPolytopeVertices 4 W : Set (Ambient n)))
    ((scaledPolytopeVertices 4 W).finite_toSet.isCompact_convexHull ℝ).isBounded
  rw [convexHull_scaledPolytopeVertices,hW] at hb
  have h0P := innerCollarOuter_zero_mem_interior hp hlarge
  have h0b : (0 : Ambient n) ∈ interior (convexHull ℝ (range b)) :=
    hb ⟨0,interior_subset h0P,smul_zero _⟩
  have hP4 : innerCollarOuter n M ⊆ (4 : ℝ) • innerCollarOuter n M := by
    intro x hx
    have hquarter : (1/4 : ℝ) • x ∈ innerCollarOuter n M := by
      have hv := (innerCollarOuter_convex hp hlarge) (interior_subset h0P) hx
        (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
      simpa only [smul_zero,zero_add] using hv
    exact ⟨(1/4 : ℝ) • x,hquarter,by norm_num [smul_smul]⟩
  have hfit : (2 : ℝ) • convexHull ℝ (W : Set (Ambient n)) ⊆
      interior ((1/2 : ℝ) • convexHull ℝ (basisCellVertices b : Set (Ambient n))) := by
    rw [hW,coe_basisCellVertices,interior_smul₀ (by norm_num : (1/2 : ℝ) ≠ 0)]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(4 : ℝ) • x,hb ⟨x,hx,rfl⟩,by norm_num [smul_smul]⟩
  obtain ⟨C,hC,hCfin,hCi,hCo,hOi,hBo,_hvi,_hvo⟩ :=
    exists_polytope_double_buffer W (basisCellVertices b)
      (by simpa only [hW] using h0P) (by simpa only [coe_basisCellVertices] using h0b)
      hfit O (simplexBoundaryComplex b)
      (by simpa only [hW] using hO)
      (by simpa only [coe_basisCellVertices] using simplexBoundaryComplex_space b)
      hOfin (simplexBoundaryComplex_finite_faces b)
      (by
        intro s hs
        obtain ⟨G,hG,hsG⟩ := hOsub s hs
        exact ⟨G,by simpa only [hW] using hG,(subset_convexHull ℝ _).trans hsG⟩)
      (by
        intro s hs
        simpa only [coe_basisCellVertices] using simplexBoundaryComplex_faces_subordinate b hs)
  refine ⟨{
    basis := b, originInterior := h0b, innerInside := hP4.trans hb
    shell := C, finite := hCfin, space := ?_, innerRestriction := ?_, outerRestriction := ?_
    inner_le := hOi, outer_le := hBo }⟩
  · simpa only [hW,coe_basisCellVertices] using hC
  · simpa only [hW] using hCi
  · simpa only [coe_basisCellVertices] using hCo

namespace PacketEnclosingShell
variable {hp : 0 < n} {hlarge : 100*100^n < M}
  {O : _root_.Geometry.SimplicialComplex ℝ (Ambient n)}
  (S : PacketEnclosingShell hp hlarge O)

/-- Every complete shell face is fixed by every admissible compression. -/
theorem compression_faceAffine (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex S.shell)
      (packetPhysicalCompression hp hlarge (routingSlabWidth M) 1 h
        (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh') := by
  intro s hs
  refine ⟨AffineMap.id ℝ (E (n+2)),Function.injective_id,?_⟩
  intro x hx
  have hxspace := (sourcePhysicalComplex S.shell).convexHull_subset_space hs hx
  rw [sourcePhysicalComplex,simplicialComplexAffineImage_space,S.space] at hxspace
  obtain ⟨y,hy,rfl⟩ := hxspace
  apply packetPhysicalCompression_fixed_outside_inner hp hlarge h hh hh'
  change splitCoord n (joinCoord n y) ∉ interior (innerCollarOuter n M)
  rw [split_join]
  exact hy.2

end PacketEnclosingShell
end RitzPk.PacketPacking
