import RitzPk.Certificates.FrameObservation
import RitzPk.Certificates.PhysicalFreeReaction
import RitzPk.Certificates.CopiedEnergy

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions

variable {d : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]
variable {degree : τ → ℕ} {cells : τ → Set (E d)}

/-- The complete matched field on the literal image cells of one word. -/
def wordMatchedField (F : ι → ChildSimilarity d) (J : ℕ) (w : Word ι J)
    (p : matchedLocalPk degree cells) :
    matchedLocalPk degree (fun s => wordMap F J w '' cells s) :=
  ⟨fun s => ⟨wordTransport F J w (p.val s).val,
    wordTransport_totalDegree F J w (p.val s).property⟩,by
    intro s t x hs ht
    obtain ⟨y,hy,hxy⟩ := hs
    obtain ⟨z,hz,hxz⟩ := ht
    have he : y = z := wordMap_injective F J w (hxy.trans hxz.symm)
    subst z
    rw [← hxy]
    change wordTransport F J w (p.val s).val (wordMap F J w y) =
      wordTransport F J w (p.val t).val (wordMap F J w y)
    rw [wordTransport_at_wordMap,wordTransport_at_wordMap]
    exact p.property s t y hy hz⟩

theorem wordMap_image_convex (F : ι → ChildSimilarity d) (J : ℕ) (w : Word ι J)
    {A : Set (E d)} (hA : Convex ℝ A) : Convex ℝ (wordMap F J w '' A) := by
  induction J with
  | zero => change Convex ℝ (id '' A); rw [image_id]; exact hA
  | succ J ih =>
    have he : wordMap F (J+1) w '' A =
        (F (w 0)).affineMap '' (wordMap F J (fun i => w i.succ) '' A) := by
      rw [Set.image_image]
      rfl
    rw [he]
    exact (ih (fun i => w i.succ)).affine_image (F (w 0)).affineMap

theorem smoothMatchedPair_word (hd : 2 ≤ d) (F : ι → ChildSimilarity d)
    (J : ℕ) (w : Word ι J) (hc : ∀ s, IsCompact (cells s))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (p : matchedLocalPk degree cells) :
    smoothMatchedPair (wordTransport F J w φ) (wordMatchedField F J w p) =
      wordWeight (fun i => (F i).ratio^(d-2)) w * smoothMatchedPair φ p := by
  unfold smoothMatchedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact wordTransport_cell_energy hd F J w (hc s) hφ
    ((totalDegree_contDiff (p.val s).property).of_le (by simp))

theorem smoothMatchedPair_word_constant (hd : 2 ≤ d) (F : ι → ChildSimilarity d)
    (J : ℕ) (w : Word ι J) (hc : ∀ s, IsCompact (cells s))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (p : matchedLocalPk degree cells) (c : ℝ) :
    smoothMatchedPair (wordTransport F J w φ)
      (wordMatchedField F J w p + constantMatched degree (fun s => wordMap F J w '' cells s) c) =
      wordWeight (fun i => (F i).ratio^(d-2)) w * smoothMatchedPair φ p := by
  rw [smoothMatchedPair_add_constant,smoothMatchedPair_word hd F J w hc hφ]

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- Actual H01 mixed pairing on one descendant frame, deduced from its
literal top-cell restrictions. Raw inherited constants cancel through
their gradients; no independent gauge reset is made. -/
theorem completedWordPatch_testPairing (hd : 2 ≤ d) (n k J : ℕ)
    (w : Word (Fin G.count) J) (φ : TestFunction G.parent ℝ ⊤)
    (hφ : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (u : G.completedFullPk n k) (p : G.Fields k) (c : ℝ)
    (idx : G.Cell → G.CompletedCell n) (hinj : Function.Injective idx)
    (hcell : ∀ s, G.completedCells n (idx s) = wordMap G.child J w '' G.cells s)
    (hpoly : ∀ s, (((G.completedSobolevEquiv hconv hactual n k u).val).val (idx s)).val =
      fun z => wordTransport G.child J w (p.val s).val z+c) :
    H01_dirichlet G.outer (H01_test G.outer (G.wordProfile φ J w)) (u : H01 G.outer) =
      wordWeight (fun i => (G.child i).ratio^(d-2)) w * smoothMatchedPair (φ : E d → ℝ) p := by
  let P : matchedLocalPk (fun _ : G.Cell => k)
      (fun s => wordMap G.child J w '' G.cells s) :=
    wordMatchedField G.child J w p +
      constantMatched (fun _ : G.Cell => k) (fun s => wordMap G.child J w '' G.cells s) c
  have hrep (s : G.Cell) : H01_value G.outer (u : H01 G.outer)
      =ᵐ[volume.restrict (wordMap G.child J w '' G.cells s)] (P.val s).val := by
    have hh := G.completedSobolevEquiv_cellRep k hconv hactual n u (idx s)
    rw [hcell s,hpoly s] at hh
    exact hh
  have hdis : Pairwise (fun s t : G.Cell => AEDisjoint volume
      (wordMap G.child J w '' G.cells s) (wordMap G.child J w '' G.cells t)) := by
    intro s t hst
    rw [← hcell s,← hcell t]
    exact G.completedCells_aeDisjoint n (fun h => hst (hinj h))
  have hsupp : tsupport (G.wordProfile φ J w : E d → ℝ) ⊆
      ⋃ s : G.Cell, wordMap G.child J w '' G.cells s := by
    have hs := wordTransport_tsupport_subset G.child J w φ.hasCompactSupport
    intro z hz
    obtain ⟨y,hy,hzy⟩ := hs hz
    have hyunion : y ∈ ⋃ s : G.Cell, G.cells s := by
      rw [boundaryFittedTopCellUnion_eq_closure G.frameMesh]
      exact subset_closure (hφ hy)
    obtain ⟨s,hycell⟩ := mem_iUnion.mp hyunion
    exact mem_iUnion.mpr ⟨s,y,hycell,hzy⟩
  have hpair := smoothMatchedPair_eq_dirichlet G.outer (G.wordProfile φ J w) (u : H01 G.outer)
    (fun s => (simplicialTopCellHull_isCompact G.frameMesh.complex s).image
      (wordMap_continuous G.child J w))
    (fun _ => wordMap_image_convex G.child J w (convex_convexHull ℝ _)) hdis P hrep hsupp
  rw [← hpair]
  exact smoothMatchedPair_word_constant hd G.child J w
    (simplicialTopCellHull_isCompact G.frameMesh.complex) (φ.contDiff.of_le (by simp)) p c

/-- The full ordered copied-source signal, derived from literal field
restrictions at all generation-J frames. The transfer matrices are never
commuted. Their order is exactly the physical word convention. -/
theorem completedWordGeneration_pairing (hd : 2 ≤ d)
    (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
    (S : (G.meshResponseFrame g k hk).FixedResponse) (n J : ℕ)
    (φ : TestFunction G.parent ℝ ⊤)
    (hφ : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (β : Fin G.count → ℝ) (x : G.Trace g k) (u : G.completedFullPk n k)
    (c : Word (Fin G.count) J → ℝ)
    (idx : Word (Fin G.count) J → G.Cell → G.CompletedCell n)
    (hinj : ∀ w, Function.Injective (idx w))
    (hcell : ∀ w s, G.completedCells n (idx w s) = wordMap G.child J w '' G.cells s)
    (hpoly : ∀ w s, (((G.completedSobolevEquiv hconv hactual n k u).val).val (idx w s)).val =
      fun z => wordTransport G.child J w
        ((G.stationaryFrameLinear g k hk S
          (wordState ((G.meshResponseFrame g k hk).transfer S) J w x)).val s).val z+c w) :
    H01_dirichlet G.outer
      (H01_test G.outer (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)))
      (u : H01 G.outer) =
        G.frameObservation g k hk S φ
          (((childSum ((G.meshResponseFrame g k hk).transfer S)
            (fun i => (G.meshResponseFrame g k hk).weight i*β i))^J) x) := by
  let F := G.meshResponseFrame g k hk
  let L := G.frameObservation g k hk S φ
  have hword (w : Word (Fin G.count) J) :
      H01_dirichlet G.outer (H01_test G.outer (G.wordProfile φ J w)) (u : H01 G.outer) =
        wordWeight F.weight w * L (wordState (F.transfer S) J w x) :=
    G.completedWordPatch_testPairing hconv hactual hd n k J w φ hφ u
      (G.stationaryFrameLinear g k hk S (wordState (F.transfer S) J w x))
      (c w) (idx w) (hinj w) (hcell w) (hpoly w)
  change (testDirichletLinear G.outer (u : H01 G.outer))
    (∑ w : Word (Fin G.count) J, wordWeight β w • G.wordProfile φ J w) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  change (∑ w : Word (Fin G.count) J, wordWeight β w *
    H01_dirichlet G.outer (H01_test G.outer (G.wordProfile φ J w)) (u : H01 G.outer)) = _
  simp_rw [hword]
  calc
    _ = L (∑ w : Word (Fin G.count) J,
        wordWeight (fun i => F.weight i*β i) w • wordState (F.transfer S) J w x) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [map_smul,wordWeight_mul]
      change _ = (wordWeight F.weight w*wordWeight β w)*L (wordState (F.transfer S) J w x)
      ring
    _ = _ := by rw [orderedWord_explicit,orderedWordAction_eq_pow]

end PhysicalFrameGeometry
end RitzPk
