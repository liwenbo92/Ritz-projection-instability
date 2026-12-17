import RitzMain.Geometry.CoreCollarFilling

/-!
Actual seed/collar gluing through a genuine common boundary subcomplex.
The core need only contain that boundary; no vertex-induced frontier equality
is assumed for it. Physical intersection coverage derives compatibility,
exact closed-core retention and exact outer-boundary preservation.
-/
set_option autoImplicit false
open Set
namespace RitzMain.Geometry.Collar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def joinSeedWithCollar (P Q : Set E) (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  commonSubcomplexJoin D C B hBD (le_of_restrictComplex_eq C B _ hCB)
    (coreCollar_space_overlap P Q D C B hD hC hB)

theorem joinSeedWithCollar_mem_faces (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) (s : Finset E) :
    s ∈ (joinSeedWithCollar P Q D C B hD hC hB hBD hCB).faces ↔
      s ∈ D.faces ∨ s ∈ C.faces := Iff.rfl

theorem joinSeedWithCollar_contains_core (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) :
    D ≤ joinSeedWithCollar P Q D C B hD hC hB hBD hCB := fun _ hs => Or.inl hs

theorem joinSeedWithCollar_contains_collar (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) :
    C ≤ joinSeedWithCollar P Q D C B hD hC hB hBD hCB := fun _ hs => Or.inr hs

theorem joinSeedWithCollar_space (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) (hPQ : P ⊆ Q) :
    (joinSeedWithCollar P Q D C B hD hC hB hBD hCB).space = Q := by
  rw [joinSeedWithCollar, commonSubcomplexJoin_space, hD, hC]
  apply Subset.antisymm
  · rintro x (hx | hx)
    · exact hPQ hx
    · exact hx.1
  · intro x hx
    by_cases hp : x ∈ P
    · exact Or.inl hp
    · exact Or.inr ⟨hx, fun hi => hp (interior_subset hi)⟩

theorem joinSeedWithCollar_finite_faces (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) (hDf : D.faces.Finite) (hCf : C.faces.Finite) :
    (joinSeedWithCollar P Q D C B hD hC hB hBD hCB).faces.Finite :=
  commonSubcomplexJoin_finite_faces _ _ _ _ _ _ hDf hCf

theorem joinSeedWithCollar_restrict_core (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) :
    restrictComplex (joinSeedWithCollar P Q D C B hD hC hB hBD hCB) P = D := by
  ext s
  constructor
  · rintro ⟨hsD | hsC, hsP⟩
    · exact hsD
    · have hsF : (s : Set E) ⊆ frontier P := by
        intro x hx
        have hxC := C.subset_space hsC hx
        rw [hC] at hxC
        exact ⟨subset_closure (hsP hx), hxC.2⟩
      apply hBD
      rw [← hCB]
      exact ⟨hsC, hsF⟩
  · intro hs
    refine ⟨Or.inl hs, ?_⟩
    intro x hx
    rw [← hD]
    exact D.subset_space hs hx

theorem joinSeedWithCollar_restrict_outer (P Q : Set E)
    (D C B Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hD : D.space = P) (hC : C.space = Q \ interior P)
    (hB : B.space = frontier P) (hBD : B ≤ D)
    (hCB : restrictComplex C (frontier P) = B) (hPQ : P ⊆ interior Q)
    (houter : restrictComplex C (frontier Q) = Kq) :
    restrictComplex (joinSeedWithCollar P Q D C B hD hC hB hBD hCB) (frontier Q) = Kq := by
  unfold joinSeedWithCollar commonSubcomplexJoin
  have hd : Disjoint D.space (frontier Q) := by
    rw [hD]
    exact disjoint_frontier_of_subset_interior hPQ
  rw [compatibleUnionComplex_restrict_right_of_disjoint D C _ hd, houter]

end
end RitzMain.Geometry.Collar
