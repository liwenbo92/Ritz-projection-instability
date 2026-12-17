import RitzPk.ShellV9Jump
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.FitV9.Shell
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology RealInnerProductSpace
variable {d : ℕ}

open Presentation
variable {N q : ℕ} {B : Data (region d) q N}

theorem edge_forced (hd : 2 ≤ d) (hq : 1 ≤ q) (J : Incident B)
    {i j : Fin d} (h : i ≠ j) :
    e i + e j ∈ B.β '' carrier J.pieces := by
  obtain ⟨σ,hs,hx,h₁⟩ := branch hd hq J i (approach h)
  have ha := approach h.symm
  rw [add_comm] at ha
  obtain ⟨τ,ht,hy,h₂⟩ := branch hd hq J j ha
  by_contra hn
  have he := J.agree _ hs _ ht _ hx hy hn
  rw [h₁,h₂,neg_inj] at he
  have he' := congrArg (fun z : E d => z i) he
  simp [e,h] at he'

theorem missing_edge (hd : 3 ≤ d) (J : Incident B) :
    ∃ τ ∈ B.skeleton, τ.card = 2 ∧ τ ∉ J.pieces ∧
      MapsTo B.β (face τ) (sphere 0 (d+3 : ℝ)) := by
  obtain ⟨σ,hσ,hs⟩ := outer_facet (by omega) B
  have hcard := B.size σ hσ
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < σ.card by omega)
  let τ : Finset (Fin N) := {a,b}
  have ht : τ.card = 2 := Finset.card_pair hab
  have hτ : τ ⊆ σ := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hm := hs.mono_left (face_mono hτ)
  refine ⟨τ,(B.mem_skeleton τ).mpr ⟨σ,hσ,Finset.ssubset_iff_subset_ne.mpr
    ⟨hτ,fun e => by rw [e] at ht; omega⟩⟩,ht,?_,hm⟩
  intro he
  have hx : vertex a ∈ face τ := vertex_mem (by simp [τ])
  have hy : vertex b ∈ face τ := vertex_mem (by simp [τ])
  have hv := B.injective (face_subset hσ (face_mono hτ hx))
    (face_subset hσ (face_mono hτ hy)) (flat (face_convex τ) (J.exact τ he) hm hx hy)
  have he := congrArg (fun x : E N => x a) hv
  simp [vertex,EuclideanSpace.basisFun_apply,hab] at he

theorem neither_extreme (hd : 3 ≤ d) (hq : 1 ≤ q) (J : Incident B) :
    J.pieces.Nonempty ∧ J.pieces ⊂ B.skeleton := by
  obtain ⟨_,ht,_,hn,_⟩ := missing_edge hd J
  refine ⟨?_,J.original,fun h => hn (h ht)⟩
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  obtain ⟨x,hx,_⟩ := edge_forced (by omega) hq J (i := i) (j := j)
    (by intro he; exact Nat.zero_ne_one (congrArg Fin.val he))
  obtain ⟨σ,hσ,_⟩ := mem_iUnion₂.mp hx
  exact ⟨σ,hσ⟩
end RitzPk.FitV9.Shell
end
