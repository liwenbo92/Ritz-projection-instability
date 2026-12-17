import RitzMain.Realization.PhysicalSectionSimilarity

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set

variable {d : ℕ} {I : Type*}

def physicalSectionScaleEmbedding (c : E d) (H : ℝ) (hH : 0 < H) : E d ↪ E d :=
  ⟨physicalSectionScale c H, physicalSectionScale_injective c hH.ne'⟩

end RitzMain.Analysis.Sobolev
