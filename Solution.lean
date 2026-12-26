module

public import AignerBrandt

/-!
# Proved Solution for Aigner–Brandt (1993)

Connects `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two`
from `Challenge.lean` to the complete sorry-free proof in `AignerBrandt.Embed`.
-/

@[expose] public section

open SimpleGraph

namespace BollobasEldridgeCatlinConjecture

/--
**Maximum degree two (Aigner–Brandt 1993).**

The Bollobás–Eldridge–Catlin packing conjecture holds whenever one of the graphs has maximum
degree at most $2$.
-/
theorem bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hΔ : G₁.maxDegree ≤ 2)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ :=
  AignerBrandt.aigner_brandt_maxDegree_le_two G₁ G₂ hΔ h

end BollobasEldridgeCatlinConjecture
