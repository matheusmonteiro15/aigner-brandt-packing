module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Challenge: Bollobás–Eldridge–Catlin Conjecture for $\Delta(G_1) \le 2$ (Aigner–Brandt 1993)

Verbatim definition and theorem statement from
`FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean`.
-/

@[expose] public section

open SimpleGraph

namespace BollobasEldridgeCatlinConjecture

variable {V : Type*}

/-- Two graphs `G₁`, `G₂` on the same finite vertex set **pack** if some permutation of the
vertices makes their edge sets disjoint. -/
def Packs (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)

/--
**Maximum degree two (Aigner–Brandt 1993).**

The conjecture holds whenever one of the graphs has maximum degree at most $2$.
-/
theorem bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hΔ : G₁.maxDegree ≤ 2)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ := by
  sorry

end BollobasEldridgeCatlinConjecture
