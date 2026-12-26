# Aigner–Brandt Packing Theorem (`BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two`)

A complete, sorry-free Lean 4 (`v4.37.1`) formalization of the **Aigner–Brandt theorem** (1993) on packing graphs of maximum degree at most $2$ (the $\Delta(G_1) \le 2$ case of the Bollobás–Eldridge–Catlin conjecture), proved via **Fan and Kierstead's Hamiltonian Square-Path Theorem** (1996) and matching verbatim the statement and definitions in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean):

> If $G_1$ and $G_2$ are finite simple graphs on $n$ vertices with $\Delta(G_1) \le 2$ and $(\Delta(G_1) + 1)(\Delta(G_2) + 1) \le n + 1$, then $G_1$ and $G_2$ pack.

## Proof Structure

- `Challenge.lean`: verbatim definition (`BollobasEldridgeCatlinConjecture.Packs`) and target theorem `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two`.
- `AignerBrandt/Defs.lean`: verbatim `Packs` definition together with square-paths, cube-paths, $3$- and $4$-chord counts, lexicographic optimality (`IsOptimal`, `IsOptimalFrom`, `IsOptimalBetween`), and neighborhood/degree utilities.
- `AignerBrandt/Lemmas1to6.lean`: Fan–Kierstead (1996) Lemmas 1–6 (twisted-block insertion, $3$-chord/$4$-chord comparisons, clique extensions, vertex-to-segment and triangle-to-segment degree bounds).
- `AignerBrandt/Lemmas7to11.lean`: Fan–Kierstead (1996) Lemmas 7–11 (cube-path end-edge reorderings, midpoint edge-degree bound, prefix/suffix decomposition, bad-edge elimination, and Hamiltonian square-paths from prescribed ordered edges).
- `AignerBrandt/FanKierstead.lean`: Fan–Kierstead Theorem (1996): every finite simple graph $G$ on $n$ vertices with $3\delta(G) + 1 \ge 2n$ contains a Hamiltonian square-path (`exists_hamiltonian_square_path`).
- `AignerBrandt/Embed.lean`: Aigner–Brandt theorem (`aigner_brandt_maxDegree_le_two`), combining the trivial $\Delta(G_1) = 0$ case, augmenting near-perfect matchings for $\Delta(G_1) = 1$, and Fan–Kierstead plus folded distance-$\le 2$ component embeddings into $P_n^2$ for $\Delta(G_1) = 2$.
- `Solution.lean`: exports the proved `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two`.

## Verification

```bash
lake --wfail build AignerBrandt Solution
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://submit.palomar-registry.org/) (`version: "v0.4"`).
