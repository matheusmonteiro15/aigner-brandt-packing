module

public import AignerBrandt.FanKierstead

/-!
# Aigner–Brandt Theorem (1993) via Fan–Kierstead (1996)

Proves `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_le_two`:
if `G₁` and `G₂` are finite simple graphs on `n` vertices with `Δ(G₁) ≤ 2` and
`(Δ(G₁) + 1) * (Δ(G₂) + 1) ≤ n + 1`, then `G₁` and `G₂` pack.

The proof handles `Δ(G₁) = 0` trivially, `Δ(G₁) = 1` via a maximum matching in the complement
of `G₂`, and `Δ(G₁) = 2` by combining the Fan–Kierstead Hamiltonian square-path theorem
(`exists_hamiltonian_square_path`) for `G₂ᶜ` with a folded distance-`≤ 2` vertex ordering
of every maximum-degree-`≤ 2` graph.
-/

@[expose] public section

open SimpleGraph

namespace AignerBrandt

/-! ### Complement Graph and Permutation Builder -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complement of a simple graph `G` (distinct non-adjacent vertices). -/
def complGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, hna⟩ => ⟨hne.symm, fun h => hna h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance complGraph_decidableRel (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (complGraph G).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))

lemma complGraph_degree_add (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (complGraph G).degree v + G.degree v + 1 = Fintype.card V := by
  have h1 : (complGraph G).degree v = ((Finset.univ.erase v).filter (fun w => ¬ G.Adj v w)).card := by
    rw [SimpleGraph.degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp [complGraph, Finset.mem_erase, ne_comm]
  have h2 : G.degree v = ((Finset.univ.erase v).filter (fun w => G.Adj v w)).card := by
    rw [SimpleGraph.degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne', h⟩, fun ⟨_, h⟩ => h⟩
  rw [h1, h2, Nat.add_comm ((Finset.univ.erase v).filter (fun w => ¬ G.Adj v w)).card,
    finset_filter_card_add_neg, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Bijection `Fin |V| ≃ V` induced by a `Nodup` list of length `|V|`. -/
noncomputable def listEquiv (L : List V) (hL : L.Nodup)
    (hLlen : L.length = Fintype.card V) : Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun i => L[i.1]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      have := List.nodup_iff_injective_getElem.mp hL
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      simp at this
      exact Fin.ext this, Fintype.card_fin _⟩)

/-- Build a bijection `V ≃ V` sending `L[i] ↦ S[i]` from two `Nodup` lists of length `|V|`. -/
noncomputable def permOfLists (L S : List V) (hL : L.Nodup) (hS : S.Nodup)
    (hLlen : L.length = Fintype.card V) (hSlen : S.length = Fintype.card V) : Equiv.Perm V :=
  (listEquiv L hL hLlen).symm.trans (listEquiv S hS hSlen)

omit [DecidableEq V] in
lemma permOfLists_apply {L S : List V} (hL : L.Nodup) (hS : S.Nodup)
    (hLlen : L.length = Fintype.card V) (hSlen : S.length = Fintype.card V)
    {i : ℕ} (hi : i < Fintype.card V) :
    permOfLists L S hL hS hLlen hSlen (L[i]'(by omega)) = S[i]'(by omega) := by
  change listEquiv S hS hSlen ((listEquiv L hL hLlen).symm (listEquiv L hL hLlen ⟨i, hi⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma mem_of_nodup_length_eq_card {L : List V} (hnd : L.Nodup)
    (hlen : L.length = Fintype.card V) (v : V) : v ∈ L := by
  have heq : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hnd, hlen])
  rw [← List.mem_toFinset, heq]
  exact Finset.mem_univ v

end Helpers

/-! ### Case Δ(G₁) = 1: Matching Packing -/

section MatchingCase

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A list `M` of length `2 * m` whose pairs `(M[2*j], M[2*j+1])` are edges of `G`. -/
def IsMatchingList (G : SimpleGraph V) (M : List V) : Prop :=
  M.Nodup ∧ M.length % 2 = 0 ∧
  ∀ j, ∀ (_hj : 2 * j + 1 < M.length), G.Adj (M[2 * j]'(by omega)) (M[2 * j + 1]'(by omega))

/-- Every graph `G` with `2 * δ(G) ≥ n - 1` has a matching of size `⌊n / 2⌋` (leaving at most 1 vertex). -/
lemma exists_near_perfect_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V - 1 ≤ 2 * G.degree v) :
    ∃ M : List V, IsMatchingList G M ∧ Fintype.card V - 1 ≤ M.length := by
  let n := Fintype.card V
  classical
  let sizes := (Finset.range (n + 1)).filter (fun k => ∃ M, IsMatchingList G M ∧ M.length = k)
  have hsizes_ne : sizes.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), [], ⟨List.nodup_nil, by simp, fun _ h => by simp at h⟩, rfl⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := sizes.exists_max_image id hsizes_ne
  rcases (Finset.mem_filter.mp hk_mem).2 with ⟨M, hM, hMlen⟩
  have hM_max : ∀ M', IsMatchingList G M' → M'.length ≤ k := fun M' hM' =>
    hk_max M'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hM'.1.length_le_card), M', hM', rfl⟩)
  by_cases hdone : n - 1 ≤ k
  · exact ⟨M, hM, by omega⟩
  exfalso
  have hcompl_card : M.toFinsetᶜ.card = n - k := by
    have h1 := Finset.card_add_card_compl M.toFinset
    rw [List.toFinset_card_of_nodup hM.1, hMlen] at h1
    omega
  have hge2 : 2 ≤ M.toFinsetᶜ.card := by omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hge2
  obtain ⟨a, b, hab, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
  have ha_notM : a ∉ M := by
    have := hS2_sub (by rw [hS2_eq]; simp : a ∈ S2); simpa using this
  have hb_notM : b ∉ M := by
    have := hS2_sub (by rw [hS2_eq]; simp : b ∈ S2); simpa using this
  -- No edge can exist inside Mᶜ (else appending it gives a longer matching!)
  have hno_compl : ∀ x y : V, x ∉ M → y ∉ M → ¬ G.Adj x y := by
    intro x y hx hy hxy
    let M' := M ++ [x, y]
    have hM'_nd : M'.Nodup := by
      refine List.nodup_append.mpr ⟨hM.1, by simp [hxy.ne], ?_⟩
      intro u hu v hv heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    have hM'_ml : IsMatchingList G M' := by
      have hMeven := hM.2.1
      refine ⟨hM'_nd, by simp [M', hMeven], ?_⟩
      intro j hj
      simp only [M', List.length_append, List.length_cons, List.length_nil] at hj
      by_cases hlt : 2 * j + 1 < M.length
      · simp only [M']
        rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hM.2.2 j hlt
      · have hj_eq : 2 * j = M.length := by omega
        simp only [M']
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hj_eq, hxy]
    have := hM_max M' hM'_ml
    simp [M', hMlen] at this
  have hdaM : degSet G a M.toFinset = G.degree a := by
    have hc := degSet_compl_add G a M.toFinset
    have h0 : degSet G a M.toFinsetᶜ = 0 := by
      unfold degSet; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; exact hno_compl a w ha_notM (by simpa using hw)
    omega
  have hdbM : degSet G b M.toFinset = G.degree b := by
    have hc := degSet_compl_add G b M.toFinset
    have h0 : degSet G b M.toFinsetᶜ = 0 := by
      unfold degSet; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; exact hno_compl b w hb_notM (by simpa using hw)
    omega
  have hsum_ab : k + 1 ≤ degEdge G a b M.toFinset := by
    have ha := hdeg a
    have hb := hdeg b
    unfold degEdge; omega
  -- By pigeonhole over the k / 2 pairs of M, some pair j has degEdge a b {M[2j], M[2j+1]} ≥ 3!
  have hex_pair : ∃ j, ∃ (_hj : 2 * j + 1 < M.length),
      3 ≤ degEdge G a b {M[2 * j]'(by omega), M[2 * j + 1]'(by omega)} := by
    by_contra hnone; push Not at hnone
    have hsum_le : ∀ m, 2 * m ≤ M.length →
        degEdge G a b (M.take (2 * m)).toFinset ≤ 2 * m := by
      intro m
      induction m with
      | zero => intro _; simp [degEdge, degSet]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hseg_eq : M.take (2 * (m + 1)) = M.take (2 * m) ++ [M[2 * m]'(by omega), M[2 * m + 1]'(by omega)] := by
          apply List.ext_getElem (by simp; omega)
          intro i h1 h2
          by_cases hi : i < 2 * m
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
            have hlen_t : (M.take (2 * m)).length = 2 * m := by simp; omega
            have hcases : i = 2 * m ∨ i = 2 * m + 1 := by simp at h1; omega
            rcases hcases with rfl | rfl
            · simp only [hlen_t, Nat.sub_self, List.getElem_cons_zero]
            · simp only [hlen_t, show 2 * m + 1 - 2 * m = 1 by omega,
                List.getElem_cons_succ, List.getElem_cons_zero]
        have hdisj : Disjoint (M.take (2 * m)).toFinset {M[2 * m]'(by omega), M[2 * m + 1]'(by omega)} := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [List.mem_toFinset] at hv1
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hv1
          simp only [List.length_take, List.getElem_take] at hi heq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          have hnd := List.nodup_iff_injective_getElem.mp hM.1
          rcases hv2 with rfl | rfl
          · have := hnd (a₁ := ⟨i, by omega⟩) (a₂ := ⟨2 * m, by omega⟩) heq; simp at this; omega
          · have := hnd (a₁ := ⟨i, by omega⟩) (a₂ := ⟨2 * m + 1, by omega⟩) heq; simp at this; omega
        have hset : (M.take (2 * (m + 1))).toFinset =
            (M.take (2 * m)).toFinset ∪ {M[2 * m]'(by omega), M[2 * m + 1]'(by omega)} := by
          rw [hseg_eq, List.toFinset_append]; ext v; simp
        rw [hset, degEdge_union_disjoint G a b hdisj]
        have := hnone m (by omega)
        omega
    have hMeven := hM.2.1
    have htot := hsum_le (k / 2) (by omega)
    have htake : M.take (2 * (k / 2)) = M := List.take_of_length_le (by omega)
    rw [htake] at htot
    omega
  rcases hex_pair with ⟨j, hj, hge3⟩
  let u := M[2 * j]'(by omega)
  let v := M[2 * j + 1]'(by omega)
  have huv_ne : u ≠ v := (hM.2.2 j hj).ne
  have hsp : ({u, v} : Finset V) = {u} ∪ {v} := rfl
  rw [hsp, degEdge_union_disjoint G a b (by simp [huv_ne]),
    degEdge_singleton, degEdge_singleton] at hge3
  -- Either (a ~ u ∧ b ~ v) or (a ~ v ∧ b ~ u)!
  have hcross : (G.Adj a u ∧ G.Adj b v) ∨ (G.Adj a v ∧ G.Adj b u) := by
    by_cases hau : G.Adj a u
    · by_cases hbv : G.Adj b v
      · exact Or.inl ⟨hau, hbv⟩
      · right; simp only [hau, hbv, ↓reduceIte] at hge3
        refine ⟨by by_contra hc; simp [hc] at hge3; split_ifs at hge3 <;> omega,
                by by_contra hc; simp [hc] at hge3; split_ifs at hge3 <;> omega⟩
    · right; simp only [hau, ↓reduceIte] at hge3
      refine ⟨by by_contra hc; simp [hc] at hge3; split_ifs at hge3 <;> omega,
              by by_contra hc; simp [hc] at hge3; split_ifs at hge3 <;> omega⟩
  -- Augment M by replacing pair (u, v) with (a, u) and (b, v) (or (a, v) and (b, u))!
  have haug : ∀ (x₁ y₁ x₂ y₂ : V), ({x₁, x₂} : Finset V) = {a, b} →
      ({y₁, y₂} : Finset V) = {u, v} → x₁ ≠ x₂ → y₁ ≠ y₂ →
      G.Adj x₁ y₁ → G.Adj x₂ y₂ → False := by
    intro x₁ y₁ x₂ y₂ hxset hyset hxne hyne h1 h2
    have hx_notM : x₁ ∉ M ∧ x₂ ∉ M := by
      have hx1 : x₁ ∈ ({a, b} : Finset V) := by rw [← hxset]; simp
      have hx2 : x₂ ∈ ({a, b} : Finset V) := by rw [← hxset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      exact ⟨by rcases hx1 with rfl | rfl <;> assumption, by rcases hx2 with rfl | rfl <;> assumption⟩
    let Pre := M.take (2 * j)
    let Post := M.drop (2 * j + 2)
    let M' := Pre ++ Post ++ [x₁, y₁, x₂, y₂]
    have hPre_len : Pre.length = 2 * j := by simp [Pre]; omega
    have hPost_len : Post.length = M.length - (2 * j + 2) := by simp [Post]
    have hPP_nd : (Pre ++ Post).Nodup := by
      refine List.nodup_append.mpr ⟨hM.1.take, hM.1.drop, ?_⟩
      intro w₁ hw1 w₂ hw2 heq; subst heq
      obtain ⟨i1, hi1, h1'⟩ := List.getElem_of_mem hw1
      obtain ⟨i2, hi2, h2'⟩ := List.getElem_of_mem hw2
      simp only [Pre, List.length_take, List.getElem_take] at hi1 h1'
      simp only [Post, List.length_drop, List.getElem_drop] at hi2 h2'
      have := List.nodup_iff_injective_getElem.mp hM.1
        (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨2 * j + 2 + i2, by omega⟩) (h1'.trans h2'.symm)
      simp at this; omega
    have hy_notPP : y₁ ∉ Pre ++ Post ∧ y₂ ∉ Pre ++ Post := by
      have hnot : ∀ y, y ∈ ({u, v} : Finset V) → y ∉ Pre ++ Post := by
        intro y hy hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.mem_append] at hm
        have hnd := List.nodup_iff_injective_getElem.mp hM.1
        rcases hm with hpre | hpost
        · obtain ⟨i1, hi1, h1'⟩ := List.getElem_of_mem hpre
          simp only [Pre, List.length_take, List.getElem_take] at hi1 h1'
          rcases hy with rfl | rfl
          · have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨2 * j, by omega⟩) h1'; simp at this; omega
          · have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨2 * j + 1, by omega⟩) h1'; simp at this; omega
        · obtain ⟨i2, hi2, h2'⟩ := List.getElem_of_mem hpost
          simp only [Post, List.length_drop, List.getElem_drop] at hi2 h2'
          rcases hy with rfl | rfl
          · have := hnd (a₁ := ⟨2 * j + 2 + i2, by omega⟩) (a₂ := ⟨2 * j, by omega⟩) h2'; simp at this; omega
          · have := hnd (a₁ := ⟨2 * j + 2 + i2, by omega⟩) (a₂ := ⟨2 * j + 1, by omega⟩) h2'; simp at this; omega
      exact ⟨hnot y₁ (by rw [← hyset]; simp), hnot y₂ (by rw [← hyset]; simp)⟩
    have hy_inM : y₁ ∈ M ∧ y₂ ∈ M := by
      have hy1 : y₁ ∈ ({u, v} : Finset V) := by rw [← hyset]; simp
      have hy2 : y₂ ∈ ({u, v} : Finset V) := by rw [← hyset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      exact ⟨by rcases hy1 with rfl | rfl <;> exact List.getElem_mem _,
             by rcases hy2 with rfl | rfl <;> exact List.getElem_mem _⟩
    have h4_nd : ([x₁, y₁, x₂, y₂] : List V).Nodup := by
      have hne1 : x₁ ≠ y₁ := fun h => hx_notM.1 (h ▸ hy_inM.1)
      have hne2 : x₁ ≠ y₂ := fun h => hx_notM.1 (h ▸ hy_inM.2)
      have hne3 : y₁ ≠ x₂ := fun h => hx_notM.2 (h ▸ hy_inM.1)
      have hne4 : x₂ ≠ y₂ := fun h => hx_notM.2 (h ▸ hy_inM.2)
      simp [hne1, hxne, hne2, hne3, hyne, hne4]
    have hM'_nd : M'.Nodup := by
      refine List.nodup_append.mpr ⟨hPP_nd, h4_nd, ?_⟩
      intro w₁ hw1 w₂ hw2 heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
      have hw1M : w₁ ∈ M := by
        simp only [List.mem_append] at hw1
        rcases hw1 with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop h
      rcases hw2 with rfl | rfl | rfl | rfl
      · exact hx_notM.1 hw1M
      · exact hy_notPP.1 hw1
      · exact hx_notM.2 hw1M
      · exact hy_notPP.2 hw1
    have hM'_len : M'.length = k + 2 := by
      simp only [M', List.length_append, List.length_cons, List.length_nil, hPre_len, hPost_len]; omega
    have hM'_ml : IsMatchingList G M' := by
      have hMeven := hM.2.1
      have hPP_len : (Pre ++ Post).length = k - 2 := by
        rw [List.length_append, hPre_len, hPost_len]; omega
      refine ⟨hM'_nd, by omega, ?_⟩
      intro r hr
      by_cases hr1 : 2 * r + 1 < Pre.length
      · simp only [M']
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega),
            List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hr1]
        simp only [Pre, List.getElem_take]
        exact hM.2.2 r (by omega)
      · by_cases hr2 : 2 * r + 1 < (Pre ++ Post).length
        · simp only [M']
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              List.getElem_append_left hr2, List.getElem_append_right (by omega)]
          simp only [Post, List.getElem_drop, hPre_len]
          have h1' : 2 * j + 2 + (2 * r - 2 * j) = 2 * (r + 1) := by omega
          have h2' : 2 * j + 2 + (2 * r + 1 - 2 * j) = 2 * (r + 1) + 1 := by omega
          simpa [h1', h2'] using hM.2.2 (r + 1) (by omega)
        · simp only [M']
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hcases : 2 * r - (Pre ++ Post).length = 0 ∨ 2 * r - (Pre ++ Post).length = 2 := by omega
          rcases hcases with hc0 | hc2
          · have hc1 : 2 * r + 1 - (Pre ++ Post).length = 1 := by omega
            simp only [hc0, hc1, List.getElem_cons_zero, List.getElem_cons_succ]; exact h1
          · have hc3 : 2 * r + 1 - (Pre ++ Post).length = 3 := by omega
            simp only [hc2, hc3, List.getElem_cons_zero, List.getElem_cons_succ]; exact h2
    have := hM_max M' hM'_ml
    omega
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact haug a u b v rfl rfl hab huv_ne h1 h2
  · exact haug a v b u rfl (by ext z; simp; tauto) hab huv_ne.symm h1 h2

/-- Any graph `G₁` with `Δ(G₁) ≤ 1` decomposes into a `Nodup` list `L` of length `|V|` where
every edge of `G₁` is a consecutive pair `(L[2*j], L[2*j+1])` with `2 * j + 1 < L.length`. -/
lemma exists_matching_decomposition (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (hΔ : ∀ v : V, G₁.degree v ≤ 1) :
    ∃ L : List V, L.Nodup ∧ L.length = Fintype.card V ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), G₁.Adj (L[i]'hi) (L[j]'hj) →
        ∃ r, (i = 2 * r ∧ j = 2 * r + 1) ∨ (i = 2 * r + 1 ∧ j = 2 * r) := by
  have haux : ∀ m : ℕ, ∀ U : Finset V, U.card = m →
      (∀ u ∈ U, ∀ v, G₁.Adj u v → v ∈ U) →
      ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ U) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), G₁.Adj (L[i]'hi) (L[j]'hj) →
          ∃ r, (i = 2 * r ∧ j = 2 * r + 1) ∨ (i = 2 * r + 1 ∧ j = 2 * r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U hU hcl
      by_cases hU0 : U = ∅
      · subst hU0; exact ⟨[], List.nodup_nil, by simp, fun _ _ hi => by simp at hi⟩
      by_cases hedge : ∃ u ∈ U, ∃ v ∈ U, G₁.Adj u v
      · rcases hedge with ⟨u, hu, v, hv, huv⟩
        -- Because Δ(G₁) ≤ 1, u's ONLY neighbor is v and v's ONLY neighbor is u!
        have honly : ∀ w, G₁.Adj u w → w = v := by
          intro w huw
          by_contra hne
          have hsub : ({v, w} : Finset V) ⊆ Finset.univ.filter (G₁.Adj u) := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [huv, huw]
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hne)] at h2
          have hdu : (Finset.univ.filter (G₁.Adj u)).card = G₁.degree u := by rw [← degSet_univ]; rfl
          have := hΔ u; omega
        have honly' : ∀ w, G₁.Adj v w → w = u := by
          intro w hvw
          by_contra hne
          have hsub : ({u, w} : Finset V) ⊆ Finset.univ.filter (G₁.Adj v) := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [huv.symm, hvw]
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hne)] at h2
          have hdv : (Finset.univ.filter (G₁.Adj v)).card = G₁.degree v := by rw [← degSet_univ]; rfl
          have := hΔ v; omega
        let U' := (U.erase u).erase v
        have hU'_card : U'.card = m - 2 := by
          have hv' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.ne', hv⟩
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hU]; omega
        have hU'_cl : ∀ x ∈ U', ∀ y, G₁.Adj x y → y ∈ U' := by
          intro x hx y hxy
          have hxU : x ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
          refine Finset.mem_erase.mpr ⟨fun hy => hxu (honly' x (hy ▸ hxy.symm)),
            Finset.mem_erase.mpr ⟨fun hy => hxv (honly x (hy ▸ hxy.symm)), hcl x hxU y hxy⟩⟩
        obtain ⟨L', hL'nd, hL'mem, hL'adj⟩ := ih (m - 2) (by
          have hv' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.ne', hv⟩
          have : 2 ≤ U.card := by
            have := Finset.card_le_card (show ({u, v} : Finset V) ⊆ U by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
            rwa [Finset.card_pair huv.ne] at this
          omega) U' hU'_card hU'_cl
        refine ⟨u :: v :: L', ?_, ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hL'nd⟩⟩
          · simp only [List.mem_cons, hL'mem, U', Finset.mem_erase, not_or]
            exact ⟨huv.ne, fun h => h.2.1 rfl⟩
          · simp only [hL'mem, U', Finset.mem_erase]
            exact fun h => h.1 rfl
        · intro w; simp only [List.mem_cons, hL'mem, U', Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨_, _, hw⟩) <;> assumption
          · intro hw; by_cases h1 : w = u
            · exact Or.inl h1
            · by_cases h2 : w = v
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨h2, h1, hw⟩)
        · intro i j hi hj hadj
          match i, j with
          | 0, 0 => exact absurd hadj (G₁.loopless.irrefl _)
          | 0, 1 => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
          | 1, 0 => exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
          | 1, 1 => exact absurd hadj (G₁.loopless.irrefl _)
          | 0, j' + 2 =>
            exfalso
            have hv_eq : L'[j']'(by simp at hj; omega) = v := honly _ hadj
            have : v ∈ U' := (hL'mem v).mp (hv_eq ▸ List.getElem_mem _)
            exact (Finset.mem_erase.mp this).1 rfl
          | i' + 2, 0 =>
            exfalso
            have hv_eq : L'[i']'(by simp at hi; omega) = v := honly _ hadj.symm
            have : v ∈ U' := (hL'mem v).mp (hv_eq ▸ List.getElem_mem _)
            exact (Finset.mem_erase.mp this).1 rfl
          | 1, j' + 2 =>
            exfalso
            have hu_eq : L'[j']'(by simp at hj; omega) = u := honly' _ hadj
            have : u ∈ U' := (hL'mem u).mp (hu_eq ▸ List.getElem_mem _)
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
          | i' + 2, 1 =>
            exfalso
            have hu_eq : L'[i']'(by simp at hi; omega) = u := honly' _ hadj.symm
            have : u ∈ U' := (hL'mem u).mp (hu_eq ▸ List.getElem_mem _)
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
          | i' + 2, j' + 2 =>
            obtain ⟨r, hr⟩ := hL'adj i' j' (by simp at hi; omega) (by simp at hj; omega) hadj
            exact ⟨r + 1, by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega⟩
      · -- No edges remain in U: return U.toList!
        push Not at hedge
        exact ⟨U.toList, U.nodup_toList, fun v => Finset.mem_toList, fun i j hi hj hadj =>
          absurd hadj (hedge _ (Finset.mem_toList.mp (List.getElem_mem hi))
            _ (Finset.mem_toList.mp (List.getElem_mem hj)))⟩
  obtain ⟨L, hLnd, hLmem, hLadj⟩ := haux (Fintype.card V) Finset.univ Finset.card_univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hLlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hLnd]
    have : L.toFinset = Finset.univ := by ext v; simp [hLmem]
    rw [this, Finset.card_univ]
  exact ⟨L, hLnd, hLlen, hLadj⟩

end MatchingCase

/-! ### Case Δ(G₁) = 2: Folded Ordering into P_n² -/

section MaxDegTwoEmbedding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Folded permutation of `{0, ..., k - 1}` sending `0 ↦ 0`, `1 ≤ r ≤ k/2 ↦ 2r - 1`,
`k/2 < r < k ↦ 2(k - r)`. Every edge of the cycle `C_k` (and path `P_k`) has distance `≤ 2`. -/
def foldPos (k r : ℕ) : ℕ :=
  if r = 0 then 0 else if r ≤ k / 2 then 2 * r - 1 else 2 * (k - r)

/-- Inverse of `foldPos k` on `{0, ..., k - 1}`. -/
def foldInv (k j : ℕ) : ℕ :=
  if j = 0 then 0 else if j % 2 = 1 then (j + 1) / 2 else k - j / 2

lemma foldInv_lt {k j : ℕ} (hj : j < k) : foldInv k j < k := by
  unfold foldInv
  split_ifs with h0 hodd <;> omega

lemma foldPos_foldInv {k j : ℕ} (hj : j < k) : foldPos k (foldInv k j) = j := by
  unfold foldPos foldInv
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases hodd : j % 2 = 1
    · simp only [h0, hodd, ↓reduceIte]
      have h1 : (j + 1) / 2 ≠ 0 := by omega
      have h2 : (j + 1) / 2 ≤ k / 2 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h0, hodd, ↓reduceIte]
      have h1 : k - j / 2 ≠ 0 := by omega
      have h2 : ¬ k - j / 2 ≤ k / 2 := by omega
      simp only [h1, h2, ↓reduceIte]; omega

lemma foldInv_foldPos {k r : ℕ} (hr : r < k) : foldInv k (foldPos k r) = r := by
  unfold foldPos foldInv
  by_cases h0 : r = 0
  · simp [h0]
  · by_cases hle : r ≤ k / 2
    · simp only [h0, hle, ↓reduceIte]
      have h1 : 2 * r - 1 ≠ 0 := by omega
      have h2 : (2 * r - 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h0, hle, ↓reduceIte]
      have h1 : 2 * (k - r) ≠ 0 := by omega
      have h2 : (2 * (k - r)) % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceIte]; omega

lemma foldPos_dist_le_two {k a b : ℕ} (ha : a < k) (hb : b < k)
    (hstep : b = a + 1 ∨ (a = 0 ∧ b = k - 1)) :
    foldPos k a ≤ foldPos k b + 2 ∧ foldPos k b ≤ foldPos k a + 2 := by
  unfold foldPos
  rcases hstep with rfl | ⟨rfl, rfl⟩
  · have ha1 : a + 1 ≠ 0 := Nat.succ_ne_zero a
    simp only [ha1, ↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      by_cases h1 : 1 ≤ k / 2
      · simp only [h1, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · simp only [h1, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · simp only [ha0, ↓reduceIte]
      by_cases h1 : a ≤ k / 2
      · by_cases h2 : a + 1 ≤ k / 2
        · simp only [h1, h2, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [h1, h2, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · have h2 : ¬ a + 1 ≤ k / 2 := by omega
        simp only [h1, h2, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte]
    by_cases hk1 : k - 1 = 0
    · simp only [hk1, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · simp only [hk1, ↓reduceIte]
      by_cases h1 : k - 1 ≤ k / 2
      · simp only [h1, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · simp only [h1, ↓reduceIte]; exact ⟨by omega, by omega⟩

/-- Every finite simple graph `G₁` with `Δ(G₁) ≤ 2` admits a `Nodup` ordering `L` of all
vertices in which every edge of `G₁` spans index distance at most `2` (an embedding into `P_n²`). -/
lemma exists_dist_le_two_ordering (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (hΔ : ∀ v : V, G₁.degree v ≤ 2) :
    ∃ L : List V, L.Nodup ∧ L.length = Fintype.card V ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), G₁.Adj (L[i]'hi) (L[j]'hj) →
        i ≤ j + 2 ∧ j ≤ i + 2 := by
  have haux : ∀ m : ℕ, ∀ U : Finset V, U.card = m →
      (∀ u ∈ U, ∀ v, G₁.Adj u v → v ∈ U) →
      ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ U) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), G₁.Adj (L[i]'hi) (L[j]'hj) →
          i ≤ j + 2 ∧ j ≤ i + 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U hU hcl
      by_cases hU0 : U = ∅
      · subst hU0; exact ⟨[], List.nodup_nil, by simp, fun _ _ hi => by simp at hi⟩
      have hUne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU0
      -- Take a longest simple path P inside U!
      let IsPath : List V → Prop := fun P =>
        P.Nodup ∧ 1 ≤ P.length ∧ (∀ v ∈ P, v ∈ U) ∧
        ∀ i, ∀ (_hi : i + 1 < P.length), G₁.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))
      classical
      let lens := (Finset.range (m + 1)).filter (fun k => ∃ P, IsPath P ∧ P.length = k)
      have hlens_ne : lens.Nonempty := by
        obtain ⟨u, hu⟩ := hUne
        exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.card_pos.mpr ⟨u, hu⟩; omega), [u],
          ⟨List.nodup_singleton u, by simp, fun v hv => by simp at hv; exact hv ▸ hu,
            fun _ h => by simp at h⟩, rfl⟩⟩
      obtain ⟨k, hk_mem, hk_max⟩ := lens.exists_max_image id hlens_ne
      rcases (Finset.mem_filter.mp hk_mem).2 with ⟨P, hP, hPlen⟩
      have hP_max : ∀ P', IsPath P' → P'.length ≤ k := fun P' hP' => by
        have hle : P'.length ≤ m := by
          rw [← List.toFinset_card_of_nodup hP'.1, ← hU]
          exact Finset.card_le_card (fun v hv => hP'.2.2.1 v (List.mem_toFinset.mp hv))
        exact hk_max P'.length (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), P', hP', rfl⟩)
      rcases hP with ⟨hPnd, hk1, hPinU, hPadj⟩
      -- Interior vertices P[i] (0 < i < k - 1) ONLY have neighbors P[i - 1] and P[i + 1]!
      have hint_only : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < k) (w : V),
          G₁.Adj (P[i]'(by omega)) w → w = P[i - 1]'(by omega) ∨ w = P[i + 1]'(by omega) := by
        intro i hi1 hi2 w hadj
        by_contra hne; push Not at hne
        have hnd := List.nodup_iff_injective_getElem.mp hPnd
        have hne_lr : P[i - 1]'(by omega) ≠ P[i + 1]'(by omega) := fun heq => by
          have := hnd (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) heq; simp at this
        have hsub : ({P[i - 1]'(by omega), P[i + 1]'(by omega), w} : Finset V) ⊆
            Finset.univ.filter (G₁.Adj (P[i]'(by omega))) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl | rfl
          · have h := hPadj (i - 1) (by omega)
            have hEq : P[i - 1 + 1]'(by omega) = P[i]'(by omega) := by congr 1; omega
            rw [hEq] at h; exact h.symm
          · exact hPadj i (by omega)
          · exact hadj
        have h3 : 3 ≤ (Finset.univ.filter (G₁.Adj (P[i]'(by omega)))).card := by
          have hcard3 : ({P[i - 1]'(by omega), P[i + 1]'(by omega), w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_lr, hne.1.symm]),
              Finset.card_pair hne.2.symm]
          exact hcard3 ▸ Finset.card_le_card hsub
        have hdeg_eq : (Finset.univ.filter (G₁.Adj (P[i]'(by omega)))).card =
            G₁.degree (P[i]'(by omega)) := by rw [← degSet_univ]; rfl
        have := hΔ (P[i]'(by omega)); omega
      -- Every neighbor of P[0] lies in P (else w :: P is longer!)
      have hstart_inP : ∀ w : V, G₁.Adj (P[0]'(by omega)) w → w ∈ P := by
        intro w hadj
        by_contra hwnot
        have hwU : w ∈ U := hcl _ (hPinU _ (List.getElem_mem _)) w hadj
        have hP' : IsPath (w :: P) := by
          refine ⟨List.nodup_cons.mpr ⟨hwnot, hPnd⟩, by simp, ?_, ?_⟩
          · intro v hv; simp at hv; rcases hv with rfl | hv
            · exact hwU
            · exact hPinU v hv
          · intro i hi; cases i with
            | zero => simpa using hadj.symm
            | succ i' => simpa using hPadj i' (by simp at hi; omega)
        have := hP_max (w :: P) hP'; simp [hPlen] at this
      -- Every neighbor of P[k - 1] lies in P (else P ++ [w] is longer!)
      have hend_inP : ∀ w : V, G₁.Adj (P[k - 1]'(by omega)) w → w ∈ P := by
        intro w hadj
        by_contra hwnot
        have hwU : w ∈ U := hcl _ (hPinU _ (List.getElem_mem _)) w hadj
        have hP' : IsPath (P ++ [w]) := by
          refine ⟨List.nodup_append.mpr ⟨hPnd, List.nodup_singleton w, fun a ha b hb heq => by
              simp at hb; subst hb; subst heq; exact hwnot ha⟩,
            by simp, ?_, ?_⟩
          · intro v hv; simp at hv; rcases hv with hv | rfl
            · exact hPinU v hv
            · exact hwU
          · intro i hi; rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < P.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hPadj i hlt
            · have hi_eq : i = k - 1 := by omega
              subst hi_eq
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simpa [show k - 1 + 1 - P.length = 0 by omega] using hadj
        have := hP_max (P ++ [w]) hP'; simp [hPlen] at this
      -- Hence P.toFinset is closed under G₁.Adj!
      have hP_closed : ∀ u ∈ P, ∀ w, G₁.Adj u w → w ∈ P := by
        intro u hu w hadj
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        by_cases hi0 : i = 0
        · subst hi0; exact hstart_inP w hadj
        · by_cases hik : i = k - 1
          · subst hik; exact hend_inP w hadj
          · rcases hint_only i (by omega) (by omega) w hadj with rfl | rfl <;> exact List.getElem_mem _
      -- And any edge (P[a], P[b]) with a < b has b = a + 1 or (a = 0 ∧ b = k - 1)!
      have hP_edges : ∀ a b (ha : a < k) (hb : b < k), a < b →
          G₁.Adj (P[a]'(by omega)) (P[b]'(by omega)) → b = a + 1 ∨ (a = 0 ∧ b = k - 1) := by
        intro a b ha hb hab hadj
        have hnd := List.nodup_iff_injective_getElem.mp hPnd
        by_cases ha0 : a = 0
        · subst ha0
          by_cases hbk : b = k - 1
          · exact Or.inr ⟨rfl, hbk⟩
          · rcases hint_only b (by omega) (by omega) (P[0]'(by omega)) hadj.symm with h1 | h2
            · have := congrArg Fin.val (hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨b - 1, by omega⟩) h1)
              dsimp only at this; left; omega
            · have := congrArg Fin.val (hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨b + 1, by omega⟩) h2)
              dsimp only at this; omega
        · rcases hint_only a (by omega) (by omega) (P[b]'(by omega)) hadj with h1 | h2
          · have := congrArg Fin.val (hnd (a₁ := ⟨b, by omega⟩) (a₂ := ⟨a - 1, by omega⟩) h1)
            dsimp only at this; omega
          · have := congrArg Fin.val (hnd (a₁ := ⟨b, by omega⟩) (a₂ := ⟨a + 1, by omega⟩) h2)
            dsimp only at this; left; omega
      -- Fold P via foldInv into Q of length k!
      let Q : List V := (List.finRange k).map (fun j => P[foldInv k j.1]'(by rw [hPlen]; exact foldInv_lt j.2))
      have hQ_len : Q.length = k := by simp [Q]
      have hQ_nd : Q.Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
        intro j₁ _ j₂ _ heq
        have hnd := List.nodup_iff_injective_getElem.mp hPnd
        have hidx : foldInv k j₁.1 = foldInv k j₂.1 :=
          congrArg Fin.val (hnd (a₁ := ⟨foldInv k j₁.1, by rw [hPlen]; exact foldInv_lt j₁.2⟩)
            (a₂ := ⟨foldInv k j₂.1, by rw [hPlen]; exact foldInv_lt j₂.2⟩) heq)
        have := congrArg (foldPos k) hidx
        rw [foldPos_foldInv j₁.2, foldPos_foldInv j₂.2] at this
        exact Fin.ext this
      have hQ_mem : ∀ v, v ∈ Q ↔ v ∈ P := by
        intro v
        simp only [Q, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact List.getElem_mem _
        · intro hv
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
          have hrk : r < k := by omega
          have hpos_lt : foldPos k r < k := by
            unfold foldPos; split_ifs <;> omega
          refine ⟨⟨foldPos k r, hpos_lt⟩, ?_⟩
          congr 1; exact foldInv_foldPos hrk
      have hQ_dist : ∀ i j (hi : i < Q.length) (hj : j < Q.length),
          G₁.Adj (Q[i]'hi) (Q[j]'hj) → i ≤ j + 2 ∧ j ≤ i + 2 := by
        intro i j hi hj hadj
        have hik : i < k := by omega
        have hjk : j < k := by omega
        have hQi : Q[i]'hi = P[foldInv k i]'(by rw [hPlen]; exact foldInv_lt hik) := by simp [Q]
        have hQj : Q[j]'hj = P[foldInv k j]'(by rw [hPlen]; exact foldInv_lt hjk) := by simp [Q]
        rw [hQi, hQj] at hadj
        let a := foldInv k i
        let b := foldInv k j
        have ha : a < k := foldInv_lt hik
        have hb : b < k := foldInv_lt hjk
        have hab_ne : a ≠ b := fun heq => by
          have : P[a]'(by omega) = P[b]'(by omega) := by congr 1
          exact G₁.loopless.irrefl _ (this ▸ hadj)
        by_cases hlt : a < b
        · have hstep := hP_edges a b ha hb hlt hadj
          have hd := foldPos_dist_le_two ha hb hstep
          rwa [foldPos_foldInv hik, foldPos_foldInv hjk] at hd
        · have hstep := hP_edges b a hb ha (by omega) hadj.symm
          have hd := foldPos_dist_le_two hb ha hstep
          rw [foldPos_foldInv hik, foldPos_foldInv hjk] at hd
          exact ⟨hd.2, hd.1⟩
      -- Recurse on U' = U \ P.toFinset!
      let U' := U \ P.toFinset
      have hPsub : P.toFinset ⊆ U := fun v hv => hPinU v (List.mem_toFinset.mp hv)
      have hU'_card : U'.card = m - k := by
        rw [Finset.card_sdiff_of_subset hPsub, List.toFinset_card_of_nodup hPnd, hU, hPlen]
      have hU'_cl : ∀ u ∈ U', ∀ w, G₁.Adj u w → w ∈ U' := by
        intro u hu w hadj
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨hcl u hu.1 w hadj, fun hw => hu.2 (List.mem_toFinset.mpr
          (hP_closed w (List.mem_toFinset.mp hw) u hadj.symm))⟩
      have hm_ge_k : k ≤ m := by
        have := Finset.card_le_card hPsub
        rw [List.toFinset_card_of_nodup hPnd, hU, hPlen] at this; exact this
      obtain ⟨L', hL'nd, hL'mem, hL'dist⟩ := ih (m - k) (by omega) U' hU'_card hU'_cl
      refine ⟨Q ++ L', ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hQ_nd, hL'nd, ?_⟩
        intro u hu v hv heq; subst heq
        have huP : u ∈ P := (hQ_mem u).mp hu
        have huU' : u ∈ U' := (hL'mem u).mp hv
        exact (Finset.mem_sdiff.mp huU').2 (List.mem_toFinset.mpr huP)
      · intro v
        simp only [List.mem_append, hQ_mem, hL'mem, U', Finset.mem_sdiff, List.mem_toFinset]
        exact ⟨fun h => by rcases h with h | h; exact hPinU v h; exact h.1,
          fun hv => by by_cases hp : v ∈ P; exact Or.inl hp; exact Or.inr ⟨hv, hp⟩⟩
      · intro i j hi hj hadj
        by_cases hiQ : i < Q.length
        · by_cases hjQ : j < Q.length
          · rw [List.getElem_append_left hiQ, List.getElem_append_left hjQ] at hadj
            exact hQ_dist i j hiQ hjQ hadj
          · exfalso
            rw [List.getElem_append_left hiQ, List.getElem_append_right (by omega)] at hadj
            have huP : Q[i]'hiQ ∈ P := (hQ_mem _).mp (List.getElem_mem hiQ)
            have hvP : L'[j - Q.length]'(by rw [List.length_append] at hj; omega) ∈ P :=
              hP_closed _ huP _ hadj
            have hvU' : L'[j - Q.length]'(by rw [List.length_append] at hj; omega) ∈ U' :=
              (hL'mem _).mp (List.getElem_mem _)
            exact (Finset.mem_sdiff.mp hvU').2 (List.mem_toFinset.mpr hvP)
        · by_cases hjQ : j < Q.length
          · exfalso
            rw [List.getElem_append_right (by omega), List.getElem_append_left hjQ] at hadj
            have hvP : Q[j]'hjQ ∈ P := (hQ_mem _).mp (List.getElem_mem hjQ)
            have huP : L'[i - Q.length]'(by rw [List.length_append] at hi; omega) ∈ P :=
              hP_closed _ hvP _ hadj.symm
            have huU' : L'[i - Q.length]'(by rw [List.length_append] at hi; omega) ∈ U' :=
              (hL'mem _).mp (List.getElem_mem _)
            exact (Finset.mem_sdiff.mp huU').2 (List.mem_toFinset.mpr huP)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hadj
            have hd := hL'dist (i - Q.length) (j - Q.length)
              (by rw [List.length_append] at hi; omega) (by rw [List.length_append] at hj; omega) hadj
            omega
  obtain ⟨L, hLnd, hLmem, hLdist⟩ := haux (Fintype.card V) Finset.univ Finset.card_univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hLlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hLnd]
    have : L.toFinset = Finset.univ := by ext v; simp [hLmem]
    rw [this, Finset.card_univ]
  exact ⟨L, hLnd, hLlen, hLdist⟩

end MaxDegTwoEmbedding

/-! ### Main Theorem: Aigner–Brandt (1993) -/

/-- **Aigner–Brandt Theorem (1993):** The Bollobás–Eldridge–Catlin packing conjecture holds
whenever `G₁.maxDegree ≤ 2`. -/
theorem aigner_brandt_maxDegree_le_two
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hΔ : G₁.maxDegree ≤ 2)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) :
    BollobasEldridgeCatlinConjecture.Packs G₁ G₂ := by
  let n := Fintype.card V
  have hdeg1_le : ∀ v : V, G₁.degree v ≤ G₁.maxDegree := fun v => G₁.degree_le_maxDegree v
  have hdeg2_le : ∀ v : V, G₂.degree v ≤ G₂.maxDegree := fun v => G₂.degree_le_maxDegree v
  have hcases : G₁.maxDegree = 0 ∨ G₁.maxDegree = 1 ∨ G₁.maxDegree = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · -- Case Δ(G₁) = 0: G₁ has no edges!
    refine ⟨Equiv.refl V, fun u v huv => ?_⟩
    exfalso
    have hpos : 0 < G₁.degree u := by
      rw [SimpleGraph.degree, Finset.card_pos]
      exact ⟨v, by simp [huv]⟩
    have := hdeg1_le u
    omega
  · -- Case Δ(G₁) = 1: pack matching of G₁ into near-perfect matching of complGraph G₂!
    let G := complGraph G₂
    have hdegG : ∀ v : V, n - 1 ≤ 2 * G.degree v := by
      intro v
      have hc := complGraph_degree_add G₂ v
      change G.degree v + G₂.degree v + 1 = n at hc
      have hv2 := hdeg2_le v
      rw [h1] at h
      omega
    obtain ⟨M, hM, hMlen⟩ := exists_near_perfect_matching G hdegG
    -- Extend M to a full Nodup listing S of V by appending the ≤ 1 remaining vertex
    let Rest := M.toFinsetᶜ.toList
    let S := M ++ Rest
    have hS_nd : S.Nodup := by
      refine List.nodup_append.mpr ⟨hM.1, M.toFinsetᶜ.nodup_toList, ?_⟩
      intro u hu v hv heq; subst heq
      rw [Finset.mem_toList] at hv
      exact (Finset.mem_compl.mp hv) (List.mem_toFinset.mpr hu)
    have hS_len : S.length = n := by
      simp only [S, Rest, List.length_append, Finset.length_toList]
      have h1 := Finset.card_add_card_compl M.toFinset
      rw [List.toFinset_card_of_nodup hM.1] at h1
      omega
    obtain ⟨L, hLnd, hLlen, hLadj⟩ := exists_matching_decomposition G₁ (fun v => by
      have := hdeg1_le v; omega)
    let σ := permOfLists L S hLnd hS_nd hLlen hS_len
    refine ⟨σ, fun u v huv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_of_nodup_length_eq_card hLnd hLlen u)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_of_nodup_length_eq_card hLnd hLlen v)
    obtain ⟨r, hr⟩ := hLadj i j hi hj huv
    have h2r1_ltM : 2 * r + 1 < M.length := by
      have hlt : 2 * r + 1 < n := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hMeven := hM.2.1
      omega
    have hσi : σ (L[i]'hi) = S[i]'(by omega) := permOfLists_apply hLnd hS_nd hLlen hS_len (by omega)
    have hσj : σ (L[j]'hj) = S[j]'(by omega) := permOfLists_apply hLnd hS_nd hLlen hS_len (by omega)
    rw [hσi, hσj]
    have hGadj : G.Adj (S[i]'(by omega)) (S[j]'(by omega)) := by
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [S]
        rw [List.getElem_append_left (by omega), List.getElem_append_left h2r1_ltM]
        exact hM.2.2 r h2r1_ltM
      · simp only [S]
        rw [List.getElem_append_left h2r1_ltM, List.getElem_append_left (by omega)]
        exact (hM.2.2 r h2r1_ltM).symm
    exact hGadj.2
  · -- Case Δ(G₁) = 2: Hamiltonian square-path in complGraph G₂ + distance-≤ 2 ordering of G₁!
    let G := complGraph G₂
    have hdegG : ∀ v : V, 2 * n ≤ 3 * G.degree v + 1 := by
      intro v
      have hc := complGraph_degree_add G₂ v
      change G.degree v + G₂.degree v + 1 = n at hc
      have hv2 := hdeg2_le v
      rw [h2] at h
      omega
    obtain ⟨S, hS_sp, hS_len⟩ := exists_hamiltonian_square_path G hdegG
    obtain ⟨L, hLnd, hLlen, hLdist⟩ := exists_dist_le_two_ordering G₁ (fun v => by
      have := hdeg1_le v; omega)
    let σ := permOfLists L S hLnd hS_sp.1 hLlen hS_len
    refine ⟨σ, fun u v huv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_of_nodup_length_eq_card hLnd hLlen u)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_of_nodup_length_eq_card hLnd hLlen v)
    have hσi : σ (L[i]'hi) = S[i]'(by omega) := permOfLists_apply hLnd hS_sp.1 hLlen hS_len (by omega)
    have hσj : σ (L[j]'hj) = S[j]'(by omega) := permOfLists_apply hLnd hS_sp.1 hLlen hS_len (by omega)
    rw [hσi, hσj]
    have hij_ne : i ≠ j := fun heq => G₁.loopless.irrefl _ (by subst heq; exact huv)
    have hd := hLdist i j hi hj huv
    have hGadj : G.Adj (S[i]'(by omega)) (S[j]'(by omega)) :=
      hS_sp.adj_of_dist_le_two (by omega) (by omega) hij_ne hd.1 hd.2
    exact hGadj.2

end AignerBrandt
