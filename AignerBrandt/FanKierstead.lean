module

public import AignerBrandt.Lemmas7to11

/-!
# Fan–Kierstead (1996) Main Theorem (Section 3)

Proves the main theorem of Fan and Kierstead, *Hamiltonian Square-Paths*,
J. Combin. Theory Ser. B 67 (1996), 167–182:

> If `G` is a finite simple graph on `n` vertices such that `3 * G.degree v + 1 ≥ 2 * n`
> for every vertex `v`, then `G` contains a Hamiltonian square-path (`SquarePath G S`
> with `S.length = n`).
-/

@[expose] public section

open SimpleGraph

namespace AignerBrandt

/-! ### Induced Subgraphs and Sequence Degree Helpers -/

section SubGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Induced subgraph of `G` on a `Finset` `H ⊆ V`. -/
def subGraph (H : Finset V) : SimpleGraph {v : V // v ∈ H} where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl u.1 h⟩

instance subGraph_decidableRel [DecidableRel G.Adj] (H : Finset V) :
    DecidableRel (subGraph G H).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

lemma subGraph_degree [DecidableRel G.Adj] [DecidableEq V]
    (H : Finset V) (u : {v : V // v ∈ H}) :
    (subGraph G H).degree u = degSet G u.1 H := by
  rw [SimpleGraph.degree]
  unfold degSet
  apply Finset.card_bij (fun w _ => w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_filter] at hv
    exact ⟨⟨v, hv.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv.2, rfl⟩

lemma SquarePath.of_subGraph {H : Finset V} {P : List {v : V // v ∈ H}}
    (hP : SquarePath (subGraph G H) P) : SquarePath G (P.map Subtype.val) := by
  refine ⟨hP.1.map Subtype.val_injective, ?_, ?_⟩
  · intro i hi
    rw [List.length_map] at hi
    simpa [subGraph] using hP.2.1 i hi
  · intro i hi
    rw [List.length_map] at hi
    simpa [subGraph] using hP.2.2 i hi

end SubGraph

section SeqBounds

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- If `x` is never adjacent to two consecutive vertices of a `Nodup` list `L`,
then `2 * degList G x L ≤ L.length + 1`. -/
lemma degList_le_half_add_one (x : V) :
    ∀ (L : List V), L.Nodup →
      (∀ i, ∀ (_hi : i + 1 < L.length), ¬ (G.Adj x (L[i]'(by omega)) ∧ G.Adj x (L[i + 1]'(by omega)))) →
      2 * degList G x L ≤ L.length + 1 := by
  intro L
  match L with
  | [] => intro _ _; simp [degList_nil]
  | [a] =>
    intro _ _
    rw [degList_singleton]; split_ifs <;> simp
  | a :: b :: rest =>
    intro hnd hno
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, hnd_br⟩
    rw [List.nodup_cons] at hnd_br
    rcases hnd_br with ⟨hb_not, hnd_r⟩
    have h0 : ¬ (G.Adj x a ∧ G.Adj x b) := hno 0 (by simp)
    have hrest := degList_le_half_add_one x rest hnd_r (fun i hi => by
      have := hno (i + 2) (by simp; omega)
      simpa using this)
    rw [degList_cons G x _ ha_not, degList_cons G x _ hb_not]
    simp only [List.length_cons]
    by_cases ha : G.Adj x a
    · have hb : ¬ G.Adj x b := fun h => h0 ⟨ha, h⟩
      simp only [ha, hb, ↓reduceIte]; omega
    · simp only [ha, ↓reduceIte]; split_ifs <;> omega

/-- If every consecutive pair `{L[i], L[i + 1]}` of a `Nodup` list `L` has
`degEdge G u v {L[i], L[i + 1]} ≤ 3`, then `2 * degEdge G u v L.toFinset ≤ 3 * L.length + 1`. -/
lemma degEdge_le_three_halves (u v : V) :
    ∀ (L : List V), L.Nodup →
      (∀ i, ∀ (_hi : i + 1 < L.length),
        degEdge G u v {L[i]'(by omega), L[i + 1]'(by omega)} ≤ 3) →
      2 * degEdge G u v L.toFinset ≤ 3 * L.length + 1 := by
  intro L
  match L with
  | [] => intro _ _; simp [degEdge, degSet]
  | [a] =>
    intro _ _
    have hle := degEdge_singleton_le_two G u v a
    simpa using Nat.mul_le_mul_left 2 hle
  | a :: b :: rest =>
    intro hnd hno
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, hnd_br⟩
    rw [List.nodup_cons] at hnd_br
    rcases hnd_br with ⟨hb_not, hnd_r⟩
    have h0 : degEdge G u v {a, b} ≤ 3 := hno 0 (by simp)
    have hrest := degEdge_le_three_halves u v rest hnd_r (fun i hi => by
      have := hno (i + 2) (by simp; omega)
      simpa using this)
    have hdisj : Disjoint ({a, b} : Finset V) rest.toFinset := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rw [List.mem_toFinset] at hw2
      rcases hw1 with rfl | rfl
      · exact ha_not (List.mem_cons_of_mem b hw2)
      · exact hb_not hw2
    have hset : (a :: b :: rest).toFinset = {a, b} ∪ rest.toFinset := by
      ext w; simp
    rw [hset, degEdge_union_disjoint G u v hdisj]
    simp only [List.length_cons]
    omega

/-- Summing `degList` over `k` consecutive length-3 blocks. -/
lemma degList_blocks_le (x : V) {S : List V} (hnd : S.Nodup) (a : ℕ) :
    ∀ k, (∀ j < k, degList G x (seg S (a + 3 * j) 3) ≤ 1) →
      degList G x (seg S a (3 * k)) ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [seg, degList_nil]
  | succ k ih =>
    intro hblk
    have hprev := ih (fun j hj => hblk j (Nat.lt_succ_of_lt hj))
    have hlast := hblk k (Nat.lt_succ_self k)
    have hEq : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [hEq, degList_seg_add G x hnd a (3 * k) 3]
    omega

/-- `seg S.reverse (3 * j) 3` and `seg S (S.length - 3 * (j + 1)) 3` have the same vertex set. -/
lemma seg_reverse_toFinset_three {S : List V} {j : ℕ} (hj : 3 * (j + 1) ≤ S.length) :
    (seg S.reverse (3 * j) 3).toFinset = (seg S (S.length - 3 * (j + 1)) 3).toFinset := by
  ext v
  simp only [List.mem_toFinset]
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi3 : i < 3 := by rw [seg_length (by simp; omega)] at hi; exact hi
    rw [seg_getElem, List.getElem_reverse]
    have hEq : S[S.length - 1 - (3 * j + i)]'(by omega) =
        (seg S (S.length - 3 * (j + 1)) 3)[2 - i]'(by rw [seg_length (by omega)]; omega) := by
      rw [seg_getElem]; congr 1; omega
    rw [hEq]; exact List.getElem_mem _
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi3 : i < 3 := by rw [seg_length (by omega)] at hi; exact hi
    rw [seg_getElem]
    have hEq : S[S.length - 3 * (j + 1) + i]'(by omega) =
        (seg S.reverse (3 * j) 3)[2 - i]'(by rw [seg_length (by simp; omega)]; omega) := by
      rw [seg_getElem, List.getElem_reverse]; congr 1; omega
    rw [hEq]; exact List.getElem_mem _

end SeqBounds

/-! ### Main Theorem: Fan–Kierstead (1996) -/

/-- Final contradiction of Fan–Kierstead Section 3 given a consecutive pair (w₁, w₂) in M
fully joined to (u₁, u₂). -/
private lemma fan_kierstead_pair_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hcard : Fintype.card V = n) (hdeg : ∀ v : V, 2 * n ≤ 3 * G.degree v + 1)
    {S S₀ : List V} (hS₀ : IsOptimal G S₀)
    (hS₀_len : S₀.length = S.length) (hS₀_set : S₀.toFinset = S.toFinset)
    (h36₀ : ∀ x ∈ S.toFinsetᶜ, ∀ j, ∀ (_hj : j + 1 < S.length),
      ¬ (G.Adj x (S₀[j]'(by omega)) ∧ G.Adj x (S₀[j + 1]'(by omega))))
    {t m l : ℕ} (hm_def : m = 3 * t) (hl_def : l = S.length - m - 3)
    (hl_ge3 : 3 ≤ l) (h2l_ge : S.length - 3 ≤ 2 * l) (hl1h_gt : S.length < l + 1 + S.toFinsetᶜ.card)
    (h310 : n + 1 + 6 * t ≤ 3 * S.toFinsetᶜ.card) (hm_ge4 : 4 ≤ m)
    {P : List V} (hP_len : P.length = S.toFinsetᶜ.card)
    (hP_disj : ∀ v ∈ P, v ∉ S₀)
    (hW_tail_sp : SquarePath G (S₀[m + 1]'(by omega) :: S₀[m]'(by omega) :: S₀[m + 2]'(by omega) :: P))
    (hS_part : ∀ a b : V, degEdge G a b S.toFinset =
      degEdge G a b (seg S₀ 0 m).toFinset + degEdge G a b (seg S₀ m 3).toFinset +
      degEdge G a b (S₀.drop (m + 3)).toFinset)
    {i : ℕ} (hi : i + 1 < m)
    (hu1w1 : G.Adj (S₀[m]'(by omega)) (S₀[i]'(by omega)))
    (hu2w1 : G.Adj (S₀[m + 1]'(by omega)) (S₀[i]'(by omega)))
    (hu1w2 : G.Adj (S₀[m]'(by omega)) (S₀[i + 1]'(by omega)))
    (hu2w2 : G.Adj (S₀[m + 1]'(by omega)) (S₀[i + 1]'(by omega))) : False := by
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := by
    rw [← hS₀_set, List.toFinset_card_of_nodup hS₀.1.1, hS₀_len]
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    rw [hcard] at this
    change S.toFinset.card + h = n at this; omega
  change s < l + 1 + h at hl1h_gt
  change n + 1 + 6 * t ≤ 3 * h at h310
  change s - 3 ≤ 2 * l at h2l_ge
  let u₁ := S₀[m]'(by omega)
  let u₂ := S₀[m + 1]'(by omega)
  let u₃ := S₀[m + 2]'(by omega)
  let W_tail := u₂ :: u₁ :: u₃ :: P
  have hW_tail_len : W_tail.length = h + 3 := by simp [W_tail, hP_len]; rfl
  let L := S₀.drop (m + 3)
  have hL_len : L.length = l := by simp [L, hl_def, hS₀_len]; omega
  have hL_sp : SquarePath G L := hS₀.1.drop (m + 3)
  let M := seg S₀ 0 m
  let T := seg S₀ m 3
  have hM_len : M.length = m := seg_length (by omega)
  have hndS₀ := List.nodup_iff_injective_getElem.mp hS₀.1.1
  have hneS₀ : ∀ (a b : ℕ) (ha : a < s) (hb : b < s), a ≠ b →
      S₀[a]'(by omega) ≠ S₀[b]'(by omega) :=
    fun a b ha hb hne heq => hne (congrArg Fin.val (hndS₀ (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) heq))
  let w₁ := S₀[i]'(by omega)
  let w₂ := S₀[i + 1]'(by omega)
  have hw12 : G.Adj w₁ w₂ := hS₀.1.adj_dist1 (i := i) (by omega)
  have hw1_notL : w₁ ∉ L := by
    intro hm; obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
    simp only [L, List.length_drop, List.getElem_drop] at hk heq
    exact hneS₀ i (m + 3 + k) (by omega) (by omega) (by omega) heq.symm
  have hw2_notL : w₂ ∉ L := by
    intro hm; obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
    simp only [L, List.length_drop, List.getElem_drop] at hk heq
    exact hneS₀ (i + 1) (m + 3 + k) (by omega) (by omega) (by omega) heq.symm
  -- Both w₁ :: w₂ :: W_tail and w₂ :: w₁ :: W_tail are SquarePaths of length h + 5!
  have hdisj_wW : ∀ w, (w = w₁ ∨ w = w₂) → w ∉ W_tail := by
    intro w hw hm
    simp only [W_tail, List.mem_cons] at hm
    rcases hw with rfl | rfl <;> rcases hm with h | h | h | h
    · exact hneS₀ i (m + 1) (by omega) (by omega) (by omega) h
    · exact hneS₀ i m (by omega) (by omega) (by omega) h
    · exact hneS₀ i (m + 2) (by omega) (by omega) (by omega) h
    · exact hP_disj w₁ h (List.getElem_mem _)
    · exact hneS₀ (i + 1) (m + 1) (by omega) (by omega) (by omega) h
    · exact hneS₀ (i + 1) m (by omega) (by omega) (by omega) h
    · exact hneS₀ (i + 1) (m + 2) (by omega) (by omega) (by omega) h
    · exact hP_disj w₂ h (List.getElem_mem _)
  have hW12_sp : SquarePath G (w₁ :: w₂ :: W_tail) := by
    have h2W : SquarePath G (w₂ :: W_tail) := by
      apply SquarePath.cons hW_tail_sp (hdisj_wW w₂ (Or.inr rfl))
      · intro _; exact hu2w2.symm
      · intro _; exact hu1w2.symm
    apply SquarePath.cons h2W
    · simp only [List.mem_cons, not_or]
      exact ⟨hw12.ne, hdisj_wW w₁ (Or.inl rfl)⟩
    · intro _; exact hw12
    · intro _; exact hu2w1.symm
  have hW21_sp : SquarePath G (w₂ :: w₁ :: W_tail) := by
    have h1W : SquarePath G (w₁ :: W_tail) := by
      apply SquarePath.cons hW_tail_sp (hdisj_wW w₁ (Or.inl rfl))
      · intro _; exact hu2w1.symm
      · intro _; exact hu1w1.symm
    apply SquarePath.cons h1W
    · simp only [List.mem_cons, not_or]
      exact ⟨hw12.ne', hdisj_wW w₂ (Or.inr rfl)⟩
    · intro _; exact hw12.symm
    · intro _; exact hu2w2.symm
  -- Apply Lemma 8 on L and (w₁, w₂) to get degEdge G w₁ w₂ L.toFinset ≤ l + 1!
  have hno_att_L : ∀ (Q : List V), (∀ v ∈ Q, v ∈ L) → l + 2 ≤ 2 * Q.length →
      ¬ SquarePath G (Q ++ [w₁, w₂]) ∧ ¬ SquarePath G (Q ++ [w₂, w₁]) := by
    intro Q hQL hQlong
    have hQ2 : 2 ≤ Q.length := by omega
    have hQ_disj_W : ∀ v ∈ Q, v ∉ W_tail := by
      intro v hvQ hvW
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (hQL v hvQ)
      simp only [L, List.length_drop, List.getElem_drop] at hk heq
      simp only [W_tail, List.mem_cons] at hvW
      rcases hvW with rfl | rfl | rfl | hvP
      · exact hneS₀ (m + 3 + k) (m + 1) (by omega) (by omega) (by omega) heq
      · exact hneS₀ (m + 3 + k) m (by omega) (by omega) (by omega) heq
      · exact hneS₀ (m + 3 + k) (m + 2) (by omega) (by omega) (by omega) heq
      · exact hP_disj v hvP (heq ▸ List.getElem_mem _)
    constructor
    · intro hQw
      have hQ_sp : SquarePath G Q := by have := hQw.seg 0 Q.length; simpa [seg] using this
      have hfull : SquarePath G (Q ++ (w₁ :: w₂ :: W_tail)) := by
        apply SquarePath.append hQ_sp hW12_sp
        · intro v hvQ hvR
          simp only [List.mem_cons] at hvR
          rcases hvR with rfl | rfl | hvW
          · exact hw1_notL (hQL w₁ hvQ)
          · exact hw2_notL (hQL w₂ hvQ)
          · exact hQ_disj_W v hvQ hvW
        · intro _ _
          have h1 := hQw.adj_dist1 (i := Q.length - 1) (by simp)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
          simpa [show Q.length - 1 + 1 - Q.length = 0 by omega] using h1
        · intro _ _
          have h2 := hQw.adj_dist2 (i := Q.length - 2) (by simp; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
          simpa [show Q.length - 2 + 2 - Q.length = 0 by omega] using h2
        · intro _ _
          have h2 := hQw.adj_dist2 (i := Q.length - 1) (by simp; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
          simpa [show Q.length - 1 + 2 - Q.length = 1 by omega] using h2
      have hle := (hS₀.2 _ hfull).length_le
      simp only [List.length_append, List.length_cons, hW_tail_len] at hle
      omega
    · intro hQw
      have hQ_sp : SquarePath G Q := by have := hQw.seg 0 Q.length; simpa [seg] using this
      have hfull : SquarePath G (Q ++ (w₂ :: w₁ :: W_tail)) := by
        apply SquarePath.append hQ_sp hW21_sp
        · intro v hvQ hvR
          simp only [List.mem_cons] at hvR
          rcases hvR with rfl | rfl | hvW
          · exact hw2_notL (hQL w₂ hvQ)
          · exact hw1_notL (hQL w₁ hvQ)
          · exact hQ_disj_W v hvQ hvW
        · intro _ _
          have h1 := hQw.adj_dist1 (i := Q.length - 1) (by simp)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
          simpa [show Q.length - 1 + 1 - Q.length = 0 by omega] using h1
        · intro _ _
          have h2 := hQw.adj_dist2 (i := Q.length - 2) (by simp; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
          simpa [show Q.length - 2 + 2 - Q.length = 0 by omega] using h2
        · intro _ _
          have h2 := hQw.adj_dist2 (i := Q.length - 1) (by simp; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
          simpa [show Q.length - 1 + 2 - Q.length = 1 by omega] using h2
      have hle := (hS₀.2 _ hfull).length_le
      simp only [List.length_append, List.length_cons, hW_tail_len] at hle
      omega
  have hdeg_w_L : degEdge G w₁ w₂ L.toFinset ≤ l + 1 := by
    have h8 := (lemma8 G hL_sp hw1_notL hw2_notL hw12
      (fun k hk h2k => hno_att_L (L.take k) (fun _ hv => List.mem_of_mem_take hv)
        (by simp [hL_len]; omega))
      (fun j hj h2j => hno_att_L (L.drop j).reverse
        (fun _ hv => List.mem_of_mem_drop (List.mem_reverse.mp hv))
        (by simp [hL_len]; omega))).1
    rwa [hL_len] at h8
  have hdeg_w_M : degEdge G w₁ w₂ M.toFinset ≤ 2 * (m - 1) := by
    have hM_card : M.toFinset.card = m := by
      rw [List.toFinset_card_of_nodup (seg_nodup hS₀.1.1 _ _), hM_len]
    have hw1M : w₁ ∈ M.toFinset := List.mem_toFinset.mpr (by
      have : w₁ = M[i]'(by rw [hM_len]; omega) := by simp [M, w₁, seg_getElem]
      rw [this]; exact List.getElem_mem _)
    have hw2M : w₂ ∈ M.toFinset := List.mem_toFinset.mpr (by
      have : w₂ = M[i + 1]'(by rw [hM_len]; omega) := by simp [M, w₂, seg_getElem]
      rw [this]; exact List.getElem_mem _)
    unfold degEdge
    have h1 := degSet_le_card_sub_one G hw1M
    have h2 := degSet_le_card_sub_one G hw2M
    omega
  have hdeg_w_T : degEdge G w₁ w₂ T.toFinset ≤ 6 := by
    have hT_card : T.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup (seg_nodup hS₀.1.1 _ _), seg_length (by omega)]
    unfold degEdge
    have h1 := (degSet_le_card G w₁ T.toFinset).trans (le_of_eq hT_card)
    have h2 := (degSet_le_card G w₂ T.toFinset).trans (le_of_eq hT_card)
    omega
  have hdeg_w_H : degEdge G w₁ w₂ H ≤ h := by
    have hsum : degEdge G w₁ w₂ H = ∑ v ∈ H, degEdge G w₁ w₂ {v} := by
      simp only [degEdge, degSet, Finset.card_filter, Finset.sum_singleton, ← Finset.sum_add_distrib]
    rw [hsum]
    calc ∑ v ∈ H, degEdge G w₁ w₂ {v}
        ≤ ∑ _v ∈ H, 1 := finset_sum_le_sum (fun v hv => by
          rw [degEdge_singleton]
          by_cases h1 : G.Adj w₁ v
          · have h2 : ¬ G.Adj w₂ v := fun h => h36₀ v hv i (by omega) ⟨h1.symm, h.symm⟩
            simp [h1, h2]
          · simp [h1]; split_ifs <;> omega)
      _ = h := by simp [h]
  have hdw1 := hdeg w₁
  have hdw2 := hdeg w₂
  have hcw := degEdge_compl_add G w₁ w₂ S.toFinset
  change degEdge G w₁ w₂ S.toFinset + degEdge G w₁ w₂ H = G.degree w₁ + G.degree w₂ at hcw
  have hpartw := hS_part w₁ w₂
  change degEdge G w₁ w₂ S.toFinset = degEdge G w₁ w₂ M.toFinset + degEdge G w₁ w₂ T.toFinset +
    degEdge G w₁ w₂ L.toFinset at hpartw
  -- Now 4 * m + 5 ≤ n ≤ 3 * m + 8 forces m ≤ 3, contradicting 4 ≤ m!
  omega

/-- Fan–Kierstead Section 3 (s ≥ 6): optimal square-path cannot leave a nonempty H = Sᶜ. -/
private lemma fan_kierstead_large_s {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hcard : Fintype.card V = n) (hdeg : ∀ v : V, 2 * n ≤ 3 * G.degree v + 1)
    {S : List V} (hS : IsOptimal G S)
    (hh_pos : 1 ≤ S.toFinsetᶜ.card) (hh_ge3 : 3 ≤ S.toFinsetᶜ.card)
    (hs_ge6 : 6 ≤ S.length) (h34 : n + 1 ≤ 3 * S.toFinsetᶜ.card)
    (h33 : ∀ x ∈ S.toFinsetᶜ, ∀ y ∈ S.toFinsetᶜ, G.Adj x y →
      ∃ P : List V, SquarePath G P ∧ StartsAt P x y ∧ P.length = S.toFinsetᶜ.card ∧
        ∀ v, v ∈ P ↔ v ∈ S.toFinsetᶜ)
    (h35 : ∀ x ∈ S.toFinsetᶜ, ∀ u ∈ S, G.Adj x u → (commonNbrs G x u S.toFinsetᶜ).Nonempty)
    (h36 : ∀ x ∈ S.toFinsetᶜ, ∀ i, ∀ (_hi : i + 1 < S.length),
      ¬ (G.Adj x (S[i]'(by omega)) ∧ G.Adj x (S[i + 1]'(by omega))))
    (h37 : S.toFinsetᶜ.card + 1 ≤ S.length) : False := by
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    rw [hcard] at this
    change S.toFinset.card + h = n at this; omega
  change 1 ≤ h at hh_pos
  change 3 ≤ h at hh_ge3
  change 6 ≤ s at hs_ge6
  change n + 1 ≤ 3 * h at h34
  change h + 1 ≤ s at h37
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  -- (3.8): Maximize t + t' for GoodBlocks S t t'
  let GoodBlocks : List V → ℕ → ℕ → Prop := fun L a b =>
    3 * (a + b) ≤ L.length ∧
    (∀ j < a, ∀ x ∈ H, degList G x (seg L (3 * j) 3) ≤ 1) ∧
    (∀ j < b, ∀ x ∈ H, degList G x (seg L (L.length - 3 * (j + 1)) 3) ≤ 1)
  have hGB_rev : ∀ a b, GoodBlocks S a b ↔ GoodBlocks S.reverse b a := by
    intro a b
    constructor
    · rintro ⟨hlen, hL, hR⟩
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro j hj x hx
        have hset := seg_reverse_toFinset_three (S := S) (j := j) (by omega)
        have := hR j hj x hx
        unfold degList at this ⊢; rwa [hset]
      · intro j hj x hx
        have hset := seg_reverse_toFinset_three (S := S.reverse) (j := j) (by simp; omega)
        rw [List.reverse_reverse, List.length_reverse] at hset
        have := hL j hj x hx
        unfold degList at this ⊢
        rw [List.length_reverse, ← hset]; exact this
    · rintro ⟨hlen, hL, hR⟩
      rw [List.length_reverse] at hlen
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj x hx
        have hset := seg_reverse_toFinset_three (S := S.reverse) (j := j) (by simp; omega)
        rw [List.reverse_reverse, List.length_reverse] at hset
        have := hR j hj x hx
        rw [List.length_reverse] at this
        unfold degList at this ⊢; rwa [hset]
      · intro j hj x hx
        have hset := seg_reverse_toFinset_three (S := S) (j := j) (by omega)
        have := hL j hj x hx
        unfold degList at this ⊢; rwa [← hset]
  classical
  let ks := (Finset.range (s + 1)).filter (fun k => ∃ a b, a + b = k ∧ GoodBlocks S a b)
  have hks_ne : ks.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), 0, 0, rfl, by simp [GoodBlocks]⟩⟩
  obtain ⟨kmax, hk_mem, hk_max⟩ := ks.exists_max_image id hks_ne
  rcases (Finset.mem_filter.mp hk_mem).2 with ⟨ta, tb, htab, hGB_ab⟩
  have hGB_max : ∀ a b, GoodBlocks S a b → a + b ≤ ta + tb := fun a b hab => by
    have hmem : a + b ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have h1 : 3 * (a + b) ≤ s := hab.1; omega), a, b, rfl, hab⟩
    have := hk_max (a + b) hmem
    change a + b ≤ kmax at this; omega
  -- Orient S₀ (either S or S.reverse) so that t ≤ t' and GoodBlocks S₀ t t' is maximal!
  have hex_oriented : ∃ (S₀ : List V) (t t' : ℕ),
      IsOptimal G S₀ ∧ ∃ (_hS₀_len : S₀.length = s), S₀.toFinset = S.toFinset ∧
      (∀ x ∈ H, ∀ i, ∀ (_hi : i + 1 < s),
        ¬ (G.Adj x (S₀[i]'(by omega)) ∧ G.Adj x (S₀[i + 1]'(by omega)))) ∧
      t ≤ t' ∧ GoodBlocks S₀ t t' ∧ ¬ GoodBlocks S₀ (t + 1) t' := by
    by_cases hle : ta ≤ tb
    · exact ⟨S, ta, tb, hS, rfl, rfl, h36, hle, hGB_ab, fun h => by have := hGB_max _ _ h; omega⟩
    · refine ⟨S.reverse, tb, ta, hS.reverse, by simp [s], by simp, ?_, by omega,
        (hGB_rev ta tb).mp hGB_ab, fun h => ?_⟩
      · intro x hx i hi ⟨h1, h2⟩
        rw [List.getElem_reverse] at h1 h2
        have h1' : G.Adj x (S[s - 1 - (i + 1) + 1]'(by omega)) := by
          have hEq : S[s - 1 - (i + 1) + 1]'(by omega) = S[s - 1 - i]'(by omega) := by congr 1; omega
          rw [hEq]; exact h1
        exact h36 x hx (s - 1 - (i + 1)) (by omega) ⟨h2, h1'⟩
      · have := hGB_max ta (tb + 1) ((hGB_rev ta (tb + 1)).mpr h); omega
  rcases hex_oriented with ⟨S₀, t, t', hS₀, hS₀_len, hS₀_set, h36₀, htt', hGB₀, hGB₀_not⟩
  have hmemH₀ : ∀ v, v ∈ H ↔ v ∉ S₀ := fun v => by
    rw [← List.mem_toFinset, hS₀_set, List.mem_toFinset]; exact hmemH v
  rcases hGB₀ with ⟨h3tt', hL_blk, hR_blk⟩
  let r := s - 3 * t - 3 * t'
  -- (3.9): 2 * n - 4 * h + 1 ≤ r, hence 3 ≤ r
  have h39 : 2 * n - 4 * h + 1 ≤ r := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hh_pos
    have htot : degList G v S₀ = degList G v (seg S₀ 0 (3 * t)) +
        degList G v (seg S₀ (3 * t) r) +
        degList G v (seg S₀ (3 * t + r) (3 * t')) := by
      have h1 : degList G v S₀ = degList G v (seg S₀ 0 (3 * t + r + 3 * t')) := by
        have : 3 * t + r + 3 * t' = S₀.length := by omega
        rw [this, seg_zero_full]
      rw [h1, degList_seg_add G v hS₀.1.1 0 (3 * t + r) (3 * t'),
        degList_seg_add G v hS₀.1.1 0 (3 * t) r]
      simp
    have hdL : degList G v (seg S₀ 0 (3 * t)) ≤ t :=
      degList_blocks_le G v hS₀.1.1 0 t (fun j hj => by simpa using hL_blk j hj v hv)
    have hdR : degList G v (seg S₀ (3 * t + r) (3 * t')) ≤ t' := by
      apply degList_blocks_le G v hS₀.1.1 (3 * t + r) t'
      intro j hj
      have hidx : 3 * t + r + 3 * j = S₀.length - 3 * (t' - 1 - j + 1) := by omega
      rw [hidx]
      exact hR_blk (t' - 1 - j) (by omega) v hv
    have hdM : 2 * degList G v (seg S₀ (3 * t) r) ≤ r + 1 := by
      have hlenR : (seg S₀ (3 * t) r).length = r := seg_length (by omega)
      have h := degList_le_half_add_one G v (seg S₀ (3 * t) r) (seg_nodup hS₀.1.1 _ _)
        (fun i hi => by
          rw [seg_getElem, seg_getElem]
          have hEq : S₀[3 * t + (i + 1)]'(by omega) = S₀[(3 * t + i) + 1]'(by omega) := rfl
          rw [hEq]
          exact h36₀ v hv (3 * t + i) (by omega))
      rwa [hlenR] at h
    have hdv := hdeg v
    have hdvH := degSet_le_card_sub_one G hv
    have hc := degSet_compl_add G v S.toFinset
    change degSet G v S.toFinset + degSet G v H = G.degree v at hc
    have hdvS : degList G v S₀ = degSet G v S.toFinset := by unfold degList; rw [hS₀_set]
    omega
  have hr_ge3 : 3 ≤ r := by omega
  -- By maximality of GoodBlocks S₀ t t', ∃ x ∈ H adjacent to S₀[3*t] and S₀[3*t + 2]!
  have hex_x : ∃ x ∈ H, G.Adj x (S₀[3 * t]'(by omega)) ∧ G.Adj x (S₀[3 * t + 2]'(by omega)) := by
    have hex_ge2 : ∃ x ∈ H, 2 ≤ degList G x (seg S₀ (3 * t) 3) := by
      by_contra hnone; push Not at hnone
      apply hGB₀_not
      refine ⟨by omega, fun j hj x hx => ?_, hR_blk⟩
      by_cases hlt : j < t
      · exact hL_blk j hlt x hx
      · have hj_eq : j = t := by omega
        subst hj_eq
        have := hnone x hx; omega
    rcases hex_ge2 with ⟨x, hx, hge2⟩
    have hseg3 : seg S₀ (3 * t) 3 =
        [S₀[3 * t]'(by omega), S₀[3 * t + 1]'(by omega), S₀[3 * t + 2]'(by omega)] := by
      apply List.ext_getElem (by rw [seg_length (by omega)]; rfl)
      intro i h1 h2
      rw [seg_getElem]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h2; omega
      rcases this with rfl | rfl | rfl <;> simp
    have hnd3 : (seg S₀ (3 * t) 3).Nodup := seg_nodup hS₀.1.1 _ _
    rw [hseg3] at hge2 hnd3
    rw [List.nodup_cons] at hnd3; rcases hnd3 with ⟨hn0, hnd3⟩
    rw [List.nodup_cons] at hnd3; rcases hnd3 with ⟨hn1, _⟩
    rw [degList_cons G x _ hn0, degList_cons G x _ hn1, degList_singleton] at hge2
    have hno01 := h36₀ x hx (3 * t) (by omega)
    have hno12 := h36₀ x hx (3 * t + 1) (by omega)
    have hx1 : ¬ G.Adj x (S₀[3 * t + 1]'(by omega)) := by
      intro h1
      have h0 : ¬ G.Adj x (S₀[3 * t]'(by omega)) := fun h => hno01 ⟨h, h1⟩
      have h2 : ¬ G.Adj x (S₀[3 * t + 2]'(by omega)) := fun h => hno12 ⟨h1, h⟩
      simp only [h0, h1, h2, ↓reduceIte] at hge2; omega
    simp only [hx1, ↓reduceIte] at hge2
    have h0 : G.Adj x (S₀[3 * t]'(by omega)) := by
      by_contra hc; simp only [hc, ↓reduceIte] at hge2; split_ifs at hge2 <;> omega
    have h2 : G.Adj x (S₀[3 * t + 2]'(by omega)) := by
      by_contra hc; simp only [h0, hc, ↓reduceIte] at hge2; omega
    exact ⟨x, hx, h0, h2⟩
  rcases hex_x with ⟨x, hx, hxu1, hxu3⟩
  -- (3.10): n + 1 + 6 * t ≤ 3 * h
  have h310 : n + 1 + 6 * t ≤ 3 * h := by omega
  let m := 3 * t
  let l := s - m - 3
  have hl_ge3 : 3 ≤ l := by omega
  have h2l_ge : s - 3 ≤ 2 * l := by omega
  have hl1h_gt : s < l + 1 + h := by omega
  let u₁ := S₀[m]'(by omega)
  let u₂ := S₀[m + 1]'(by omega)
  let u₃ := S₀[m + 2]'(by omega)
  have hndS₀ := List.nodup_iff_injective_getElem.mp hS₀.1.1
  have hneS₀ : ∀ (i j : ℕ) (hi : i < s) (hj : j < s), i ≠ j →
      S₀[i]'(by omega) ≠ S₀[j]'(by omega) :=
    fun i j hi hj hne heq => hne (congrArg Fin.val (hndS₀ (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq))
  -- Pick y ∈ N_H(x, u₃) and Ham sq-path P of H starting at (x, y)
  obtain ⟨y, hy⟩ := h35 x hx u₃ (by rw [← List.mem_toFinset, ← hS₀_set, List.mem_toFinset]; exact List.getElem_mem _) hxu3
  simp only [commonNbrs, Finset.mem_filter] at hy
  obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 x hx y hy.1 hy.2.1
  change P.length = h at hP_len
  have hP_disj : ∀ v ∈ P, v ∉ S₀ := fun v hv => (hmemH₀ v).mp ((hP_mem v).mp hv)
  -- W_tail = u₂ :: u₁ :: u₃ :: P is a SquarePath of length h + 3!
  let W_tail := u₂ :: u₁ :: u₃ :: P
  have hW_tail_sp : SquarePath G W_tail := by
    have h3P : SquarePath G (u₃ :: P) := by
      apply SquarePath.cons hP_sp (fun hm => hP_disj u₃ hm (List.getElem_mem _))
      · intro _; rw [hP_st.2.1]; exact hxu3.symm
      · intro _; rw [hP_st.2.2]; exact hy.2.2
    have h13P : SquarePath G (u₁ :: u₃ :: P) := by
      apply SquarePath.cons h3P
      · simp only [List.mem_cons, not_or]
        exact ⟨hneS₀ m (m + 2) (by omega) (by omega) (by omega), fun hm => hP_disj u₁ hm (List.getElem_mem _)⟩
      · intro _; exact hS₀.1.adj_dist2 (i := m) (by omega)
      · intro _; simp only [List.getElem_cons_succ, hP_st.2.1]; exact hxu1.symm
    apply SquarePath.cons h13P
    · simp only [List.mem_cons, not_or]
      exact ⟨hneS₀ (m + 1) m (by omega) (by omega) (by omega),
        hneS₀ (m + 1) (m + 2) (by omega) (by omega) (by omega),
        fun hm => hP_disj u₂ hm (List.getElem_mem _)⟩
    · intro _; exact (hS₀.1.adj_dist1 (i := m) (by omega)).symm
    · intro _; exact hS₀.1.adj_dist1 (i := m + 1) (by omega)
  have hW_tail_len : W_tail.length = h + 3 := by simp [W_tail, hP_len]
  -- (3.11) & (3.12): On L = S₀.drop (m + 3), no consecutive pair has degEdge u₁ u₂ = 4!
  let L := S₀.drop (m + 3)
  have hL_len : L.length = l := by simp [L, l, hS₀_len]; omega
  have hL_sp : SquarePath G L := hS₀.1.drop (m + 3)
  have h311 : ∀ (Q : List V), (∀ v ∈ Q, v ∈ L) → l + 1 ≤ 2 * Q.length →
      ¬ SquarePath G (Q ++ [u₂, u₁]) := by
    intro Q hQL hQlong hQu
    have hQ2 : 2 ≤ Q.length := by omega
    have hQ_sp : SquarePath G Q := by have := hQu.seg 0 Q.length; simpa [seg] using this
    have hdisj : Q.Disjoint W_tail := by
      intro v hvQ hvW
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (hQL v hvQ)
      simp only [L, List.length_drop, List.getElem_drop] at hj heq
      simp only [W_tail, List.mem_cons] at hvW
      rcases hvW with rfl | rfl | rfl | hvP
      · exact hneS₀ (m + 3 + j) (m + 1) (by omega) (by omega) (by omega) heq
      · exact hneS₀ (m + 3 + j) m (by omega) (by omega) (by omega) heq
      · exact hneS₀ (m + 3 + j) (m + 2) (by omega) (by omega) (by omega) heq
      · exact hP_disj v hvP (heq ▸ List.getElem_mem _)
    have hfull : SquarePath G (Q ++ W_tail) := by
      apply SquarePath.append hQ_sp hW_tail_sp hdisj
      · intro _ _
        have h1 := hQu.adj_dist1 (i := Q.length - 1) (by simp)
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
        simpa [W_tail, show Q.length - 1 + 1 - Q.length = 0 by omega] using h1
      · intro _ _
        have h2 := hQu.adj_dist2 (i := Q.length - 2) (by simp; omega)
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
        simpa [W_tail, show Q.length - 2 + 2 - Q.length = 0 by omega] using h2
      · intro _ _
        have h2 := hQu.adj_dist2 (i := Q.length - 1) (by simp; omega)
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
        simpa [W_tail, show Q.length - 1 + 2 - Q.length = 1 by omega] using h2
    have hle := (hS₀.2 _ hfull).length_le
    rw [List.length_append, hW_tail_len] at hle
    omega
  have h312 : ∀ j, ∀ (_hj : j + 1 < L.length),
      degEdge G u₁ u₂ {L[j]'(by omega), L[j + 1]'(by omega)} ≤ 3 := by
    intro j hj
    by_contra hgt
    have hne_j : L[j]'(by omega) ≠ L[j + 1]'(by omega) := (hL_sp.adj_dist1 (i := j) hj).ne
    have hsp : ({L[j]'(by omega), L[j + 1]'(by omega)} : Finset V) =
        {L[j]'(by omega)} ∪ {L[j + 1]'(by omega)} := rfl
    have h4 : degEdge G u₁ u₂ {L[j]'(by omega)} + degEdge G u₁ u₂ {L[j + 1]'(by omega)} = 4 := by
      rw [hsp, degEdge_union_disjoint G u₁ u₂ (by simp [hne_j])] at hgt
      have := degEdge_singleton_le_two G u₁ u₂ (L[j]'(by omega))
      have := degEdge_singleton_le_two G u₁ u₂ (L[j + 1]'(by omega))
      omega
    have hle_j := degEdge_singleton_le_two G u₁ u₂ (L[j]'(by omega))
    have hle_j1 := degEdge_singleton_le_two G u₁ u₂ (L[j + 1]'(by omega))
    have hadj_j := (degEdge_singleton_eq_two_iff G u₁ u₂ _).mp (by omega : degEdge G u₁ u₂ {L[j]'(by omega)} = 2)
    have hadj_j1 := (degEdge_singleton_eq_two_iff G u₁ u₂ _).mp (by omega : degEdge G u₁ u₂ {L[j + 1]'(by omega)} = 2)
    have hu21 : SquarePath G [u₂, u₁] := SquarePath.pair (hS₀.1.adj_dist1 (i := m) (by omega)).symm
    have hdisj_L : ∀ v ∈ L, v ∉ [u₂, u₁] := by
      intro v hvL hvu
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hvL
      simp only [L, List.length_drop, List.getElem_drop] at hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvu
      rcases hvu with rfl | rfl
      · exact hneS₀ (m + 3 + k) (m + 1) (by omega) (by omega) (by omega) heq
      · exact hneS₀ (m + 3 + k) m (by omega) (by omega) (by omega) heq
    by_cases hfwd : l + 1 ≤ 2 * (j + 2)
    · apply h311 (L.take (j + 2)) (fun _ hv => List.mem_of_mem_take hv) (by simp [hL_len]; omega)
      have hQ_sp : SquarePath G (L.take (j + 2)) := by have := hL_sp.seg 0 (j + 2); simpa [seg] using this
      have hQ_len : (L.take (j + 2)).length = j + 2 := by simp; omega
      apply SquarePath.append hQ_sp hu21 (fun v hv1 hv2 => hdisj_L v (List.mem_of_mem_take hv1) hv2)
      · intro _ _; simp only [hQ_len, List.getElem_take]
        have : j + 2 - 1 = j + 1 := by omega
        simpa [this] using hadj_j1.2.symm
      · intro _ _; simp only [hQ_len, List.getElem_take]
        have : j + 2 - 2 = j := by omega
        simpa [this] using hadj_j.2.symm
      · intro _ _; simp only [hQ_len, List.getElem_take]
        have : j + 2 - 1 = j + 1 := by omega
        simpa [this] using hadj_j1.1.symm
    · apply h311 (L.drop j).reverse (fun _ hv => List.mem_of_mem_drop (List.mem_reverse.mp hv))
        (by simp [hL_len]; omega)
      have hQ_sp : SquarePath G (L.drop j).reverse := (hL_sp.drop j).reverse
      have hQ_len : (L.drop j).reverse.length = L.length - j := by simp
      apply SquarePath.append hQ_sp hu21
        (fun v hv1 hv2 => hdisj_L v (List.mem_of_mem_drop (List.mem_reverse.mp hv1)) hv2)
      · intro _ _
        have h1 : (L.drop j).reverse[(L.drop j).reverse.length - 1]'(by omega) = L[j]'(by omega) := by
          rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]; congr 1; omega
        rw [h1]; exact hadj_j.2.symm
      · intro _ _
        have h2 : (L.drop j).reverse[(L.drop j).reverse.length - 2]'(by omega) = L[j + 1]'(by omega) := by
          rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]; congr 1; omega
        rw [h2]; exact hadj_j1.2.symm
      · intro _ _
        have h1 : (L.drop j).reverse[(L.drop j).reverse.length - 1]'(by omega) = L[j]'(by omega) := by
          rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]; congr 1; omega
        rw [h1]; exact hadj_j.1.symm
  -- (3.13): degEdge G u₁ u₂ {S₀[m + 3], S₀[m + 4], S₀[m + 5]} ≤ 3!
  obtain ⟨z, hz⟩ := h35 x hx u₁ (by rw [← List.mem_toFinset, ← hS₀_set, List.mem_toFinset]; exact List.getElem_mem _) hxu1
  simp only [commonNbrs, Finset.mem_filter] at hz
  obtain ⟨P', hP'_sp, hP'_st, hP'_len, hP'_mem⟩ := h33 x hx z hz.1 hz.2.1
  change P'.length = h at hP'_len
  have hP'_disj : ∀ v ∈ P', v ∉ S₀ := fun v hv => (hmemH₀ v).mp ((hP'_mem v).mp hv)
  have hno_u1_m3 : ¬ G.Adj u₁ (S₀[m + 3]'(by omega)) := by
    intro hadj
    let A := (S₀.drop (m + 3)).reverse
    have hA_len : A.length = l := by simp [A, l, hS₀_len]; omega
    have hA_sp : SquarePath G A := hL_sp.reverse
    have hB_sp : SquarePath G (u₃ :: u₁ :: P') := by
      have h1P' : SquarePath G (u₁ :: P') := by
        apply SquarePath.cons hP'_sp (fun hm => hP'_disj u₁ hm (List.getElem_mem _))
        · intro _; rw [hP'_st.2.1]; exact hxu1.symm
        · intro _; rw [hP'_st.2.2]; exact hz.2.2
      apply SquarePath.cons h1P'
      · simp only [List.mem_cons, not_or]
        exact ⟨hneS₀ (m + 2) m (by omega) (by omega) (by omega), fun hm => hP'_disj u₃ hm (List.getElem_mem _)⟩
      · intro _; exact (hS₀.1.adj_dist2 (i := m) (by omega)).symm
      · intro _; simp only [List.getElem_cons_succ, hP'_st.2.1]; exact hxu3.symm
    have hfull : SquarePath G (A ++ (u₃ :: u₁ :: P')) := by
      apply SquarePath.append hA_sp hB_sp
      · intro v hvA hvB
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
        simp only [List.length_drop, List.getElem_drop] at hk heq
        simp only [List.mem_cons] at hvB
        rcases hvB with rfl | rfl | hvP'
        · exact hneS₀ (m + 3 + k) (m + 2) (by omega) (by omega) (by omega) heq
        · exact hneS₀ (m + 3 + k) m (by omega) (by omega) (by omega) heq
        · exact hP'_disj v hvP' (heq ▸ List.getElem_mem _)
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 3]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact (hS₀.1.adj_dist1 (i := m + 2) (by omega)).symm
      · intro _ _
        have hA2 : A[A.length - 2]'(by omega) = S₀[m + 4]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [hA2]; exact (hS₀.1.adj_dist2 (i := m + 2) (by omega)).symm
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 3]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact hadj.symm
    have hle := (hS₀.2 _ hfull).length_le
    simp only [List.length_append, List.length_cons, hA_len, hP'_len] at hle
    omega
  have hno_u2_m4 : ¬ G.Adj u₂ (S₀[m + 4]'(by omega)) := by
    intro hadj
    let A := (S₀.drop (m + 4)).reverse
    have hA_len : A.length = l - 1 := by simp [A, l, hS₀_len]; omega
    have hA_sp : SquarePath G A := (hS₀.1.drop (m + 4)).reverse
    have hB_sp : SquarePath G (S₀[m + 3]'(by omega) :: u₂ :: u₃ :: u₁ :: P') := by
      have h1P' : SquarePath G (u₁ :: P') := by
        apply SquarePath.cons hP'_sp (fun hm => hP'_disj u₁ hm (List.getElem_mem _))
        · intro _; rw [hP'_st.2.1]; exact hxu1.symm
        · intro _; rw [hP'_st.2.2]; exact hz.2.2
      have h31P' : SquarePath G (u₃ :: u₁ :: P') := by
        apply SquarePath.cons h1P'
        · simp only [List.mem_cons, not_or]
          exact ⟨hneS₀ (m + 2) m (by omega) (by omega) (by omega), fun hm => hP'_disj u₃ hm (List.getElem_mem _)⟩
        · intro _; exact (hS₀.1.adj_dist2 (i := m) (by omega)).symm
        · intro _; simp only [List.getElem_cons_succ, hP'_st.2.1]; exact hxu3.symm
      have h231P' : SquarePath G (u₂ :: u₃ :: u₁ :: P') := by
        apply SquarePath.cons h31P'
        · simp only [List.mem_cons, not_or]
          exact ⟨hneS₀ (m + 1) (m + 2) (by omega) (by omega) (by omega),
            hneS₀ (m + 1) m (by omega) (by omega) (by omega),
            fun hm => hP'_disj u₂ hm (List.getElem_mem _)⟩
        · intro _; exact hS₀.1.adj_dist1 (i := m + 1) (by omega)
        · intro _; exact (hS₀.1.adj_dist1 (i := m) (by omega)).symm
      apply SquarePath.cons h231P'
      · simp only [List.mem_cons, not_or]
        exact ⟨hneS₀ (m + 3) (m + 1) (by omega) (by omega) (by omega),
          hneS₀ (m + 3) (m + 2) (by omega) (by omega) (by omega),
          hneS₀ (m + 3) m (by omega) (by omega) (by omega), fun hm => hP'_disj _ hm (List.getElem_mem _)⟩
      · intro _; exact (hS₀.1.adj_dist2 (i := m + 1) (by omega)).symm
      · intro _; exact (hS₀.1.adj_dist1 (i := m + 2) (by omega)).symm
    have hfull : SquarePath G (A ++ (S₀[m + 3]'(by omega) :: u₂ :: u₃ :: u₁ :: P')) := by
      apply SquarePath.append hA_sp hB_sp
      · intro v hvA hvB
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
        simp only [List.length_drop, List.getElem_drop] at hk heq
        simp only [List.mem_cons] at hvB
        rcases hvB with rfl | rfl | rfl | rfl | hvP'
        · exact hneS₀ (m + 4 + k) (m + 3) (by omega) (by omega) (by omega) heq
        · exact hneS₀ (m + 4 + k) (m + 1) (by omega) (by omega) (by omega) heq
        · exact hneS₀ (m + 4 + k) (m + 2) (by omega) (by omega) (by omega) heq
        · exact hneS₀ (m + 4 + k) m (by omega) (by omega) (by omega) heq
        · exact hP'_disj v hvP' (heq ▸ List.getElem_mem _)
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 4]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact (hS₀.1.adj_dist1 (i := m + 3) (by omega)).symm
      · intro _ _
        have hA2 : A[A.length - 2]'(by omega) = S₀[m + 5]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [hA2]; exact (hS₀.1.adj_dist2 (i := m + 3) (by omega)).symm
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 4]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact hadj.symm
    have hle := (hS₀.2 _ hfull).length_le
    simp only [List.length_append, List.length_cons, hA_len, hP'_len] at hle
    omega
  have hno_u1_m45 : ¬ (G.Adj u₁ (S₀[m + 4]'(by omega)) ∧ G.Adj u₁ (S₀[m + 5]'(by omega))) := by
    rintro ⟨hm4, hm5⟩
    let A := (S₀.drop (m + 4)).reverse
    have hA_len : A.length = l - 1 := by simp [A, l, hS₀_len]; omega
    have hA_sp : SquarePath G A := (hS₀.1.drop (m + 4)).reverse
    have hB_sp : SquarePath G (u₁ :: u₃ :: P) := by
      have h3P : SquarePath G (u₃ :: P) := by
        apply SquarePath.cons hP_sp (fun hm => hP_disj u₃ hm (List.getElem_mem _))
        · intro _; rw [hP_st.2.1]; exact hxu3.symm
        · intro _; rw [hP_st.2.2]; exact hy.2.2
      apply SquarePath.cons h3P
      · simp only [List.mem_cons, not_or]
        exact ⟨hneS₀ m (m + 2) (by omega) (by omega) (by omega), fun hm => hP_disj u₁ hm (List.getElem_mem _)⟩
      · intro _; exact hS₀.1.adj_dist2 (i := m) (by omega)
      · intro _; simp only [List.getElem_cons_succ, hP_st.2.1]; exact hxu1.symm
    have hfull : SquarePath G (A ++ (u₁ :: u₃ :: P)) := by
      apply SquarePath.append hA_sp hB_sp
      · intro v hvA hvB
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
        simp only [List.length_drop, List.getElem_drop] at hk heq
        simp only [List.mem_cons] at hvB
        rcases hvB with rfl | rfl | hvP
        · exact hneS₀ (m + 4 + k) m (by omega) (by omega) (by omega) heq
        · exact hneS₀ (m + 4 + k) (m + 2) (by omega) (by omega) (by omega) heq
        · exact hP_disj v hvP (heq ▸ List.getElem_mem _)
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 4]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact hm4.symm
      · intro _ _
        have hA2 : A[A.length - 2]'(by omega) = S₀[m + 5]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [hA2]; exact hm5.symm
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S₀[m + 4]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact (hS₀.1.adj_dist2 (i := m + 2) (by omega)).symm
    have hle := (hS₀.2 _ hfull).length_le
    simp only [List.length_append, List.length_cons, hA_len, hP_len] at hle
    omega
  have h313 : degEdge G u₁ u₂ (seg S₀ (m + 3) 3).toFinset ≤ 3 := by
    have hseg3 : (seg S₀ (m + 3) 3).toFinset =
        {S₀[m + 3]'(by omega), S₀[m + 4]'(by omega), S₀[m + 5]'(by omega)} := by
      ext v; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi3 : i < 3 := by rw [seg_length (by omega)] at hi; exact hi
        rw [seg_getElem]
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · have : S₀[m + 3]'(by omega) = (seg S₀ (m + 3) 3)[0]'(by rw [seg_length (by omega)]; omega) := by
            rw [seg_getElem]
          rw [this]; exact List.getElem_mem _
        · have : S₀[m + 4]'(by omega) = (seg S₀ (m + 3) 3)[1]'(by rw [seg_length (by omega)]; omega) := by
            rw [seg_getElem]
          rw [this]; exact List.getElem_mem _
        · have : S₀[m + 5]'(by omega) = (seg S₀ (m + 3) 3)[2]'(by rw [seg_length (by omega)]; omega) := by
            rw [seg_getElem]
          rw [this]; exact List.getElem_mem _
    rw [hseg3]
    have hdisj1 : Disjoint ({S₀[m + 3]'(by omega)} : Finset V)
        {S₀[m + 4]'(by omega), S₀[m + 5]'(by omega)} := by
      simp [hneS₀ (m + 3) (m + 4) (by omega) (by omega) (by omega),
        hneS₀ (m + 3) (m + 5) (by omega) (by omega) (by omega)]
    have hdisj2 : Disjoint ({S₀[m + 4]'(by omega)} : Finset V) {S₀[m + 5]'(by omega)} := by
      simp [hneS₀ (m + 4) (m + 5) (by omega) (by omega) (by omega)]
    have hA1 : ({S₀[m + 3]'(by omega), S₀[m + 4]'(by omega), S₀[m + 5]'(by omega)} : Finset V) =
        {S₀[m + 3]'(by omega)} ∪ {S₀[m + 4]'(by omega), S₀[m + 5]'(by omega)} := rfl
    have hA2 : ({S₀[m + 4]'(by omega), S₀[m + 5]'(by omega)} : Finset V) =
        {S₀[m + 4]'(by omega)} ∪ {S₀[m + 5]'(by omega)} := rfl
    rw [hA1, degEdge_union_disjoint G u₁ u₂ hdisj1, hA2, degEdge_union_disjoint G u₁ u₂ hdisj2,
      degEdge_singleton, degEdge_singleton, degEdge_singleton]
    simp only [hno_u1_m3, hno_u2_m4, ↓reduceIte]
    by_cases h4 : G.Adj u₁ (S₀[m + 4]'(by omega))
    · have h5 : ¬ G.Adj u₁ (S₀[m + 5]'(by omega)) := fun h => hno_u1_m45 ⟨h4, h⟩
      simp only [h4, h5, ↓reduceIte]; split_ifs <;> omega
    · simp only [h4, ↓reduceIte]; split_ifs <;> omega
  -- (3.15): 2 * degEdge G u₁ u₂ L.toFinset ≤ 3 * l - 2
  have hL_eq : L = seg S₀ (m + 3) l := by
    simp only [L, seg]
    exact (List.take_of_length_le (by simp [hS₀_len, l]; omega)).symm
  have h315 : 2 * degEdge G u₁ u₂ L.toFinset ≤ 3 * l - 2 := by
    have hsplit : degEdge G u₁ u₂ L.toFinset =
        degEdge G u₁ u₂ (seg S₀ (m + 3) 3).toFinset +
        degEdge G u₁ u₂ (seg S₀ (m + 6) (l - 3)).toFinset := by
      rw [hL_eq]
      have hl_eq : l = 3 + (l - 3) := by omega
      conv_lhs => rw [hl_eq]
      rw [degEdge_seg_add G u₁ u₂ hS₀.1.1 (m + 3) 3 (l - 3)]
    have htail : 2 * degEdge G u₁ u₂ (seg S₀ (m + 6) (l - 3)).toFinset ≤ 3 * (l - 3) + 1 := by
      have hlen := seg_length (S := S₀) (a := m + 6) (q := l - 3) (by omega)
      have h := degEdge_le_three_halves G u₁ u₂ (seg S₀ (m + 6) (l - 3)) (seg_nodup hS₀.1.1 _ _)
        (fun j hj => by
          rw [seg_getElem, seg_getElem]
          have h1 : S₀[m + 6 + j]'(by omega) = L[j + 3]'(by omega) := by
            simp only [L, List.getElem_drop]; congr 1; omega
          have h2 : S₀[m + 6 + (j + 1)]'(by omega) = L[j + 3 + 1]'(by omega) := by
            simp only [L, List.getElem_drop]; congr 1; omega
          rw [h1, h2]
          exact h312 (j + 3) (by omega))
      rwa [hlen] at h
    omega
  -- Partition S₀ into M = seg S₀ 0 m, T = seg S₀ m 3, L = seg S₀ (m + 3) l
  let M := seg S₀ 0 m
  let T := seg S₀ m 3
  have hM_len : M.length = m := seg_length (by omega)
  have hS_part : ∀ a b : V, degEdge G a b S.toFinset =
      degEdge G a b M.toFinset + degEdge G a b T.toFinset + degEdge G a b L.toFinset := by
    intro a b
    have h1 : degEdge G a b S.toFinset = degEdge G a b (seg S₀ 0 (m + 3 + l)).toFinset := by
      rw [← hS₀_set]
      have : m + 3 + l = S₀.length := by omega
      rw [this, seg_zero_full]
    rw [h1, degEdge_seg_add G a b hS₀.1.1 0 (m + 3) l, degEdge_seg_add G a b hS₀.1.1 0 m 3]
    simp [M, T, hL_eq]
  have hdeg_u12_T : degEdge G u₁ u₂ T.toFinset ≤ 4 := by
    have hT_card : T.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup (seg_nodup hS₀.1.1 _ _), seg_length (by omega)]
    have hu1T : u₁ ∈ T.toFinset := List.mem_toFinset.mpr (by
      have : u₁ = T[0]'(by rw [seg_length (by omega)]; omega) := by simp [T, u₁, seg_getElem]
      rw [this]; exact List.getElem_mem _)
    have hu2T : u₂ ∈ T.toFinset := List.mem_toFinset.mpr (by
      have : u₂ = T[1]'(by rw [seg_length (by omega)]; omega) := by simp [T, u₂, seg_getElem]
      rw [this]; exact List.getElem_mem _)
    unfold degEdge
    have h1 := degSet_le_card_sub_one G hu1T
    have h2 := degSet_le_card_sub_one G hu2T
    omega
  have hdeg_u12_H : degEdge G u₁ u₂ H ≤ h := by
    have hsum : degEdge G u₁ u₂ H = ∑ v ∈ H, degEdge G u₁ u₂ {v} := by
      simp only [degEdge, degSet, Finset.card_filter, Finset.sum_singleton, ← Finset.sum_add_distrib]
    rw [hsum]
    calc ∑ v ∈ H, degEdge G u₁ u₂ {v}
        ≤ ∑ _v ∈ H, 1 := finset_sum_le_sum (fun v hv => by
          rw [degEdge_singleton]
          by_cases h1 : G.Adj u₁ v
          · have h2 : ¬ G.Adj u₂ v := fun h => h36₀ v hv m (by omega) ⟨h1.symm, h.symm⟩
            simp [h1, h2]
          · simp [h1]; split_ifs <;> omega)
      _ = h := by simp [h]
  have hdu1 := hdeg u₁
  have hdu2 := hdeg u₂
  have hcu12 := degEdge_compl_add G u₁ u₂ S.toFinset
  change degEdge G u₁ u₂ S.toFinset + degEdge G u₁ u₂ H = G.degree u₁ + G.degree u₂ at hcu12
  have hpart12 := hS_part u₁ u₂
  -- Deduce t ≥ 1, then (3.16) 3 * s ≤ 2 * n - 7, then (3.17) 3 * m + 4 ≤ 2 * degEdge u₁ u₂ M!
  have ht_ge1 : 1 ≤ t := by
    by_contra ht0
    have hteq : t = 0 := by omega
    have hM_empty : degEdge G u₁ u₂ M.toFinset = 0 := by
      have : M = [] := by simp [M, m, hteq, seg]
      rw [this]; simp [degEdge, degSet]
    omega
  have h316 : 3 * s ≤ 2 * n - 7 := by omega
  have h317 : 3 * m + 4 ≤ 2 * degEdge G u₁ u₂ M.toFinset := by omega
  have hm_ge4 : 4 ≤ m := by
    have hM_card : M.toFinset.card = m := by
      rw [List.toFinset_card_of_nodup (seg_nodup hS₀.1.1 _ _), hM_len]
    have hle : degEdge G u₁ u₂ M.toFinset ≤ 2 * m := by
      unfold degEdge
      have h1 := (degSet_le_card G u₁ M.toFinset).trans (le_of_eq hM_card)
      have h2 := (degSet_le_card G u₂ M.toFinset).trans (le_of_eq hM_card)
      omega
    omega
  -- By (3.17) and degEdge_le_three_halves, ∃ i with i + 1 < m and degEdge G u₁ u₂ {M[i], M[i+1]} = 4!
  have hex_pair : ∃ i, ∃ (_hi : i + 1 < m),
      G.Adj u₁ (S₀[i]'(by omega)) ∧ G.Adj u₂ (S₀[i]'(by omega)) ∧
      G.Adj u₁ (S₀[i + 1]'(by omega)) ∧ G.Adj u₂ (S₀[i + 1]'(by omega)) := by
    by_contra hnone; push Not at hnone
    have hbound := degEdge_le_three_halves G u₁ u₂ M (seg_nodup hS₀.1.1 _ _) (fun i hi => by
      rw [hM_len] at hi
      rw [seg_getElem, seg_getElem]
      simp only [Nat.zero_add]
      have hne_i : S₀[i]'(by omega) ≠ S₀[i + 1]'(by omega) :=
        hneS₀ i (i + 1) (by omega) (by omega) (by omega)
      have hsp : ({S₀[i]'(by omega), S₀[i + 1]'(by omega)} : Finset V) =
          {S₀[i]'(by omega)} ∪ {S₀[i + 1]'(by omega)} := rfl
      rw [hsp, degEdge_union_disjoint G u₁ u₂ (by simp [hne_i]),
        degEdge_singleton, degEdge_singleton]
      have hn := hnone i hi
      by_cases ha : G.Adj u₁ (S₀[i]'(by omega))
      · by_cases hb : G.Adj u₂ (S₀[i]'(by omega))
        · by_cases hc : G.Adj u₁ (S₀[i + 1]'(by omega))
          · have hd : ¬ G.Adj u₂ (S₀[i + 1]'(by omega)) := hn ha hb hc
            simp [ha, hb, hc, hd]
          · simp [ha, hb, hc]; split_ifs <;> omega
        · simp [ha, hb]; split_ifs <;> omega
      · simp [ha]; split_ifs <;> omega)
    rw [hM_len] at hbound
    omega
  rcases hex_pair with ⟨i, hi, hu1w1, hu2w1, hu1w2, hu2w2⟩
  exact fan_kierstead_pair_contra G hcard hdeg hS₀ hS₀_len hS₀_set h36₀ rfl rfl
    hl_ge3 h2l_ge hl1h_gt h310 hm_ge4 hP_len hP_disj hW_tail_sp hS_part
    hi hu1w1 hu2w1 hu1w2 hu2w2

private lemma exists_hamiltonian_square_path_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ v : V, 2 * n ≤ 3 * G.degree v + 1) →
      ∃ S : List V, SquarePath G S ∧ S.length = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard hdeg
    -- Base cases n ≤ 4: G is complete (and n = 1 is vacuous)
    by_cases hn4 : n ≤ 4
    · have hclique : ∀ u v : V, u ≠ v → G.Adj u v := by
        intro u v huv
        have hdu_ge : n - 1 ≤ G.degree u := by
          have := hdeg u; omega
        have hsub : (Finset.univ : Finset V).filter (G.Adj u) ⊆ (Finset.univ : Finset V).erase u := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hw ⊢
          exact hw.ne'
        have hcard_f : ((Finset.univ : Finset V).filter (G.Adj u)).card = G.degree u := by
          rw [← degSet_univ]; rfl
        have heq : (Finset.univ : Finset V).filter (G.Adj u) = (Finset.univ : Finset V).erase u :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard, hcard_f]
            exact hdu_ge)
        have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← heq] at hv_mem
        exact (Finset.mem_filter.mp hv_mem).2
      refine ⟨Finset.univ.toList, SquarePath.of_clique G Finset.univ.nodup_toList
        (fun u _ v _ huv => hclique u v huv), ?_⟩
      rw [Finset.length_toList, Finset.card_univ, hcard]
    -- Inductive case n ≥ 5
    have hn5 : 5 ≤ n := by omega
    obtain ⟨S, hS⟩ := exists_optimal G
    let s := S.length
    let H : Finset V := S.toFinsetᶜ
    let h := H.card
    have hs_def : S.length = s := rfl
    have hh_def : H.card = h := rfl
    have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
    have hn_eq : s + h = n := by
      have := Finset.card_add_card_compl S.toFinset
      rw [hcard] at this
      change S.toFinset.card + h = n at this; omega
    have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
    by_cases hh0 : h = 0
    · exact ⟨S, hS.1, by omega⟩
    exfalso
    have hh_pos : 1 ≤ h := by omega
    have hs_ge1 : 1 ≤ s := by
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have := (hS.2 [v] (SquarePath.singleton G v)).length_le
      simpa using this
    -- (3.1): ∀ x ∈ H, 2 * h ≤ 3 * degSet G x H, hence 3 ≤ h and h ≤ s
    have h31 : ∀ x ∈ H, 2 * h ≤ 3 * degSet G x H := by
      intro x hx
      have h4 := lemma4 G hS ((hmemH x).mp hx) hs_ge1
      have hdx := hdeg x
      have hc := degSet_compl_add G x S.toFinset
      change degSet G x S.toFinset + degSet G x H = G.degree x at hc
      change 3 * degSet G x S.toFinset + 1 ≤ 2 * s at h4
      omega
    have hh_ge3 : 3 ≤ h := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hh_pos
      have := h31 x hx
      have := degSet_le_card_sub_one G hx
      omega
    have hh_le_s : h ≤ s := by
      have hcardH : Fintype.card {v : V // v ∈ H} = h := Fintype.card_coe H
      obtain ⟨P, hP_sp, hP_len⟩ := ih h (by omega) (subGraph G H) hcardH (fun u => by
        rw [subGraph_degree]; have := h31 u.1 u.2; omega)
      have hle := (hS.2 (P.map Subtype.val) (SquarePath.of_subGraph G hP_sp)).length_le
      simp only [List.length_map, hP_len] at hle
      exact hle
    have hs_ge3 : 3 ≤ s := hh_ge3.trans hh_le_s
    -- (3.2): Every edge xy in H has 3 * h + n - 5 ≤ 3 * degEdge G x y H
    have h32 : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → 3 * h + n - 5 ≤ 3 * degEdge G x y H := by
      intro x hx y hy hxy
      have h10 := lemma10 G hS (fun v _ => by rw [hcard]; exact hdeg v)
        ((hmemH x).mp hx) ((hmemH y).mp hy) hxy
      have hdx := hdeg x
      have hdy := hdeg y
      have hc := degEdge_compl_add G x y S.toFinset
      change degEdge G x y S.toFinset + degEdge G x y H = G.degree x + G.degree y at hc
      change degEdge G x y S.toFinset ≤ s + 1 at h10
      omega
    -- (3.3): Every ordered edge (x, y) in H starts a Hamiltonian square-path of H
    have h33 : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y →
        ∃ P : List V, SquarePath G P ∧ StartsAt P x y ∧ P.length = h ∧ ∀ v, v ∈ P ↔ v ∈ H := by
      intro x hx y hy hxy
      have hcardH : Fintype.card {v : V // v ∈ H} = h := Fintype.card_coe H
      obtain ⟨P', hP'_sp, hP'_st, hP'_len⟩ := lemma11 (subGraph G H)
        (fun u => by rw [hcardH, subGraph_degree]; exact h31 u.1 u.2)
        (fun u v huv => by
          rw [hcardH, subGraph_degree, subGraph_degree]
          have := h32 u.1 u.2 v.1 v.2 huv
          unfold degEdge at this; omega)
        (x₁ := ⟨x, hx⟩) (x₂ := ⟨y, hy⟩) hxy
      let P := P'.map Subtype.val
      have hP_sp : SquarePath G P := SquarePath.of_subGraph G hP'_sp
      have hP_len : P.length = h := by simp [P, hP'_len, hcardH]
      have hP_st : StartsAt P x y := by
        rcases hP'_st with ⟨hlen2, h0, h1⟩
        refine ⟨by simp [P]; omega, ?_, ?_⟩
        · simp only [P, List.getElem_map]; exact congrArg Subtype.val h0
        · simp only [P, List.getElem_map]; exact congrArg Subtype.val h1
      have hP_sub : P.toFinset ⊆ H := by
        intro v hv
        rw [List.mem_toFinset] at hv
        simp only [P, List.mem_map] at hv
        rcases hv with ⟨⟨w, hw⟩, _, rfl⟩
        exact hw
      have hP_eqH : P.toFinset = H := Finset.eq_of_subset_of_card_le hP_sub (by
        rw [List.toFinset_card_of_nodup hP_sp.1, hP_len])
      exact ⟨P, hP_sp, hP_st, hP_len, fun v => by rw [← List.mem_toFinset, hP_eqH]⟩
    -- (3.4): n + 1 ≤ 3 * h (hence 3 * s ≤ 2 * n - 1 and s + 1 ≤ 2 * h)
    have h34 : n + 1 ≤ 3 * h := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hh_pos
      have hdxH := h31 x hx
      have hpos : 0 < degSet G x H := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hy
      have h32' := h32 x hx y hy.1 hy.2
      have hle1 := degSet_le_card_sub_one G hx
      have hle2 := degSet_le_card_sub_one G hy.1
      unfold degEdge at h32'
      omega
    -- (3.5): Every edge x ~ u between H and S has a common neighbor in H!
    have h35 : ∀ x ∈ H, ∀ u ∈ S, G.Adj x u → (commonNbrs G x u H).Nonempty := by
      intro x hx u hu hxu
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hcomm_sub : insert u (commonNbrs G x u Finset.univ) ⊆ S.toFinset.filter (G.Adj x) := by
        intro w hw
        simp only [Finset.mem_insert, commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with rfl | ⟨hxw, huw⟩
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hxu⟩
        · refine Finset.mem_filter.mpr ⟨?_, hxw⟩
          by_contra hwS
          have hwH : w ∈ H := (hmemH w).mpr (fun hm => hwS (List.mem_toFinset.mpr hm))
          have hw_in : w ∈ commonNbrs G x u H := Finset.mem_filter.mpr ⟨hwH, hxw, huw⟩
          rw [hempty] at hw_in
          exact Finset.notMem_empty w hw_in
      have hu_not_comm : u ∉ commonNbrs G x u Finset.univ := by
        simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; exact G.loopless.irrefl u h.2
      have hdxS_ge : (commonNbrs G x u Finset.univ).card + 1 ≤ degSet G x S.toFinset := by
        have := Finset.card_le_card hcomm_sub
        rwa [Finset.card_insert_of_notMem hu_not_comm] at this
      have hcomm_lb := degEdge_le_add_commonNbrs G x u Finset.univ
      have hdeg_xu : degEdge G x u Finset.univ = G.degree x + G.degree u := by
        unfold degEdge; rw [degSet_univ, degSet_univ]
      have hdx := hdeg x
      have hdu := hdeg u
      have h3dxS : n + 1 ≤ 3 * degSet G x S.toFinset := by
        rw [hdeg_xu, Finset.card_univ, hcard] at hcomm_lb
        omega
      let N := H.filter (G.Adj x)
      have hN_card : N.card = degSet G x H := rfl
      have hN_ge2 : 2 ≤ N.card := by have := h31 x hx; omega
      have hx_notN : x ∉ N := fun hm => G.loopless.irrefl x (Finset.mem_filter.mp hm).2
      -- For every y ∈ N: degEdge x y S = s + 1, degSet y H = h - 1, and 3 * degSet x S = n + 1!
      have hy_tight : ∀ y ∈ N,
          degEdge G x y S.toFinset = s + 1 ∧ degSet G y H = h - 1 ∧ 3 * degSet G x S.toFinset = n + 1 := by
        intro y hy
        have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
        have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
        have h10 := lemma10 G hS (fun v _ => by rw [hcard]; exact hdeg v)
          ((hmemH x).mp hx) ((hmemH y).mp hyH) hxy
        have hdy := hdeg y
        have hdyH := degSet_le_card_sub_one G hyH
        have hcy := degSet_compl_add G y S.toFinset
        change degSet G y S.toFinset + degSet G y H = G.degree y at hcy
        unfold degEdge at h10 ⊢
        omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
      have h3dxS_eq : 3 * degSet G x S.toFinset = n + 1 := (hy_tight y₀ hy₀).2.2
      have h3dxH_eq : n - 2 ≤ 3 * degSet G x H := by
        have hc := degSet_compl_add G x S.toFinset
        change degSet G x S.toFinset + degSet G x H = G.degree x at hc
        omega
      let K := insert x N
      have hK_card : K.card = N.card + 1 := Finset.card_insert_of_notMem hx_notN
      have h3K_ge : n + 1 ≤ 3 * K.card := by omega
      have hK_subH : K ⊆ H := by
        intro z hz; simp only [K, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact (Finset.mem_filter.mp hz).1
      -- For every y ∈ N, Lemma 8 gives degEdge G x y {S[s / 2]} ≠ 1!
      have hmid_eq : ∀ y ∈ N, G.Adj y (S[s / 2]'(by omega)) ↔ G.Adj x (S[s / 2]'(by omega)) := by
        intro y hy
        have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
        have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
        have hno_att : ∀ (A : List V), (∀ v ∈ A, v ∈ S) → s + 2 ≤ 2 * A.length →
            ¬ SquarePath G (A ++ [x, y]) ∧ ¬ SquarePath G (A ++ [y, x]) := by
          intro A hAS hAlong
          have hA2 : 2 ≤ A.length := by omega
          constructor
          · intro hAxy
            obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 x hx y hyH hxy
            have hA_sp : SquarePath G A := by have := hAxy.seg 0 A.length; simpa [seg] using this
            have hsp : SquarePath G (A ++ P) := by
              apply SquarePath.append hA_sp hP_sp
              · intro v hvA hvP; exact (hmemH v).mp ((hP_mem v).mp hvP) (hAS v hvA)
              · intro _ _
                have h1 := hAxy.adj_dist1 (i := A.length - 1) (by simp)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
                simpa [show A.length - 1 + 1 - A.length = 0 by omega, hP_st.2.1] using h1
              · intro _ _
                have h2 := hAxy.adj_dist2 (i := A.length - 2) (by simp; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
                simpa [show A.length - 2 + 2 - A.length = 0 by omega, hP_st.2.1] using h2
              · intro _ _
                have h2 := hAxy.adj_dist2 (i := A.length - 1) (by simp; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
                simpa [show A.length - 1 + 2 - A.length = 1 by omega, hP_st.2.2] using h2
            have hle := (hS.2 _ hsp).length_le
            rw [List.length_append, hP_len] at hle
            omega
          · intro hAyx
            obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 y hyH x hx hxy.symm
            have hA_sp : SquarePath G A := by have := hAyx.seg 0 A.length; simpa [seg] using this
            have hsp : SquarePath G (A ++ P) := by
              apply SquarePath.append hA_sp hP_sp
              · intro v hvA hvP; exact (hmemH v).mp ((hP_mem v).mp hvP) (hAS v hvA)
              · intro _ _
                have h1 := hAyx.adj_dist1 (i := A.length - 1) (by simp)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
                simpa [show A.length - 1 + 1 - A.length = 0 by omega, hP_st.2.1] using h1
              · intro _ _
                have h2 := hAyx.adj_dist2 (i := A.length - 2) (by simp; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
                simpa [show A.length - 2 + 2 - A.length = 0 by omega, hP_st.2.1] using h2
              · intro _ _
                have h2 := hAyx.adj_dist2 (i := A.length - 1) (by simp; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
                simpa [show A.length - 1 + 2 - A.length = 1 by omega, hP_st.2.2] using h2
            have hle := (hS.2 _ hsp).length_le
            rw [List.length_append, hP_len] at hle
            omega
        have h8 := (lemma8 G hS.1 ((hmemH x).mp hx) ((hmemH y).mp hyH) hxy
          (fun k hk h2k => hno_att (S.take k) (fun _ hv => List.mem_of_mem_take hv) (by simp; omega))
          (fun i hi h2i => hno_att (S.drop i).reverse
            (fun _ hv => List.mem_of_mem_drop (List.mem_reverse.mp hv)) (by simp; omega))).2
          (hy_tight y hy).1 (by omega)
        rw [degEdge_singleton] at h8
        change ¬ ((if G.Adj x (S[s / 2]'(by omega)) then 1 else 0) +
          (if G.Adj y (S[s / 2]'(by omega)) then 1 else 0) = 1) at h8
        by_cases h1 : G.Adj x (S[s / 2]'(by omega)) <;> by_cases h2 : G.Adj y (S[s / 2]'(by omega))
        · simp [h1, h2]
        · simp [h1, h2] at h8
        · simp [h1, h2] at h8
        · simp [h1, h2]
      -- Find a vertex v₀ ∈ {S[s / 2], S[s / 2 - 1]} with NO neighbors in K!
      have hex_noK : ∃ v₀ : V, v₀ ∉ K ∧ ∀ z ∈ K, ¬ G.Adj v₀ z := by
        by_cases hxmid : G.Adj x (S[s / 2]'(by omega))
        · -- Every z ∈ K sees S[s / 2], so NO z ∈ K can see S[s / 2 - 1]!
          refine ⟨S[s / 2 - 1]'(by omega), fun hm => (hmemH _).mp (hK_subH hm) (List.getElem_mem _), ?_⟩
          intro z hz hadj
          have hzH : z ∈ H := hK_subH hz
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (K.erase z).card by
            rw [Finset.card_erase_of_mem hz]; omega)
          have hwK : w ∈ K := Finset.mem_of_mem_erase hw
          have hwz : w ≠ z := Finset.ne_of_mem_erase hw
          have hwH : w ∈ H := hK_subH hwK
          have hzw : G.Adj z w := by
            simp only [K, Finset.mem_insert] at hz hwK
            rcases hz with rfl | hzN
            · rcases hwK with rfl | hwN
              · exact absurd rfl hwz
              · exact (Finset.mem_filter.mp hwN).2
            · have hdzH := (hy_tight z hzN).2.1
              have hsub : H.filter (G.Adj z) ⊆ H.erase z := by
                intro a ha; simp only [Finset.mem_filter, Finset.mem_erase] at ha ⊢
                exact ⟨ha.2.ne', ha.1⟩
              have heq : H.filter (G.Adj z) = H.erase z :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hzH]; exact hdzH.ge)
              have hw_in : w ∈ H.erase z := Finset.mem_erase.mpr ⟨hwz, hwH⟩
              rw [← heq] at hw_in
              exact (Finset.mem_filter.mp hw_in).2
          have hz_mid : G.Adj z (S[s / 2]'(by omega)) := by
            simp only [K, Finset.mem_insert] at hz
            rcases hz with rfl | hzN
            · exact hxmid
            · exact (hmid_eq z hzN).mpr hxmid
          have hw_mid : G.Adj w (S[s / 2]'(by omega)) := by
            simp only [K, Finset.mem_insert] at hwK
            rcases hwK with rfl | hwN
            · exact hxmid
            · exact (hmid_eq w hwN).mpr hxmid
          obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 z hzH w hwH hzw
          let A := S.take (s / 2 + 1)
          have hA_len : A.length = s / 2 + 1 := by simp [A]; omega
          have hA_sp : SquarePath G A := by have := hS.1.seg 0 (s / 2 + 1); simpa [seg, A] using this
          have hW_sp : SquarePath G (A ++ P) := by
            apply SquarePath.append hA_sp hP_sp
            · intro v hvA hvP; exact (hmemH v).mp ((hP_mem v).mp hvP) (List.mem_of_mem_take hvA)
            · intro _ _
              simp only [A, hA_len, List.getElem_take, hP_st.2.1]
              have : s / 2 + 1 - 1 = s / 2 := by omega
              simpa [this] using hz_mid.symm
            · intro _ _
              simp only [A, hA_len, List.getElem_take, hP_st.2.1]
              have : s / 2 + 1 - 2 = s / 2 - 1 := by omega
              simpa [this] using hadj
            · intro _ _
              simp only [A, hA_len, List.getElem_take, hP_st.2.2]
              have : s / 2 + 1 - 1 = s / 2 := by omega
              simpa [this] using hw_mid.symm
          have hle := (hS.2 _ hW_sp).length_le
          rw [List.length_append, hA_len, hP_len] at hle
          omega
        · refine ⟨S[s / 2]'(by omega), fun hm => (hmemH _).mp (hK_subH hm) (List.getElem_mem _), ?_⟩
          intro z hz hadj
          simp only [K, Finset.mem_insert] at hz
          rcases hz with rfl | hzN
          · exact hxmid hadj.symm
          · exact hxmid ((hmid_eq z hzN).mp hadj.symm)
      rcases hex_noK with ⟨v₀, hv₀K, hnoK⟩
      have hsub : (Finset.univ : Finset V).filter (G.Adj v₀) ⊆ ((Finset.univ : Finset V).erase v₀) \ K := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true] at hz ⊢
        exact ⟨hz.ne', fun hzK => hnoK z hzK hz⟩
      have hK_sub_e : K ⊆ (Finset.univ : Finset V).erase v₀ := fun z hz =>
        Finset.mem_erase.mpr ⟨fun heq => hv₀K (heq ▸ hz), Finset.mem_univ z⟩
      have hdv₀ : G.degree v₀ ≤ n - 1 - K.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hK_sub_e, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_univ, hcard] at h1
        have h2 : ((Finset.univ : Finset V).filter (G.Adj v₀)).card = G.degree v₀ := by
          rw [← degSet_univ]; rfl
        omega
      have := hdeg v₀
      omega
    -- (3.6): No vertex of H is adjacent to two consecutive vertices of S
    have h36 : ∀ x ∈ H, ∀ i, ∀ (_hi : i + 1 < s),
        ¬ (G.Adj x (S[i]'(by omega)) ∧ G.Adj x (S[i + 1]'(by omega))) := by
      intro x hx i hi ⟨hxi, hxi1⟩
      by_cases hhalf : 2 * i < s
      · obtain ⟨y, hy⟩ := h35 x hx (S[i]'(by omega)) (List.getElem_mem _) hxi
        simp only [commonNbrs, Finset.mem_filter] at hy
        obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 x hx y hy.1 hy.2.1
        let A := (S.drop i).reverse
        have hA_len : A.length = s - i := by simp [A, s]
        have hA_sp : SquarePath G A := (hS.1.drop i).reverse
        have hW_sp : SquarePath G (A ++ P) := by
          apply SquarePath.append hA_sp hP_sp
          · intro v hvA hvP
            exact (hmemH v).mp ((hP_mem v).mp hvP) (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
          · intro _ _
            have hA1 : A[A.length - 1]'(by omega) = S[i]'(by omega) := by
              simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
            rw [hA1, hP_st.2.1]; exact hxi.symm
          · intro _ _
            have hA2 : A[A.length - 2]'(by omega) = S[i + 1]'(by omega) := by
              simp only [A]; rw [List.getElem_reverse]
              simp only [List.length_reverse, List.length_drop, List.getElem_drop]
              congr 1; omega
            rw [hA2, hP_st.2.1]; exact hxi1.symm
          · intro _ _
            have hA1 : A[A.length - 1]'(by omega) = S[i]'(by omega) := by
              simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
            rw [hA1, hP_st.2.2]; exact hy.2.2
        have hle := (hS.2 _ hW_sp).length_le
        rw [List.length_append, hA_len, hP_len] at hle
        omega
      · obtain ⟨y, hy⟩ := h35 x hx (S[i + 1]'(by omega)) (List.getElem_mem _) hxi1
        simp only [commonNbrs, Finset.mem_filter] at hy
        obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 x hx y hy.1 hy.2.1
        let A := S.take (i + 2)
        have hA_len : A.length = i + 2 := by simp [A]; omega
        have hA_sp : SquarePath G A := by have := hS.1.seg 0 (i + 2); simpa [seg, A] using this
        have hW_sp : SquarePath G (A ++ P) := by
          apply SquarePath.append hA_sp hP_sp
          · intro v hvA hvP; exact (hmemH v).mp ((hP_mem v).mp hvP) (List.mem_of_mem_take hvA)
          · intro _ _
            simp only [A, hA_len, List.getElem_take, hP_st.2.1]
            have : i + 2 - 1 = i + 1 := by omega
            simpa [this] using hxi1.symm
          · intro _ _
            simp only [A, hA_len, List.getElem_take, hP_st.2.1]
            have : i + 2 - 2 = i := by omega
            simpa [this] using hxi.symm
          · intro _ _
            simp only [A, hA_len, List.getElem_take, hP_st.2.2]
            have : i + 2 - 1 = i + 1 := by omega
            simpa [this] using hy.2.2
        have hle := (hS.2 _ hW_sp).length_le
        rw [List.length_append, hA_len, hP_len] at hle
        omega
    -- (3.7): h + 1 ≤ s (i.e. 2 * h ≤ n - 1)
    have h37 : h + 1 ≤ s := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hh_pos
      have hdx := hdeg x
      have hdxH := degSet_le_card_sub_one G hx
      have hc := degSet_compl_add G x S.toFinset
      change degSet G x S.toFinset + degSet G x H = G.degree x at hc
      have hpos : 0 < degSet G x S.toFinset := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, List.mem_toFinset] at hu
      obtain ⟨y, hy⟩ := h35 x hx u hu.1 hu.2
      simp only [commonNbrs, Finset.mem_filter] at hy
      obtain ⟨P, hP_sp, hP_st, hP_len, hP_mem⟩ := h33 x hx y hy.1 hy.2.1
      have hu_notP : u ∉ P := fun hm => (hmemH u).mp ((hP_mem u).mp hm) hu.1
      have hsp : SquarePath G (u :: P) := by
        apply SquarePath.cons hP_sp hu_notP
        · intro _; rw [hP_st.2.1]; exact hu.2.symm
        · intro _; rw [hP_st.2.2]; exact hy.2.2
      have hle := (hS.2 _ hsp).length_le
      simp only [List.length_cons, hP_len] at hle
      exact hle
    -- Small-s exclusion: 6 ≤ s!
    have hs_ge6 : 6 ≤ s := by
      by_contra hlt6
      have hcases : s = 4 ∨ s = 5 := by omega
      rcases hcases with hs4 | hs5
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hh_pos
        have hle := degList_le_half_add_one G x S hS.1.1 (fun i hi => h36 x hx i hi)
        have hdxH := degSet_le_card_sub_one G hx
        have hdx := hdeg x
        have hc := degSet_compl_add G x S.toFinset
        change degSet G x S.toFinset + degSet G x H = G.degree x at hc
        change 2 * degSet G x S.toFinset ≤ s + 1 at hle
        omega
      · -- s = 5: every x ∈ H has degSet x S ≥ 3, hence x ≁ S[1]!
        have hno_S1 : ∀ x ∈ H, ¬ G.Adj (S[1]'(by omega)) x := by
          intro x hx hadj
          have hx1 : G.Adj x (S[1]'(by omega)) := hadj.symm
          have hx0 : ¬ G.Adj x (S[0]'(by omega)) := fun h0 => h36 x hx 0 (by omega) ⟨h0, hx1⟩
          have hx2 : ¬ G.Adj x (S[2]'(by omega)) := fun h2 => h36 x hx 1 (by omega) ⟨hx1, h2⟩
          have hx34 : ¬ (G.Adj x (S[3]'(by omega)) ∧ G.Adj x (S[4]'(by omega))) :=
            h36 x hx 3 (by omega)
          have hS5 : S = [S[0]'(by omega), S[1]'(by omega), S[2]'(by omega),
              S[3]'(by omega), S[4]'(by omega)] := by
            apply List.ext_getElem (by simp [s, hs5])
            intro i h1 _
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hle2 : degSet G x S.toFinset ≤ 2 := by
            have hsum : degList G x S = (if G.Adj x (S[0]'(by omega)) then 1 else 0) +
                (if G.Adj x (S[1]'(by omega)) then 1 else 0) +
                (if G.Adj x (S[2]'(by omega)) then 1 else 0) +
                (if G.Adj x (S[3]'(by omega)) then 1 else 0) +
                (if G.Adj x (S[4]'(by omega)) then 1 else 0) := by
              have hnd := hS.1.1
              conv_lhs => rw [hS5]
              rw [hS5] at hnd
              rw [List.nodup_cons] at hnd; rcases hnd with ⟨hn0, hnd⟩
              rw [List.nodup_cons] at hnd; rcases hnd with ⟨hn1, hnd⟩
              rw [List.nodup_cons] at hnd; rcases hnd with ⟨hn2, hnd⟩
              rw [List.nodup_cons] at hnd; rcases hnd with ⟨hn3, _⟩
              rw [degList_cons G x _ hn0, degList_cons G x _ hn1,
                degList_cons G x _ hn2, degList_cons G x _ hn3, degList_singleton]
              omega
            change degList G x S ≤ 2
            simp only [hx0, hx1, hx2, ↓reduceIte] at hsum
            by_cases h3 : G.Adj x (S[3]'(by omega))
            · have h4 : ¬ G.Adj x (S[4]'(by omega)) := fun h => hx34 ⟨h3, h⟩
              simp only [h3, h4, ↓reduceIte] at hsum; omega
            · simp only [h3, ↓reduceIte] at hsum; split_ifs at hsum <;> omega
          have hdxH := degSet_le_card_sub_one G hx
          have hdx := hdeg x
          have hc := degSet_compl_add G x S.toFinset
          change degSet G x S.toFinset + degSet G x H = G.degree x at hc
          omega
        have hdS1H : degSet G (S[1]'(by omega)) H = 0 := by
          unfold degSet; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun x hx => hno_S1 x hx
        have hdS1S : degSet G (S[1]'(by omega)) S.toFinset ≤ 4 := by
          have hS1S : S[1]'(by omega) ∈ S.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          have := degSet_le_card_sub_one G hS1S
          omega
        have hc := degSet_compl_add G (S[1]'(by omega)) S.toFinset
        change degSet G (S[1]'(by omega)) S.toFinset + degSet G (S[1]'(by omega)) H =
          G.degree (S[1]'(by omega)) at hc
        have hd1 := hdeg (S[1]'(by omega))
        omega
    exact fan_kierstead_large_s G hcard hdeg hS hh_pos hh_ge3 hs_ge6 h34 h33 h35 h36 h37

/-- **Fan–Kierstead Theorem (1996):** Any finite simple graph `G` on `n` vertices with
`3 * G.degree v + 1 ≥ 2 * n` for every vertex `v` contains a Hamiltonian square-path. -/
theorem exists_hamiltonian_square_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v + 1) :
    ∃ S : List V, SquarePath G S ∧ S.length = Fintype.card V :=
  exists_hamiltonian_square_path_aux (Fintype.card V) G rfl hdeg

end AignerBrandt
