module

public import AignerBrandt.Lemmas1to6

/-!
# Fan–Kierstead (1996) Lemmas 7–11

Proves Lemmas 7 through 11 of Fan and Kierstead, *Hamiltonian Square-Paths*,
J. Combin. Theory Ser. B 67 (1996), 167–182:
- `lemma7_start_full`, `lemma7_start_drop`, `lemma7_end_full`, `lemma7_end_drop`:
  reordering the end-edges of a cube-path into square-paths.
- `lemma8`: edge degree bound `degEdge G x y S.toFinset ≤ S.length + 1` (with midpoint
  characterization at equality) when no long prefix/suffix attaches to `xy` or `yx`.
- `lemma9_decomp`, `lemma9_left`: `3 * degEdge G x y S.toFinset ≤ 4 * s - 2 * p + 6`
  for optimal `S` and an edge `xy` starting length-`p` square-paths outside `S`.
- `lemma10`: `degEdge G x y S.toFinset ≤ S.length + 1` for every edge `xy` in `G - S`
  when `∀ v ∉ S, 3 * G.degree v + 1 ≥ 2 * n`.
- `lemma11`: Hamiltonian square-path starting at any ordered edge under `3 * δ ≥ 2n`
  and `3 * (d(u) + d(v)) ≥ 5 * (n - 1)` for all edges `uv`.
-/

@[expose] public section

open SimpleGraph

namespace AignerBrandt

variable {V : Type*}

/-! ### Reusable Combinatorial Helpers -/

lemma finset_sum_le_sum {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma finset_filter_card_add_neg {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma SquarePath.drop {G : SimpleGraph V} {S : List V} (hS : SquarePath G S) (i : ℕ) :
    SquarePath G (S.drop i) := by
  have := hS.seg i (S.length - i)
  rwa [show AignerBrandt.seg S i (S.length - i) = S.drop i by
    simp [AignerBrandt.seg, List.take_of_length_le]] at this

lemma SquarePath.take {G : SimpleGraph V} {S : List V} (hS : SquarePath G S) (k : ℕ) :
    SquarePath G (S.take k) := by
  have := hS.seg 0 k
  simpa [AignerBrandt.seg] using this

section Helpers
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

omit [DecidableEq V] in
lemma degEdge_singleton (x y z : V) :
    degEdge G x y {z} = (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  simp [degEdge, degSet_singleton]

omit [DecidableEq V] in
lemma degEdge_singleton_le_two (x y z : V) : degEdge G x y {z} ≤ 2 := by
  rw [degEdge_singleton]; split_ifs <;> omega

omit [DecidableEq V] in
lemma degEdge_singleton_eq_two_iff (x y z : V) :
    degEdge G x y {z} = 2 ↔ G.Adj x z ∧ G.Adj y z := by
  rw [degEdge_singleton]; split_ifs <;> simp_all

omit [DecidableEq V] in
lemma degEdge_singleton_eq_zero_iff (x y z : V) :
    degEdge G x y {z} = 0 ↔ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  rw [degEdge_singleton]; split_ifs <;> simp_all

lemma degEdge_list_eq_sum (x y : V) {L : List V} (hnd : L.Nodup) :
    degEdge G x y L.toFinset =
      ∑ i ∈ Finset.range L.length,
        if h : i < L.length then degEdge G x y {L[i]} else 0 := by
  unfold degEdge
  have hx := degList_eq_card_range G x hnd
  have hy := degList_eq_card_range G y hnd
  change degList G x L + degList G y L = _
  rw [hx, hy, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < L.length := Finset.mem_range.mp hi
  simp [hlt, degSet_singleton]

lemma degEdge_seg_add (x y : V) {S : List V} (hnd : S.Nodup) (a q₁ q₂ : ℕ) :
    degEdge G x y (seg S a (q₁ + q₂)).toFinset =
      degEdge G x y (seg S a q₁).toFinset + degEdge G x y (seg S (a + q₁) q₂).toFinset := by
  unfold degEdge
  have hx := degList_seg_add G x hnd a q₁ q₂
  have hy := degList_seg_add G y hnd a q₁ q₂
  change degList G x (seg S a (q₁ + q₂)) + degList G y (seg S a (q₁ + q₂)) =
    degList G x (seg S a q₁) + degList G y (seg S a q₁) +
    (degList G x (seg S (a + q₁) q₂) + degList G y (seg S (a + q₁) q₂))
  omega

/-- Abstract `(2, 0)`-block pairing bound on a sequence `w : ℕ → ℕ` of values in `{0, 1, 2}`:
if every `2` is immediately followed by `0` and the last element is `≤ 1`, then
`∑ i < q, w i ≤ q`, and at equality every `0` is immediately preceded by `2`. -/
lemma sum_pair_bound (w : ℕ → ℕ) :
    ∀ q, (∀ i < q, w i ≤ 2) →
      (∀ i, i + 1 < q → w i = 2 → w (i + 1) = 0) →
      (1 ≤ q → w (q - 1) ≤ 1) →
      (∑ i ∈ Finset.range q, w i ≤ q) ∧
      (∑ i ∈ Finset.range q, w i = q →
        ∀ i < q, w i = 0 → 1 ≤ i ∧ w (i - 1) = 2) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hle2 h20 hlast
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨by simp, fun _ i hi => by omega⟩
    · have hq1 : 1 ≤ q := by omega
      have hwl : w (q - 1) ≤ 1 := hlast hq1
      have hsplit1 : ∑ i ∈ Finset.range q, w i =
          (∑ i ∈ Finset.range (q - 1), w i) + w (q - 1) := by
        have hEq : q = (q - 1) + 1 := by omega
        conv_lhs => rw [hEq, Finset.sum_range_succ]
      by_cases hwl1 : w (q - 1) = 1
      · -- Then w (q - 2) ≤ 1 (if q ≥ 2), since w (q - 2) = 2 would force w (q - 1) = 0
        have hprev := ih (q - 1) (by omega)
          (fun i hi => hle2 i (by omega))
          (fun i hi h2 => h20 i (by omega) h2)
          (fun hq2 => by
            have hle := hle2 (q - 2) (by omega)
            have hq2' : q - 1 - 1 = q - 2 := by omega
            rw [hq2']
            by_contra hgt
            have h2 : w (q - 2) = 2 := by omega
            have h0 := h20 (q - 2) (by omega) h2
            have : q - 2 + 1 = q - 1 := by omega
            rw [this] at h0; omega)
        refine ⟨by omega, fun heq i hi hwi0 => ?_⟩
        have hlt : i < q - 1 := by
          by_contra hge
          have : i = q - 1 := by omega
          subst this; omega
        exact hprev.2 (by omega) i hlt hwi0
      · have hwl0 : w (q - 1) = 0 := by omega
        by_cases hq_eq1 : q = 1
        · subst hq_eq1
          refine ⟨by simp [hwl0], fun heq => by simp [hwl0] at heq⟩
        · have hq2 : 2 ≤ q := by omega
          by_cases hprev2 : w (q - 2) = 2
          · -- Pair off (w (q - 2) = 2, w (q - 1) = 0)
            have hsplit2 : ∑ i ∈ Finset.range q, w i =
                (∑ i ∈ Finset.range (q - 2), w i) + w (q - 2) + w (q - 1) := by
              rw [hsplit1]
              congr 1
              have hEq : q - 1 = (q - 2) + 1 := by omega
              rw [hEq, Finset.sum_range_succ]
            have hprev := ih (q - 2) (by omega)
              (fun i hi => hle2 i (by omega))
              (fun i hi h2 => h20 i (by omega) h2)
              (fun hq3 => by
                have hle := hle2 (q - 3) (by omega)
                have hq3' : q - 2 - 1 = q - 3 := by omega
                rw [hq3']
                by_contra hgt
                have h2 : w (q - 3) = 2 := by omega
                have h0 := h20 (q - 3) (by omega) h2
                have : q - 3 + 1 = q - 2 := by omega
                rw [this] at h0; omega)
            refine ⟨by omega, fun heq i hi hwi0 => ?_⟩
            by_cases hlt : i < q - 2
            · exact hprev.2 (by omega) i hlt hwi0
            · have hi_eq : i = q - 1 := by
                by_contra hne
                have : i = q - 2 := by omega
                subst this; omega
              subst hi_eq
              exact ⟨by omega, by simpa [show q - 1 - 1 = q - 2 by omega] using hprev2⟩
          · -- w (q - 2) ≤ 1, so sum ≤ (q - 1) + 0 < q!
            have hprev := ih (q - 1) (by omega)
              (fun i hi => hle2 i (by omega))
              (fun i hi h2 => h20 i (by omega) h2)
              (fun _ => by
                have hq2' : q - 1 - 1 = q - 2 := by omega
                rw [hq2']
                have := hle2 (q - 2) (by omega); omega)
            refine ⟨by omega, fun heq => by omega⟩

omit [DecidableEq V] in
/-- Double counting edges between two `Finset`s. -/
lemma sum_degSet_comm (A B : Finset V) :
    ∑ a ∈ A, degSet G a B = ∑ b ∈ B, degSet G b A := by
  simp only [degSet, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp [G.adj_comm]

/-- Any `Finset` of size `≥ 3` has three distinct elements whose weight sum is at most
`3 / |P|` of the total weight. -/
lemma exists_min_triple {P : Finset V} (hP : 3 ≤ P.card) (f : V → ℕ) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      P.card * (f a + f b + f c) ≤ 3 * ∑ v ∈ P, f v := by
  have hne1 : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haP, hamin⟩ := P.exists_min_image f hne1
  have hne2 : (P.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haP]; omega)
  obtain ⟨b, hbP, hbmin⟩ := (P.erase a).exists_min_image f hne2
  have hb_in : b ∈ P := Finset.mem_of_mem_erase hbP
  have hab : a ≠ b := (Finset.ne_of_mem_erase hbP).symm
  have hne3 : ((P.erase a).erase b).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hbP, Finset.card_erase_of_mem haP]; omega)
  obtain ⟨c, hcP, hcmin⟩ := ((P.erase a).erase b).exists_min_image f hne3
  have hc_in : c ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcP)
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hcP).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hcP)).symm
  refine ⟨a, haP, b, hb_in, c, hc_in, hab, hbc, hac, ?_⟩
  have hfab : f a ≤ f b := hamin b hb_in
  have hfbc : f b ≤ f c := hbmin c (Finset.mem_of_mem_erase hcP)
  have hsum_split : ∑ v ∈ P, f v = f a + f b + ∑ v ∈ (P.erase a).erase b, f v := by
    rw [← Finset.add_sum_erase _ _ haP, ← Finset.add_sum_erase _ _ hbP, Nat.add_assoc]
  have hrest_ge : (P.card - 2) * f c ≤ ∑ v ∈ (P.erase a).erase b, f v := by
    have hcard : ((P.erase a).erase b).card = P.card - 2 := by
      rw [Finset.card_erase_of_mem hbP, Finset.card_erase_of_mem haP]; omega
    calc (P.card - 2) * f c = ∑ _v ∈ (P.erase a).erase b, f c := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ v ∈ (P.erase a).erase b, f v := finset_sum_le_sum (fun v hv => hcmin v hv)
  have hmul : P.card * (f a + f b + f c) ≤ 3 * (f a + f b + (P.card - 2) * f c) := by
    have h1 : (P.card - 3) * (f a + f b) ≤ (P.card - 3) * (2 * f c) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (P.card - 3) * (2 * f c) = 2 * ((P.card - 3) * f c) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (P.card - 3) 2, Nat.mul_assoc]
    have h3 : P.card * (f a + f b + f c) =
        3 * (f a + f b + f c) + (P.card - 3) * (f a + f b) + (P.card - 3) * f c := by
      have hcard : P.card = 3 + (P.card - 3) := by omega
      conv_lhs => rw [hcard]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have h4 : 3 * (f a + f b + (P.card - 2) * f c) =
        3 * (f a + f b + f c) + 3 * ((P.card - 3) * f c) := by
      have hcard2 : P.card - 2 = 1 + (P.card - 3) := by omega
      rw [hcard2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    omega
  omega

omit [DecidableRel G.Adj] [DecidableEq V] in
/-- A `Nodup` list whose elements form a clique in `G` is a `SquarePath` (in fact `CubePath`). -/
lemma SquarePath.of_clique {P : List V} (hnd : P.Nodup)
    (hcl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) : SquarePath G P :=
  (CubePath.of_clique hnd hcl).1

end Helpers

/-! ### Lemma 7: Reordering End-Edges of a Cube-Path -/

section Lemma7
variable (G : SimpleGraph V)

/-- **Fan–Kierstead Lemma 7 (full length, start end):** From a cube-path `P` of length `p ≥ 3`,
there are square-paths of length `p` on the same vertices starting at each ordered edge
`(P[0], P[1])`, `(P[1], P[0])`, `(P[0], P[2])`, `(P[2], P[0])`. -/
lemma lemma7_start_full {P : List V} (hP : CubePath G P) (hp : 3 ≤ P.length) :
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[0]'(by omega)) (P[1]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[1]'(by omega)) (P[0]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[0]'(by omega)) (P[2]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[2]'(by omega)) (P[0]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) := by
  have hnd := List.nodup_iff_injective_getElem.mp hP.1.1
  have hne : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
    fun {i j} hi hj hne heq => hne (congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
  have hmem_drop : ∀ k i (hi : i < k) (hik : i < P.length), P[i] ∉ P.drop k := by
    intro k i hi hik hmem
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_drop, List.getElem_drop] at hj heq
    exact hne hik (by omega) (by omega) heq.symm
  have hdrop2_sp : SquarePath G (P.drop 2) := hP.1.drop 2
  have hdrop3_sp : SquarePath G (P.drop 3) := hP.1.drop 3
  have hP0_drop2 : SquarePath G (P[0]'(by omega) :: P.drop 2) := by
    apply SquarePath.cons hdrop2_sp (hmem_drop 2 0 (by omega) (by omega))
    · intro _; simp only [List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist2 (i := 0) (by omega)
    · intro hb; simp only [List.length_drop] at hb
      simp only [List.getElem_drop]
      exact hP.2 0 (by omega)
  have hQ2_sp : SquarePath G (P[1]'(by omega) :: P[0]'(by omega) :: P.drop 2) := by
    apply SquarePath.cons hP0_drop2
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hmem_drop 2 1 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact (hP.1.adj_dist1 (i := 0) (by omega)).symm
    · intro _; simp only [List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist1 (i := 1) (by omega)
  have hP1_drop3 : SquarePath G (P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hdrop3_sp (hmem_drop 3 1 (by omega) (by omega))
    · intro hb; simp only [List.length_drop] at hb
      simp only [List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist2 (i := 1) (by omega)
    · intro hb; simp only [List.length_drop] at hb
      simp only [List.getElem_drop]
      exact hP.2 1 (by omega)
  have hQ3_tail : SquarePath G (P[2]'(by omega) :: P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hP1_drop3
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hmem_drop 3 2 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact (hP.1.adj_dist1 (i := 1) (by omega)).symm
    · intro hb; simp only [List.length_cons, List.length_drop] at hb
      simp only [List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist1 (i := 2) (by omega)
  have hQ3_sp : SquarePath G (P[0]'(by omega) :: P[2]'(by omega) :: P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hQ3_tail
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega),
        hne (by omega) (by omega) (by omega), hmem_drop 3 0 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact hP.1.adj_dist2 (i := 0) (by omega)
    · intro _; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact hP.1.adj_dist1 (i := 0) (by omega)
  have hQ4_tail : SquarePath G (P[0]'(by omega) :: P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hP1_drop3
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hmem_drop 3 0 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact hP.1.adj_dist1 (i := 0) (by omega)
    · intro hb; simp only [List.length_cons, List.length_drop] at hb
      simp only [List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      exact hP.2 0 (by omega)
  have hQ4_sp : SquarePath G (P[2]'(by omega) :: P[0]'(by omega) :: P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hQ4_tail
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega),
        hne (by omega) (by omega) (by omega), hmem_drop 3 2 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact (hP.1.adj_dist2 (i := 0) (by omega)).symm
    · intro _; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact (hP.1.adj_dist1 (i := 1) (by omega)).symm
  refine ⟨⟨P, hP.1, ⟨by omega, rfl, rfl⟩, rfl, fun _ => Iff.rfl⟩,
    ⟨P[1] :: P[0] :: P.drop 2, hQ2_sp, ⟨by simp, rfl, rfl⟩, by simp; omega, ?_⟩,
    ⟨P[0] :: P[2] :: P[1] :: P.drop 3, hQ3_sp, ⟨by simp, rfl, rfl⟩, by simp; omega, ?_⟩,
    ⟨P[2] :: P[0] :: P[1] :: P.drop 3, hQ4_sp, ⟨by simp, rfl, rfl⟩, by simp; omega, ?_⟩⟩
  · intro v
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | hv)
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.mem_of_mem_drop hv
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      by_cases h0 : i = 0
      · subst h0; exact Or.inr (Or.inl rfl)
      · by_cases h1 : i = 1
        · subst h1; exact Or.inl rfl
        · right; right
          have : P[i] = (P.drop 2)[i - 2]'(by simp; omega) := by simp [show 2 + (i - 2) = i by omega]
          rw [this]; exact List.getElem_mem _
  · intro v
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | rfl | hv)
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.mem_of_mem_drop hv
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      by_cases h0 : i = 0
      · subst h0; exact Or.inl rfl
      · by_cases h1 : i = 1
        · subst h1; exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases h2 : i = 2
          · subst h2; exact Or.inr (Or.inl rfl)
          · right; right; right
            have : P[i] = (P.drop 3)[i - 3]'(by simp; omega) := by simp [show 3 + (i - 3) = i by omega]
            rw [this]; exact List.getElem_mem _
  · intro v
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | rfl | hv)
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.mem_of_mem_drop hv
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      by_cases h0 : i = 0
      · subst h0; exact Or.inr (Or.inl rfl)
      · by_cases h1 : i = 1
        · subst h1; exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases h2 : i = 2
          · subst h2; exact Or.inl rfl
          · right; right; right
            have : P[i] = (P.drop 3)[i - 3]'(by simp; omega) := by simp [show 3 + (i - 3) = i by omega]
            rw [this]; exact List.getElem_mem _

/-- **Fan–Kierstead Lemma 7 (length `p - 1`, start end):** From a cube-path `P` of length `p ≥ 3`,
there are square-paths of length `p - 1` inside `P` starting at `(P[1], P[2])` and `(P[2], P[1])`. -/
lemma lemma7_start_drop {P : List V} (hP : CubePath G P) (hp : 3 ≤ P.length) :
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[1]'(by omega)) (P[2]'(by omega)) ∧
      Q.length = P.length - 1 ∧ ∀ v ∈ Q, v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[2]'(by omega)) (P[1]'(by omega)) ∧
      Q.length = P.length - 1 ∧ ∀ v ∈ Q, v ∈ P) := by
  have hnd := List.nodup_iff_injective_getElem.mp hP.1.1
  have hne : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
    fun {i j} hi hj hne heq => hne (congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
  have hmem_drop : ∀ k i (hi : i < k) (hik : i < P.length), P[i] ∉ P.drop k := by
    intro k i hi hik hmem
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_drop, List.getElem_drop] at hj heq
    exact hne hik (by omega) (by omega) heq.symm
  have hdrop1_sp : SquarePath G (P.drop 1) := hP.1.drop 1
  have hdrop3_sp : SquarePath G (P.drop 3) := hP.1.drop 3
  have hP1_drop3 : SquarePath G (P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hdrop3_sp (hmem_drop 3 1 (by omega) (by omega))
    · intro hb; simp only [List.length_drop] at hb
      simp only [List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist2 (i := 1) (by omega)
    · intro hb; simp only [List.length_drop] at hb
      simp only [List.getElem_drop]
      exact hP.2 1 (by omega)
  have hQ2_sp : SquarePath G (P[2]'(by omega) :: P[1]'(by omega) :: P.drop 3) := by
    apply SquarePath.cons hP1_drop3
    · simp only [List.mem_cons, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hmem_drop 3 2 (by omega) (by omega)⟩
    · intro _; simp only [List.getElem_cons_zero]
      exact (hP.1.adj_dist1 (i := 1) (by omega)).symm
    · intro hb; simp only [List.length_cons, List.length_drop] at hb
      simp only [List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      exact hP.1.adj_dist1 (i := 2) (by omega)
  refine ⟨⟨P.drop 1, hdrop1_sp, ⟨by simp; omega, by simp, by simp⟩, by simp,
      fun _ hv => List.mem_of_mem_drop hv⟩,
    ⟨P[2] :: P[1] :: P.drop 3, hQ2_sp, ⟨by simp, rfl, rfl⟩, by simp; omega, ?_⟩⟩
  intro v hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl | rfl | hv
  · exact List.getElem_mem _
  · exact List.getElem_mem _
  · exact List.mem_of_mem_drop hv

/-- Lemma 7 at the right end of a cube-path `P` (via `P.reverse`). -/
lemma lemma7_end_full {P : List V} (hP : CubePath G P) (hp : 3 ≤ P.length) :
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 1]'(by omega)) (P[P.length - 2]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 1]'(by omega)) (P[P.length - 3]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 3]'(by omega)) (P[P.length - 1]'(by omega)) ∧
      Q.length = P.length ∧ ∀ v, v ∈ Q ↔ v ∈ P) := by
  have hrev := lemma7_start_full G hP.reverse (by simpa using hp)
  have h0 : P.reverse[0]'(by simp; omega) = P[P.length - 1]'(by omega) := by
    rw [List.getElem_reverse]; simp
  have h1 : P.reverse[1]'(by simp; omega) = P[P.length - 2]'(by omega) := by
    rw [List.getElem_reverse]; congr 1
  have h2 : P.reverse[2]'(by simp; omega) = P[P.length - 3]'(by omega) := by
    rw [List.getElem_reverse]; congr 1
  simpa [h0, h1, h2] using hrev

lemma lemma7_end_drop {P : List V} (hP : CubePath G P) (hp : 3 ≤ P.length) :
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 2]'(by omega)) (P[P.length - 3]'(by omega)) ∧
      Q.length = P.length - 1 ∧ ∀ v ∈ Q, v ∈ P) ∧
    (∃ Q, SquarePath G Q ∧ StartsAt Q (P[P.length - 3]'(by omega)) (P[P.length - 2]'(by omega)) ∧
      Q.length = P.length - 1 ∧ ∀ v ∈ Q, v ∈ P) := by
  have hrev := lemma7_start_drop G hP.reverse (by simpa using hp)
  have h1 : P.reverse[1]'(by simp; omega) = P[P.length - 2]'(by omega) := by
    rw [List.getElem_reverse]; congr 1
  have h2 : P.reverse[2]'(by simp; omega) = P[P.length - 3]'(by omega) := by
    rw [List.getElem_reverse]; congr 1
  simpa [h1, h2] using hrev

end Lemma7

/-! ### Lemma 8 -/

section Lemma8
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- **Fan–Kierstead Lemma 8:** If `S` is a square-path, `xy` is an edge disjoint from `S`,
and no forward prefix or reversed suffix `Q` of `S` with `2 * |Q| ≥ |S| + 2` extends to
`Q ++ [x, y]` or `Q ++ [y, x]`, then `degEdge G x y S.toFinset ≤ S.length + 1`, and at
equality `degEdge G x y {S[S.length / 2]} ≠ 1`. -/
theorem lemma8 {S : List V} (hS : SquarePath G S) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : G.Adj x y)
    (hno_fwd : ∀ k, k ≤ S.length → S.length + 2 ≤ 2 * k →
      ¬ SquarePath G (S.take k ++ [x, y]) ∧ ¬ SquarePath G (S.take k ++ [y, x]))
    (hno_bwd : ∀ i, i ≤ S.length → S.length + 2 ≤ 2 * (S.length - i) →
      ¬ SquarePath G ((S.drop i).reverse ++ [x, y]) ∧ ¬ SquarePath G ((S.drop i).reverse ++ [y, x])) :
    degEdge G x y S.toFinset ≤ S.length + 1 ∧
    (degEdge G x y S.toFinset = S.length + 1 →
      ∀ hm : S.length / 2 < S.length, degEdge G x y {S[S.length / 2]} ≠ 1) := by
  let s := S.length
  let w : ℕ → ℕ := fun i => if h : i < s then degEdge G x y {S[i]} else 0
  have hw_le2 : ∀ i, w i ≤ 2 := fun i => by
    dsimp [w]; split_ifs with h
    · exact degEdge_singleton_le_two G x y _
    · omega
  have hsum : degEdge G x y S.toFinset = ∑ i ∈ Finset.range s, w i :=
    degEdge_list_eq_sum G x y hS.1
  let N := (Finset.range s).filter (fun i => w i = 2)
  let Z := (Finset.range s).filter (fun i => w i = 0)
  have hbalance : (∑ i ∈ Finset.range s, w i) + Z.card = s + N.card := by
    simp only [Z, N, Finset.card_filter]
    have hconst : s = ∑ _i ∈ Finset.range s, (1 : ℕ) := by simp
    rw [← Finset.sum_add_distrib]
    conv_rhs => arg 1; rw [hconst]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hw_le2 i
    split_ifs <;> omega
  let N₁ := N.filter (fun i => i < s / 2)
  let N₂ := N.filter (fun i => s / 2 < i)
  -- For i ∈ N₁, w (i + 1) = 0
  have hN1_zero : ∀ i ∈ N₁, i + 1 < s ∧ w (i + 1) = 0 := by
    intro i hi
    simp only [N₁, N, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨⟨his, hwi2⟩, hilt⟩
    have hi1 : i + 1 < s := by omega
    refine ⟨hi1, ?_⟩
    dsimp [w] at hwi2 ⊢
    rw [dite_eq_left his] at hwi2
    rw [dite_eq_left hi1]
    rw [degEdge_singleton_eq_two_iff] at hwi2
    rw [degEdge_singleton_eq_zero_iff]
    have hdrop_sp : SquarePath G (S.drop i).reverse := (hS.drop i).reverse
    have hdrop_len : (S.drop i).reverse.length = s - i := by simp [s]
    have hdisj_xy : (S.drop i).reverse.Disjoint [x, y] := by
      intro v hv1 hv2
      have hvS : v ∈ S := List.mem_of_mem_drop (List.mem_reverse.mp hv1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl
      · exact hx hvS
      · exact hy hvS
    have hdisj_yx : (S.drop i).reverse.Disjoint [y, x] := by
      intro v hv1 hv2
      have hvS : v ∈ S := List.mem_of_mem_drop (List.mem_reverse.mp hv1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl
      · exact hy hvS
      · exact hx hvS
    have hlast1 : (S.drop i).reverse[(S.drop i).reverse.length - 1]'(by omega) = S[i] := by
      rw [List.getElem_reverse]; simp [List.getElem_drop]
    have hlast2 : (S.drop i).reverse[(S.drop i).reverse.length - 2]'(by omega) = S[i + 1] := by
      rw [List.getElem_reverse]; simp only [List.length_drop, List.getElem_drop]
      congr 1; omega
    constructor
    · intro hx1
      apply (hno_bwd i (by omega) (by omega)).1
      apply SquarePath.append hdrop_sp (SquarePath.pair hxy) hdisj_xy
      · intro _ _; rw [hlast1]; simpa using hwi2.1.symm
      · intro _ _; rw [hlast2]; simpa using hx1.symm
      · intro _ _; rw [hlast1]; simpa using hwi2.2.symm
    · intro hy1
      apply (hno_bwd i (by omega) (by omega)).2
      apply SquarePath.append hdrop_sp (SquarePath.pair hxy.symm) hdisj_yx
      · intro _ _; rw [hlast1]; simpa using hwi2.2.symm
      · intro _ _; rw [hlast2]; simpa using hy1.symm
      · intro _ _; rw [hlast1]; simpa using hwi2.1.symm
  -- For i ∈ N₂, 1 ≤ i and w (i - 1) = 0
  have hN2_zero : ∀ i ∈ N₂, 1 ≤ i ∧ w (i - 1) = 0 := by
    intro i hi
    simp only [N₂, N, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨⟨his, hwi2⟩, higt⟩
    have hi1 : 1 ≤ i := by omega
    refine ⟨hi1, ?_⟩
    dsimp [w] at hwi2 ⊢
    rw [dite_eq_left his] at hwi2
    rw [dite_eq_left (by omega : i - 1 < s)]
    rw [degEdge_singleton_eq_two_iff] at hwi2
    rw [degEdge_singleton_eq_zero_iff]
    have htake_sp : SquarePath G (S.take (i + 1)) := by
      have := hS.seg 0 (i + 1); simpa [seg] using this
    have htake_len : (S.take (i + 1)).length = i + 1 := by simp; omega
    have hdisj_xy : (S.take (i + 1)).Disjoint [x, y] := by
      intro v hv1 hv2
      have hvS : v ∈ S := List.mem_of_mem_take hv1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl
      · exact hx hvS
      · exact hy hvS
    have hdisj_yx : (S.take (i + 1)).Disjoint [y, x] := by
      intro v hv1 hv2
      have hvS : v ∈ S := List.mem_of_mem_take hv1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl
      · exact hy hvS
      · exact hx hvS
    have hlast1 : (S.take (i + 1))[(S.take (i + 1)).length - 1]'(by omega) = S[i] := by
      simp [htake_len]
    have hlast2 : (S.take (i + 1))[(S.take (i + 1)).length - 2]'(by omega) = S[i - 1] := by
      simp [htake_len, show i + 1 - 2 = i - 1 by omega]
    constructor
    · intro hx1
      apply (hno_fwd (i + 1) (by omega) (by omega)).1
      apply SquarePath.append htake_sp (SquarePath.pair hxy) hdisj_xy
      · intro _ _; rw [hlast1]; simpa using hwi2.1.symm
      · intro _ _; rw [hlast2]; simpa using hx1.symm
      · intro _ _; rw [hlast1]; simpa using hwi2.2.symm
    · intro hy1
      apply (hno_fwd (i + 1) (by omega) (by omega)).2
      apply SquarePath.append htake_sp (SquarePath.pair hxy.symm) hdisj_yx
      · intro _ _; rw [hlast1]; simpa using hwi2.2.symm
      · intro _ _; rw [hlast2]; simpa using hy1.symm
      · intro _ _; rw [hlast1]; simpa using hwi2.1.symm
  let A := N₁.image (· + 1)
  let B := N₂.image (· - 1)
  have hA_card : A.card = N₁.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hB_card : B.card = N₂.card := by
    apply Finset.card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (hN2_zero i₁ hi₁).1
    have h2 := (hN2_zero i₂ hi₂).1
    dsimp at heq; omega
  have hAB_sub_Z : A ∪ B ⊆ Z := by
    intro j hj
    simp only [Finset.mem_union, A, B, Finset.mem_image] at hj
    rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨hlt, hz⟩ := hN1_zero i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hz⟩
    · obtain ⟨h1, hz⟩ := hN2_zero i hi
      have his := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
  have hAB_inter_sub : A ∩ B ⊆ {s / 2} := by
    intro j hj
    simp only [Finset.mem_inter, A, B, Finset.mem_image, Finset.mem_singleton] at hj ⊢
    rcases hj with ⟨⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, heq⟩⟩
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  have hAB_inter_le1 : (A ∩ B).card ≤ 1 := by
    calc (A ∩ B).card ≤ ({s / 2} : Finset ℕ).card := Finset.card_le_card hAB_inter_sub
      _ = 1 := Finset.card_singleton _
  have hZ_ge : N₁.card + N₂.card ≤ Z.card + (A ∩ B).card := by
    have h1 : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ Z.card := Finset.card_le_card hAB_sub_Z
    omega
  have hN_split : N.card = N₁.card + N₂.card + (if s / 2 ∈ N then 1 else 0) := by
    have hdisj12 : Disjoint N₁ N₂ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : N = (N₁ ∪ N₂) ∪ (if s / 2 ∈ N then {s / 2} else ∅) := by
      ext i
      simp only [Finset.mem_union, N₁, N₂, Finset.mem_filter]
      split_ifs with hm
      · simp only [Finset.mem_singleton]
        constructor
        · intro hi
          by_cases hlt : i < s / 2
          · exact Or.inl (Or.inl ⟨hi, hlt⟩)
          · by_cases hgt : s / 2 < i
            · exact Or.inl (Or.inr ⟨hi, hgt⟩)
            · exact Or.inr (by omega)
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | rfl) <;> assumption
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · intro hi
          by_cases hlt : i < s / 2
          · exact Or.inl ⟨hi, hlt⟩
          · by_cases hgt : s / 2 < i
            · exact Or.inr ⟨hi, hgt⟩
            · have heqi : i = s / 2 := by omega
              subst heqi; exact absurd hi hm
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> assumption
    have hdisj_mid : Disjoint (N₁ ∪ N₂) (if s / 2 ∈ N then {s / 2} else ∅) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      split_ifs at hi2 with hm
      · simp only [Finset.mem_singleton] at hi2; subst hi2
        simp only [Finset.mem_union, N₁, N₂, Finset.mem_filter] at hi1
        rcases hi1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact absurd hi2 (Finset.notMem_empty _)
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj_mid, Finset.card_union_of_disjoint hdisj12]
    split_ifs <;> simp
  have hinter_zero_of_ne0 : w (s / 2) ≠ 0 → (A ∩ B).card = 0 := by
    intro hne0
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hjeq : j = s / 2 := Finset.mem_singleton.mp (hAB_inter_sub hj)
    subst hjeq
    have hjZ : s / 2 ∈ Z := hAB_sub_Z (Finset.mem_union_left B (Finset.mem_inter.mp hj).1)
    exact hne0 (Finset.mem_filter.mp hjZ).2
  constructor
  · by_cases hm : s / 2 ∈ N
    · have hwm2 : w (s / 2) = 2 := (Finset.mem_filter.mp hm).2
      have h0 := hinter_zero_of_ne0 (by omega)
      simp only [hm, ↓reduceIte] at hN_split
      omega
    · simp only [hm, ↓reduceIte] at hN_split
      omega
  · intro heq hm hmid1
    have hwm1 : w (s / 2) = 1 := by dsimp [w]; rw [dite_eq_left hm]; exact hmid1
    have hnotN : s / 2 ∉ N := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have h0 := hinter_zero_of_ne0 (by omega)
    simp only [hnotN, ↓reduceIte] at hN_split
    omega

end Lemma8

/-! ### Lemma 9 -/

section Lemma9
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Decomposition of an optimal square-path `S` (`s ≥ 2p + 2`) with respect to an edge `xy`
starting length-`≥ p` square-paths outside `S`, into prefix `seg S 0 q`, middle
`seg S q (s - q - q')`, and suffix `seg S (s - q') q'` with `q, q' ∈ {p, p + 1}`. -/
lemma lemma9_decomp {S : List V} (hS : IsOptimal G S) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S)
    {p : ℕ} (hp : 2 ≤ p) (hs : 2 * p + 2 ≤ S.length)
    (hP1 : ∃ P₁, SquarePath G P₁ ∧ StartsAt P₁ x y ∧ P₁.Disjoint S ∧ p ≤ P₁.length)
    (hP2 : ∃ P₂, SquarePath G P₂ ∧ StartsAt P₂ y x ∧ P₂.Disjoint S ∧ p ≤ P₂.length)
    {q q' : ℕ}
    (hq_def : q = if degEdge G x y {S[p]'(by omega)} ≤ 1 then p + 1 else p)
    (hq'_def : q' = if degEdge G x y {S[S.length - 1 - p]'(by omega)} ≤ 1 then p + 1 else p) :
    (∀ i (hi : i < p), degEdge G x y {S[i]'(by omega)} = 2 → degEdge G x y {S[i + 1]'(by omega)} = 0) ∧
    (degEdge G x y (seg S 0 q).toFinset ≤ q) ∧
    (degEdge G x y (seg S 0 q).toFinset = q →
      ∀ i (hi : i < q), degEdge G x y {S[i]'(by have : q ≤ p + 1 := by { rw [hq_def]; split_ifs <;> omega }; omega)} = 0 →
        1 ≤ i ∧ degEdge G x y {S[i - 1]'(by have : q ≤ p + 1 := by { rw [hq_def]; split_ifs <;> omega }; omega)} = 2) ∧
    (degEdge G x y (seg S (S.length - q') q').toFinset ≤ q') ∧
    (degEdge G x y (seg S (S.length - q') q').toFinset = q' →
      ∀ i (hi : i < q'), degEdge G x y {S[S.length - 1 - i]'(by have : q' ≤ p + 1 := by { rw [hq'_def]; split_ifs <;> omega }; omega)} = 0 →
        1 ≤ i ∧ degEdge G x y {S[S.length - 1 - (i - 1)]'(by have : q' ≤ p + 1 := by { rw [hq'_def]; split_ifs <;> omega }; omega)} = 2) ∧
    (degEdge G x y S.toFinset =
      degEdge G x y (seg S 0 q).toFinset +
      degEdge G x y (seg S q (S.length - q - q')).toFinset +
      degEdge G x y (seg S (S.length - q') q').toFinset) := by
  -- Helper proving the prefix property for any optimal path S'
  have hprefix : ∀ (S' : List V) (hS' : IsOptimal G S') (hx' : x ∉ S') (hy' : y ∉ S')
      (hs' : 2 * p + 2 ≤ S'.length)
      (hP1' : ∃ P₁, SquarePath G P₁ ∧ StartsAt P₁ x y ∧ P₁.Disjoint S' ∧ p ≤ P₁.length)
      (hP2' : ∃ P₂, SquarePath G P₂ ∧ StartsAt P₂ y x ∧ P₂.Disjoint S' ∧ p ≤ P₂.length)
      (q₀ : ℕ) (hq₀ : q₀ = if degEdge G x y {S'[p]'(by omega)} ≤ 1 then p + 1 else p),
      (∀ i (hi : i < p), degEdge G x y {S'[i]'(by omega)} = 2 → degEdge G x y {S'[i + 1]'(by omega)} = 0) ∧
      (degEdge G x y (seg S' 0 q₀).toFinset ≤ q₀) ∧
      (degEdge G x y (seg S' 0 q₀).toFinset = q₀ →
        ∀ i (hi : i < q₀), degEdge G x y {S'[i]'(by have : q₀ ≤ p + 1 := by { rw [hq₀]; split_ifs <;> omega }; omega)} = 0 →
          1 ≤ i ∧ degEdge G x y {S'[i - 1]'(by have : q₀ ≤ p + 1 := by { rw [hq₀]; split_ifs <;> omega }; omega)} = 2) := by
    intro S' hS' hx' hy' hs' hP1' hP2' q₀ hq₀
    have h20 : ∀ i (hi : i < p), degEdge G x y {S'[i]'(by omega)} = 2 →
        degEdge G x y {S'[i + 1]'(by omega)} = 0 := by
      intro i hip h2
      rw [degEdge_singleton_eq_two_iff] at h2
      rw [degEdge_singleton_eq_zero_iff]
      have hdrop_sp : SquarePath G (S'.drop i).reverse := (hS'.1.drop i).reverse
      have hdrop_len : (S'.drop i).reverse.length = S'.length - i := by simp
      have hlast1 : (S'.drop i).reverse[(S'.drop i).reverse.length - 1]'(by omega) =
          S'[i]'(by omega) := by
        rw [List.getElem_reverse]; simp [List.getElem_drop]
      have hlast2 : (S'.drop i).reverse[(S'.drop i).reverse.length - 2]'(by omega) =
          S'[i + 1]'(by omega) := by
        rw [List.getElem_reverse]; simp only [List.length_drop, List.getElem_drop]; congr 1; omega
      constructor
      · intro hx1
        rcases hP1' with ⟨P₁, hP1_sp, ⟨hP1_len2, hP1_0, hP1_1⟩, hP1_disj, hP1_p⟩
        have hsp : SquarePath G ((S'.drop i).reverse ++ P₁) := by
          apply SquarePath.append hdrop_sp hP1_sp
          · intro v hv1 hv2
            exact hP1_disj hv2 (List.mem_of_mem_drop (List.mem_reverse.mp hv1))
          · intro _ _; simp only [hlast1, hP1_0]; exact h2.1.symm
          · intro _ _; simp only [hlast2, hP1_0]; exact hx1.symm
          · intro _ _; simp only [hlast1, hP1_1]; exact h2.2.symm
        have hle := (hS'.2 _ hsp).length_le
        rw [List.length_append, hdrop_len] at hle
        omega
      · intro hy1
        rcases hP2' with ⟨P₂, hP2_sp, ⟨hP2_len2, hP2_0, hP2_1⟩, hP2_disj, hP2_p⟩
        have hsp : SquarePath G ((S'.drop i).reverse ++ P₂) := by
          apply SquarePath.append hdrop_sp hP2_sp
          · intro v hv1 hv2
            exact hP2_disj hv2 (List.mem_of_mem_drop (List.mem_reverse.mp hv1))
          · intro _ _; simp only [hlast1, hP2_0]; exact h2.2.symm
          · intro _ _; simp only [hlast2, hP2_0]; exact hy1.symm
          · intro _ _; simp only [hlast1, hP2_1]; exact h2.1.symm
        have hle := (hS'.2 _ hsp).length_le
        rw [List.length_append, hdrop_len] at hle
        omega
    have hq_le : q₀ ≤ p + 1 := by rw [hq₀]; split_ifs <;> omega
    have hq_ge : p ≤ q₀ := by rw [hq₀]; split_ifs <;> omega
    let w : ℕ → ℕ := fun i => if h : i < S'.length then degEdge G x y {S'[i]} else 0
    have hsum_eq : degEdge G x y (seg S' 0 q₀).toFinset = ∑ i ∈ Finset.range q₀, w i := by
      have hseg_len : (seg S' 0 q₀).length = q₀ := seg_length (by omega)
      rw [degEdge_list_eq_sum G x y (seg_nodup hS'.1.1 0 q₀)]
      conv_rhs => rw [← hseg_len]
      apply Finset.sum_congr rfl
      intro i hi
      have hiq := Finset.mem_range.mp hi
      rw [dite_eq_left hiq, seg_getElem]
      dsimp [w]
      rw [dite_eq_left (by omega)]
      simp
    have hbound := sum_pair_bound w q₀
      (fun i hi => by dsimp [w]; rw [dite_eq_left (by omega)]; exact degEdge_singleton_le_two G x y _)
      (fun i hi h2 => by
        dsimp [w] at h2 ⊢
        rw [dite_eq_left (by omega)] at h2
        rw [dite_eq_left (by omega)]
        exact h20 i (by omega) h2)
      (fun _ => by
        dsimp [w]; rw [dite_eq_left (by omega)]
        by_cases hle1 : degEdge G x y {S'[p]'(by omega)} ≤ 1
        · have hq1 : q₀ = p + 1 := by rw [hq₀, ite_eq_left hle1]
          have hEq : S'[q₀ - 1]'(by omega) = S'[p]'(by omega) := by congr 1; omega
          rw [hEq]; exact hle1
        · have hq0 : q₀ = p := by rw [hq₀, ite_eq_right hle1]
          by_contra hgt
          have h2 : degEdge G x y {S'[p - 1]'(by omega)} = 2 := by
            have hEq : S'[q₀ - 1]'(by omega) = S'[p - 1]'(by omega) := by congr 1; omega
            rw [hEq] at hgt
            have := degEdge_singleton_le_two G x y (S'[p - 1]'(by omega)); omega
          have h0 := h20 (p - 1) (by omega) h2
          have : p - 1 + 1 = p := by omega
          simp [this] at h0; omega)
    refine ⟨h20, by rw [hsum_eq]; exact hbound.1, fun heq i hi h0 => ?_⟩
    have := hbound.2 (by rw [← hsum_eq]; exact heq) i hi (by dsimp [w]; rw [dite_eq_left (by omega)]; exact h0)
    rcases this with ⟨hi1, h2⟩
    dsimp [w] at h2
    rw [dite_eq_left (by omega)] at h2
    exact ⟨hi1, h2⟩
  -- Apply hprefix to S and to S.reverse
  have hL := hprefix S hS hx hy hs hP1 hP2 q hq_def
  have hP1r : ∃ P₁, SquarePath G P₁ ∧ StartsAt P₁ x y ∧ P₁.Disjoint S.reverse ∧ p ≤ P₁.length := by
    rcases hP1 with ⟨P₁, a, b, c, d⟩
    exact ⟨P₁, a, b, fun v hv1 hv2 => c hv1 (List.mem_reverse.mp hv2), d⟩
  have hP2r : ∃ P₂, SquarePath G P₂ ∧ StartsAt P₂ y x ∧ P₂.Disjoint S.reverse ∧ p ≤ P₂.length := by
    rcases hP2 with ⟨P₂, a, b, c, d⟩
    exact ⟨P₂, a, b, fun v hv1 hv2 => c hv1 (List.mem_reverse.mp hv2), d⟩
  have hrev_p : S.reverse[p]'(by simp; omega) = S[S.length - 1 - p]'(by omega) := by
    rw [List.getElem_reverse]
  have hq'_rev : q' = if degEdge G x y {S.reverse[p]'(by simp; omega)} ≤ 1 then p + 1 else p := by
    rw [hrev_p]; exact hq'_def
  have hR := hprefix S.reverse hS.reverse (by simpa using hx) (by simpa using hy)
    (by simpa using hs) hP1r hP2r q' hq'_rev
  have hq_le : q ≤ p + 1 := by rw [hq_def]; split_ifs <;> omega
  have hq'_le : q' ≤ p + 1 := by rw [hq'_def]; split_ifs <;> omega
  -- Relate seg S.reverse 0 q' and seg S (S.length - q') q'
  have hseg_rev : (seg S.reverse 0 q').toFinset = (seg S (S.length - q') q').toFinset := by
    ext v
    simp only [List.mem_toFinset]
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hiq : i < q' := by rw [seg_length (by simp; omega)] at hi; exact hi
      rw [seg_getElem, List.getElem_reverse]
      have hidx : S.length - 1 - (0 + i) = (S.length - q') + (q' - 1 - i) := by omega
      have hEq : S[S.length - 1 - (0 + i)]'(by omega) =
          (seg S (S.length - q') q')[q' - 1 - i]'(by rw [seg_length (by omega)]; omega) := by
        rw [seg_getElem]; congr 1
      rw [hEq]; exact List.getElem_mem _
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hiq : i < q' := by rw [seg_length (by omega)] at hi; exact hi
      rw [seg_getElem]
      have hEq : S[S.length - q' + i]'(by omega) =
          (seg S.reverse 0 q')[q' - 1 - i]'(by rw [seg_length (by simp; omega)]; omega) := by
        rw [seg_getElem, List.getElem_reverse]; congr 1; omega
      rw [hEq]; exact List.getElem_mem _
  refine ⟨hL.1, hL.2.1, hL.2.2, ?_, ?_, ?_⟩
  · have hR1 := hR.2.1
    rw [hseg_rev] at hR1
    exact hR1
  · intro heq i hi h0
    have hR2 := hR.2.2
    rw [hseg_rev] at hR2
    have := hR2 heq i hi (by simpa [List.getElem_reverse] using h0)
    simpa [List.getElem_reverse] using this
  · have htot : q + (S.length - q - q') + q' = S.length := by omega
    have h1 : degEdge G x y S.toFinset =
        degEdge G x y (seg S 0 (q + (S.length - q - q') + q')).toFinset := by
      rw [htot, seg_zero_full]
    rw [h1, degEdge_seg_add G x y hS.1.1 0 (q + (S.length - q - q')) q',
      degEdge_seg_add G x y hS.1.1 0 q (S.length - q - q')]
    have hidx : q + (S.length - q - q') = S.length - q' := by omega
    simp [hidx]

/-- **Fan–Kierstead Lemma 9:** Under the hypotheses of `lemma9_decomp`,
`3 * degEdge G x y S.toFinset ≤ 4 * S.length - 2 * p + 6`, and if equality holds then
`degEdge G x y {S[p - 2]} = 2`, `degEdge G x y {S[p]} = 2`, and `degEdge G x y {S[p + 1]} = 2`. -/
theorem lemma9 {S : List V} (hS : IsOptimal G S) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S)
    {p : ℕ} (hp : 2 ≤ p) (hs : 2 * p + 2 ≤ S.length)
    (hP1 : ∃ P₁, SquarePath G P₁ ∧ StartsAt P₁ x y ∧ P₁.Disjoint S ∧ p ≤ P₁.length)
    (hP2 : ∃ P₂, SquarePath G P₂ ∧ StartsAt P₂ y x ∧ P₂.Disjoint S ∧ p ≤ P₂.length) :
    3 * degEdge G x y S.toFinset ≤ 4 * S.length - 2 * p + 6 ∧
    (3 * degEdge G x y S.toFinset = 4 * S.length - 2 * p + 6 →
      degEdge G x y {S[p - 2]'(by omega)} = 2 ∧
      degEdge G x y {S[p]'(by omega)} = 2 ∧
      degEdge G x y {S[p + 1]'(by omega)} = 2) := by
  let q := if degEdge G x y {S[p]'(by omega)} ≤ 1 then p + 1 else p
  let q' := if degEdge G x y {S[S.length - 1 - p]'(by omega)} ≤ 1 then p + 1 else p
  have hd := lemma9_decomp G hS hx hy hp hs hP1 hP2 (q := q) (q' := q') rfl rfl
  rcases hd with ⟨_, hQ_le, hQ_eq, hQ'_le, _, hsplit⟩
  have hq_ge : p ≤ q := by dsimp [q]; split_ifs <;> omega
  have hq_le : q ≤ p + 1 := by dsimp [q]; split_ifs <;> omega
  have hq'_ge : p ≤ q' := by dsimp [q']; split_ifs <;> omega
  have hq'_le : q' ≤ p + 1 := by dsimp [q']; split_ifs <;> omega
  have hRx := lemma1_optimal G hS (by omega) hx (a := q) (q := S.length - q - q') (by omega)
  have hRy := lemma1_optimal G hS (by omega) hy (a := q) (q := S.length - q - q') (by omega)
  have hR_sum : degEdge G x y (seg S q (S.length - q - q')).toFinset =
      degList G x (seg S q (S.length - q - q')) + degList G y (seg S q (S.length - q - q')) := rfl
  constructor
  · omega
  · intro heq
    have hq_eq : q = p := by omega
    have hq'_eq : q' = p := by omega
    have hQ_exact : degEdge G x y (seg S 0 q).toFinset = q := by omega
    have hRx_eq : 3 * degList G x (seg S q (S.length - q - q')) =
        2 * (S.length - q - q') + 3 := by omega
    have hRy_eq : 3 * degList G y (seg S q (S.length - q - q')) =
        2 * (S.length - q - q') + 3 := by omega
    have h2x := lemma2_left_optimal G hS (by omega) hx (by omega) hRx_eq
    have h2y := lemma2_left_optimal G hS (by omega) hy (by omega) hRy_eq
    rcases h2x with ⟨⟨_, hxq, hxq1⟩, hx_prev⟩
    rcases h2y with ⟨⟨_, hyq, hyq1⟩, hy_prev⟩
    have h_p : degEdge G x y {S[p]'(by omega)} = 2 := by
      rw [degEdge_singleton_eq_two_iff]
      exact ⟨by simpa [hq_eq] using hxq, by simpa [hq_eq] using hyq⟩
    have h_p1 : degEdge G x y {S[p + 1]'(by omega)} = 2 := by
      rw [degEdge_singleton_eq_two_iff]
      exact ⟨by simpa [hq_eq] using hxq1, by simpa [hq_eq] using hyq1⟩
    have h_pm1 : degEdge G x y {S[q - 1]'(by omega)} = 0 := by
      rw [degEdge_singleton_eq_zero_iff]
      exact ⟨hx_prev (by omega), hy_prev (by omega)⟩
    have h_pm2 := (hQ_eq hQ_exact (q - 1) (by omega) h_pm1).2
    refine ⟨?_, h_p, h_p1⟩
    have hidx : q - 1 - 1 = p - 2 := by omega
    simpa [hidx] using h_pm2

end Lemma9

/-! ### Lemma 10 -/

section Lemma10
variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- Helper for `lemma10_h25`: the `(p - 1)` Lemma 9 upper bound on `(P'[p - 3], P'[p - 2])`
cannot be achieved with equality. -/
private lemma lemma10_h25_not_ab {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {p : ℕ} (hp_ge3 : 3 ≤ p) (hs_ge : 2 * p + 2 ≤ S.length)
    (P' : List V) (hP'_cp : CubePath G P') (hP'_inH : ∀ v ∈ P', v ∈ S.toFinsetᶜ)
    (hP'_len : P'.length = p)
    (hab_pm1 : G.Adj (P'[p - 3]'(by omega)) (S[p - 1]'(by omega)) ∧
               G.Adj (P'[p - 2]'(by omega)) (S[p - 1]'(by omega)))
    (hab_p : G.Adj (P'[p - 3]'(by omega)) (S[p - 1 + 1]'(by omega)) ∧
             G.Adj (P'[p - 2]'(by omega)) (S[p - 1 + 1]'(by omega))) : False := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hp_le_h : p ≤ h := by
    have hsub : P'.toFinset ⊆ H := fun v hv => hP'_inH v (List.mem_toFinset.mp hv)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hP'_cp.1.1, hP'_len] at this; exact this
  let a := P'[p - 3]'(by omega)
  let b := P'[p - 2]'(by omega)
  let S1 := (S.drop (p - 1)).reverse
  let S2 := (P'.take (p - 1)).reverse
  have hS1_len : S1.length = s - (p - 1) := by simp [S1, s]
  have hS2_len : S2.length = p - 1 := by simp [S2]; omega
  have hS1_sp : SquarePath G S1 := (hS.1.drop (p - 1)).reverse
  have hS2_sp : SquarePath G S2 := (hP'_cp.1.take (p - 1)).reverse
  have hS'_sp : SquarePath G (S1 ++ S2) := by
    apply SquarePath.append hS1_sp hS2_sp
    · intro v hv1 hv2
      exact (hmemH v).mp (hP'_inH v (List.mem_of_mem_take (List.mem_reverse.mp hv2)))
        (List.mem_of_mem_drop (List.mem_reverse.mp hv1))
    · intro _ _
      have h1 : S1[S1.length - 1]'(by omega) = S[p - 1]'(by omega) := by
        simp only [S1]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      have h2 : S2[0]'(by omega) = b := by
        simp only [S2]; rw [List.getElem_reverse]; simp only [List.length_take, hP'_len,
          List.getElem_take, b]; congr 1; omega
      rw [h1, h2]; exact hab_pm1.2.symm
    · intro _ _
      have h1 : S1[S1.length - 2]'(by omega) = S[p]'(by omega) := by
        simp only [S1]; rw [List.getElem_reverse]
        simp only [List.length_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      have h2 : S2[0]'(by omega) = b := by
        simp only [S2]; rw [List.getElem_reverse]; simp only [List.length_take, hP'_len,
          List.getElem_take, b]; congr 1; omega
      rw [h1, h2]
      have hEq : S[p]'(by omega) = S[p - 1 + 1]'(by omega) := by congr 1; omega
      rw [hEq]; exact hab_p.2.symm
    · intro _ _
      have h1 : S1[S1.length - 1]'(by omega) = S[p - 1]'(by omega) := by
        simp only [S1]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      have h2 : S2[1]'(by omega) = a := by
        simp only [S2]; rw [List.getElem_reverse]; simp only [List.length_take, hP'_len,
          List.getElem_take, a]; congr 1; omega
      rw [h1, h2]; exact hab_pm1.1.symm
  have hS'_len : (S1 ++ S2).length = s := by rw [List.length_append, hS1_len, hS2_len]; omega
  let y₁ := P'[0]'(by omega)
  let y₂ := P'[1]'(by omega)
  have hy₁H : y₁ ∈ H := hP'_inH y₁ (List.getElem_mem _)
  have hy₂H : y₂ ∈ H := hP'_inH y₂ (List.getElem_mem _)
  have hno_ext : ∀ v ∈ H, v ∉ P'.take (p - 1) → degEdge G y₁ y₂ {v} ≤ 1 := by
    intro v hvH hvnot
    by_contra hgt
    have h2 : degEdge G y₁ y₂ {v} = 2 := by
      have := degEdge_singleton_le_two G y₁ y₂ v; omega
    rw [degEdge_singleton_eq_two_iff] at h2
    have hvnotS' : v ∉ S1 ++ S2 := by
      simp only [List.mem_append, S1, S2, List.mem_reverse, not_or]
      exact ⟨fun h => (hmemH v).mp hvH (List.mem_of_mem_drop h), hvnot⟩
    have hsp_ext : SquarePath G ((S1 ++ S2) ++ [v]) := by
      apply SquarePath.concat hS'_sp hvnotS'
      · intro _
        have hEq : (S1 ++ S2)[(S1 ++ S2).length - 1]'(by omega) = y₁ := by
          rw [List.getElem_append_right (by rw [hS'_len, hS1_len]; omega)]
          simp only [S2]; rw [List.getElem_reverse]
          simp only [List.length_take, List.getElem_take, y₁]
          congr 1; rw [hS'_len, hS1_len, hP'_len]; omega
        rw [hEq]; exact h2.1
      · intro _
        have hEq : (S1 ++ S2)[(S1 ++ S2).length - 2]'(by omega) = y₂ := by
          rw [List.getElem_append_right (by rw [hS'_len, hS1_len]; omega)]
          simp only [S2]; rw [List.getElem_reverse]
          simp only [List.length_take, List.getElem_take, y₂]
          congr 1; rw [hS'_len, hS1_len, hP'_len]; omega
        rw [hEq]; exact h2.2
    have hle := (hS.2 _ hsp_ext).length_le
    rw [List.length_append, hS'_len, List.length_singleton] at hle
    omega
  let A' := (P'.take (p - 1)).toFinset
  have hA'_sub : A' ⊆ H := fun v hv => hP'_inH v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hA'_card : A'.card = p - 1 := by
    rw [List.toFinset_card_of_nodup (hP'_cp.1.1.take)]
    simp; omega
  have hy₁A' : y₁ ∈ A' := List.mem_toFinset.mpr (by
    have : (P'.take (p - 1))[0]'(by simp; omega) = y₁ := by simp [y₁]
    rw [← this]; exact List.getElem_mem _)
  have hy₂A' : y₂ ∈ A' := List.mem_toFinset.mpr (by
    have : (P'.take (p - 1))[1]'(by simp; omega) = y₂ := by simp [y₂]
    rw [← this]; exact List.getElem_mem _)
  have hdA' : degEdge G y₁ y₂ A' ≤ 2 * (p - 2) := by
    unfold degEdge
    have h1 := degSet_le_card_sub_one G hy₁A'
    have h2 := degSet_le_card_sub_one G hy₂A'
    omega
  have hdRest : degEdge G y₁ y₂ (H \ A') ≤ h - (p - 1) := by
    have hsum_rest : degEdge G y₁ y₂ (H \ A') = ∑ v ∈ H \ A', degEdge G y₁ y₂ {v} := by
      simp only [degEdge, degSet, Finset.card_filter, Finset.sum_singleton, ← Finset.sum_add_distrib]
    rw [hsum_rest]
    calc ∑ v ∈ H \ A', degEdge G y₁ y₂ {v}
        ≤ ∑ _v ∈ H \ A', 1 := finset_sum_le_sum (fun v hv => by
          rw [Finset.mem_sdiff] at hv
          exact hno_ext v hv.1 (fun h => hv.2 (List.mem_toFinset.mpr h)))
      _ = (H \ A').card := by simp
      _ = h - (p - 1) := by rw [Finset.card_sdiff_of_subset hA'_sub, hA'_card]
  have hdH : degEdge G y₁ y₂ H ≤ h + p - 3 := by
    have hsp : degEdge G y₁ y₂ H = degEdge G y₁ y₂ (H \ A') + degEdge G y₁ y₂ A' := by
      rw [← degEdge_union_disjoint G y₁ y₂ disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hA'_sub]
    omega
  have h7s := lemma7_start_full G hP'_cp (by omega)
  have h9_y := (lemma9 G hS ((hmemH y₁).mp hy₁H) ((hmemH y₂).mp hy₂H) (p := p) (by omega) (by omega)
    (by rcases h7s.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, h2, fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)
    (by rcases h7s.2.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, h2, fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)).1
  have hdy1 := hdeg y₁ ((hmemH y₁).mp hy₁H)
  have hdy2 := hdeg y₂ ((hmemH y₂).mp hy₂H)
  have hcompl := degEdge_compl_add G y₁ y₂ S.toFinset
  change degEdge G y₁ y₂ S.toFinset + degEdge G y₁ y₂ H = G.degree y₁ + G.degree y₂ at hcompl
  change 3 * degEdge G y₁ y₂ S.toFinset ≤ 4 * s - 2 * p + 6 at h9_y
  change 2 * n ≤ 3 * G.degree y₁ + 1 at hdy1
  change 2 * n ≤ 3 * G.degree y₂ + 1 at hdy2
  omega

/-- Claim (2.5) of Fan–Kierstead Lemma 10: the last 3 vertices of any length-`p` cube-path
in `H = Sᶜ` satisfy `d(T, S) ≤ 2 * |S| - p + 2`. -/
private lemma lemma10_h25 {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {p : ℕ} (hp_ge3 : 3 ≤ p) (hs_ge : 2 * p + 2 ≤ S.length)
    (P' : List V) (hP'_cp : CubePath G P') (hP'_inH : ∀ v ∈ P', v ∈ S.toFinsetᶜ)
    (hP'_len : P'.length = p) :
    degTri G (P'[p - 3]'(by omega)) (P'[p - 2]'(by omega)) (P'[p - 1]'(by omega)) S.toFinset
      ≤ 2 * S.length - p + 2 := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hp_le_h : p ≤ h := by
    have hsub : P'.toFinset ⊆ H := fun v hv => hP'_inH v (List.mem_toFinset.mp hv)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hP'_cp.1.1, hP'_len] at this; exact this
  let a := P'[p - 3]'(by omega)
  let b := P'[p - 2]'(by omega)
  let c := P'[p - 1]'(by omega)
  have haH : a ∈ H := hP'_inH a (List.getElem_mem _)
  have hbH : b ∈ H := hP'_inH b (List.getElem_mem _)
  have hcH : c ∈ H := hP'_inH c (List.getElem_mem _)
  have h7f := lemma7_end_full G hP'_cp (by omega)
  have h7d := lemma7_end_drop G hP'_cp (by omega)
  have h9_bc := lemma9 G hS ((hmemH b).mp hbH) ((hmemH c).mp hcH) (p := p) (by omega) (by omega)
    (by rcases h7f.2.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [b, c, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)
    (by rcases h7f.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [b, c, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)
  have h9_ac := lemma9 G hS ((hmemH a).mp haH) ((hmemH c).mp hcH) (p := p) (by omega) (by omega)
    (by rcases h7f.2.2.2 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [a, c, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)
    (by rcases h7f.2.2.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [a, c, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v ((h4 v).mp hvQ)) hvS, by omega⟩)
  have h9_ab := lemma9 G hS ((hmemH a).mp haH) ((hmemH b).mp hbH) (p := p - 1)
    (by omega) (by omega)
    (by rcases h7d.2 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [a, b, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v (h4 v hvQ)) hvS, by omega⟩)
    (by rcases h7d.1 with ⟨Q, h1, h2, h3, h4⟩
        exact ⟨Q, h1, by simpa [a, b, hP'_len] using h2,
          fun v hvQ hvS => (hmemH v).mp (hP'_inH v (h4 v hvQ)) hvS, by omega⟩)
  -- Both equalities in h9_bc and h9_ac cannot hold simultaneously!
  have hnot_both : ¬ (3 * degEdge G b c S.toFinset = 4 * s - 2 * p + 6 ∧
      3 * degEdge G a c S.toFinset = 4 * s - 2 * p + 6) := by
    rintro ⟨heq_bc, heq_ac⟩
    obtain ⟨hbc_m2, hbc_p, hbc_p1⟩ := h9_bc.2 heq_bc
    obtain ⟨hac_m2, hac_p, hac_p1⟩ := h9_ac.2 heq_ac
    rw [degEdge_singleton_eq_two_iff] at hbc_m2 hbc_p hbc_p1 hac_m2 hac_p hac_p1
    -- Build square-path P'.take (p - 1) ++ [S[p - 2], c] ++ S.drop p of length s + 1!
    let A := P'.take (p - 1)
    let Mid := [S[p - 2]'(by omega), c]
    let B := S.drop p
    have hA_len : A.length = p - 1 := by simp [A]; omega
    have hA_sp : SquarePath G A := by
      have := hP'_cp.1.seg 0 (p - 1); simpa [seg, A] using this
    have hB_sp : SquarePath G B := hS.1.drop p
    have hMid_sp : SquarePath G Mid := SquarePath.pair hbc_m2.2.symm
    have hMidB_sp : SquarePath G (Mid ++ B) := by
      apply SquarePath.append hMid_sp hB_sp
      · intro v hv1 hv2
        simp only [Mid, List.mem_cons, List.not_mem_nil, or_false] at hv1
        rcases hv1 with rfl | rfl
        · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hv2
          simp only [B, List.length_drop, List.getElem_drop] at hj heq
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          have := hnd (a₁ := ⟨p - 2, by omega⟩) (a₂ := ⟨p + j, by omega⟩) heq.symm
          simp at this; omega
        · exact (hmemH c).mp hcH (List.mem_of_mem_drop hv2)
      · intro _ _; simp only [Mid, B, List.getElem_drop, Nat.add_zero]; exact hbc_p.2
      · intro _ _; simp only [Mid, B, List.getElem_drop, Nat.add_zero]
        exact hS.1.adj_of_dist_le_two (i := p - 2) (j := p)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro _ _; simp only [Mid, B, List.getElem_drop]; exact hbc_p1.2
    have hfull_sp : SquarePath G (A ++ (Mid ++ B)) := by
      apply SquarePath.append hA_sp hMidB_sp
      · intro v hvA hvMB
        have hvH : v ∈ H := hP'_inH v (List.mem_of_mem_take hvA)
        simp only [List.mem_append, Mid, List.mem_cons, List.not_mem_nil, or_false] at hvMB
        rcases hvMB with (rfl | rfl) | hvB
        · exact (hmemH _).mp hvH (List.getElem_mem _)
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hvA
          simp only [A, List.length_take, List.getElem_take] at hi heq
          have hnd := List.nodup_iff_injective_getElem.mp hP'_cp.1.1
          have := hnd (a₁ := ⟨i, by omega⟩) (a₂ := ⟨p - 1, by omega⟩) heq
          simp at this; omega
        · exact (hmemH _).mp hvH (List.mem_of_mem_drop hvB)
      · intro _ _
        simp only [A, hA_len, List.getElem_take, Mid, List.cons_append]
        have : p - 1 - 1 = p - 2 := by omega
        simpa [this, b] using hbc_m2.1
      · intro _ _
        simp only [A, hA_len, List.getElem_take, Mid, List.cons_append]
        have : p - 1 - 2 = p - 3 := by omega
        simpa [this, a] using hac_m2.1
      · intro _ _
        simp only [A, hA_len, List.getElem_take, Mid, List.cons_append,
          List.getElem_cons_succ, List.getElem_cons_zero]
        have h1 : P'[p - 1 - 1]'(by omega) = P'[p - 2]'(by omega) := by congr 1
        have h2 : P'[p - 2 + 1]'(by omega) = c := by simp only [c]; congr 1; omega
        rw [h1, ← h2]
        exact hP'_cp.1.adj_dist1 (i := p - 2) (by omega)
    have hle := (hS.2 _ hfull_sp).length_le
    simp only [List.length_append, hA_len, Mid, B, List.length_cons, List.length_nil,
      List.length_drop] at hle
    omega
  -- Equality in h9_ab is also impossible!
  have hnot_ab : 3 * degEdge G a b S.toFinset ≠ 4 * s - 2 * (p - 1) + 6 := by
    intro heq_ab
    obtain ⟨_, hab_pm1, hab_p⟩ := h9_ab.2 heq_ab
    rw [degEdge_singleton_eq_two_iff] at hab_pm1 hab_p
    exact lemma10_h25_not_ab G hS hdeg hp_ge3 hs_ge P' hP'_cp hP'_inH hP'_len hab_pm1 hab_p
  -- Combine h9_bc, h9_ac, h9_ab, hnot_both, hnot_ab!
  have htri_sum : 2 * degTri G a b c S.toFinset =
      degEdge G b c S.toFinset + degEdge G a c S.toFinset + degEdge G a b S.toFinset := by
    unfold degTri degEdge; omega
  have hbc_le : 3 * degEdge G b c S.toFinset ≤ 4 * s - 2 * p + 6 := h9_bc.1
  have hac_le : 3 * degEdge G a c S.toFinset ≤ 4 * s - 2 * p + 6 := h9_ac.1
  have hab_lt : 3 * degEdge G a b S.toFinset ≤ 4 * s - 2 * p + 7 := by
    have h1 : 3 * degEdge G a b S.toFinset ≤ 4 * s - 2 * (p - 1) + 6 := h9_ab.1
    omega
  clear h7f h7d h9_bc h9_ac h9_ab hnot_ab
  change degTri G a b c S.toFinset ≤ 2 * s - p + 2
  by_cases hbc_eq : 3 * degEdge G b c S.toFinset = 4 * s - 2 * p + 6
  · have hac_lt : 3 * degEdge G a c S.toFinset < 4 * s - 2 * p + 6 := by
      by_contra hc; exact hnot_both ⟨hbc_eq, by omega⟩
    have hac_le3 : 3 * degEdge G a c S.toFinset ≤ 4 * s - 2 * p + 3 := by omega
    omega
  · by_cases hac_eq : 3 * degEdge G a c S.toFinset = 4 * s - 2 * p + 6
    · have hbc_le3 : 3 * degEdge G b c S.toFinset ≤ 4 * s - 2 * p + 3 := by omega
      omega
    · omega

/-- Subcase 2a of lemma10_clique_contra: two distinct vertices in H miss S[h + 1]. -/
private lemma lemma10_clique_sub2a {S : List V} (hS : IsOptimal G S)
    (hH_clique : ∀ u ∈ S.toFinsetᶜ, ∀ v ∈ S.toFinsetᶜ, u ≠ v → G.Adj u v)
    (hh_ge4 : 4 ≤ S.toFinsetᶜ.card) (hs_ge_2h2 : 2 * S.toFinsetᶜ.card + 2 ≤ S.length)
    (hn_mod3 : Fintype.card V % 3 = 2)
    (hall_Sh : ∀ x ∈ S.toFinsetᶜ, G.Adj x (S[S.toFinsetᶜ.card]'(by omega)))
    (hR_deg : ∀ x ∈ S.toFinsetᶜ,
      3 * degList G x (seg S S.toFinsetᶜ.card (S.length - 2 * S.toFinsetᶜ.card)) =
        2 * (S.length - 2 * S.toFinsetᶜ.card) + 2)
    (hN2_ge : S.toFinsetᶜ.card - 1 ≤ (S.toFinsetᶜ.filter (G.Adj (S[S.toFinsetᶜ.card - 2]'(by omega)))).card)
    {x y : V} (hx : x ∈ S.toFinsetᶜ) (hy : y ∈ S.toFinsetᶜ) (hxy : x ≠ y)
    (hxn : ¬ G.Adj x (S[S.toFinsetᶜ.card + 1]'(by omega)))
    (hyn : ¬ G.Adj y (S[S.toFinsetᶜ.card + 1]'(by omega))) : False := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  change ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v at hH_clique
  change 4 ≤ h at hh_ge4
  change 2 * h + 2 ≤ s at hs_ge_2h2
  change n % 3 = 2 at hn_mod3
  let N₂ := H.filter (G.Adj (S[h - 2]'(by omega)))
  change h - 1 ≤ N₂.card at hN2_ge
  change ∀ x ∈ H, G.Adj x (S[h]'(by omega)) at hall_Sh
  change ∀ x ∈ H, 3 * degList G x (seg S h (s - 2 * h)) = 2 * (s - 2 * h) + 2 at hR_deg
  change x ∈ H at hx; change y ∈ H at hy
  change ¬ G.Adj x (S[h + 1]'(by omega)) at hxn
  change ¬ G.Adj y (S[h + 1]'(by omega)) at hyn
  -- Note r = s - 2h ≥ 5 (since r ≥ 2, r % 3 = 2, and r = 2 forces x ~ S[h + 1]!)
  have hr_ge5 : 5 ≤ s - 2 * h := by
    have hmod2 : (s - 2 * h) % 3 = 2 := by omega
    by_contra hlt5
    have hr2 : s - 2 * h = 2 := by omega
    have hdxR := hR_deg x hx
    rw [hr2] at hdxR
    have hseg2 : seg S h 2 = [S[h]'(by omega), S[h + 1]'(by omega)] := seg_two (by omega)
    rw [hseg2, degList_cons G x _ (by
      simp only [List.mem_singleton]
      intro heq
      have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
      have := hnd (a₁ := ⟨h, by omega⟩) (a₂ := ⟨h + 1, by omega⟩) heq
      simp at this),
      degList_singleton, ite_eq_left (hall_Sh x hx), ite_eq_right hxn] at hdxR
    omega
  -- On R' = seg S (h + 2) (s - 2h - 2), 3 * degList x R' = 2 * |R'| + 3 (and same for y)!
  have hsplit_R : ∀ z ∈ H, ¬ G.Adj z (S[h + 1]'(by omega)) →
      3 * degList G z (seg S (h + 2) (s - 2 * h - 2)) = 2 * (s - 2 * h - 2) + 3 := by
    intro z hz hzn
    have h1 := degList_seg_add G z hS.1.1 h 2 (s - 2 * h - 2)
    have hsum : 2 + (s - 2 * h - 2) = s - 2 * h := by omega
    rw [hsum, seg_two (by omega), degList_cons G z _ (by
      simp only [List.mem_singleton]
      intro heq
      have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
      have := hnd (a₁ := ⟨h, by omega⟩) (a₂ := ⟨h + 1, by omega⟩) heq
      simp at this),
      degList_singleton, ite_eq_left (hall_Sh z hz), ite_eq_right hzn] at h1
    have := hR_deg z hz
    omega
  have h2x := (lemma2_left_optimal G hS (by omega) ((hmemH x).mp hx) (by omega)
    (hsplit_R x hx hxn)).1
  have h2y := (lemma2_left_optimal G hS (by omega) ((hmemH y).mp hy) (by omega)
    (hsplit_R y hy hyn)).1
  rcases h2x with ⟨_, hxh2, hxh3⟩
  rcases h2y with ⟨_, hyh2, hyh3⟩
  -- Build square-path P' in H of length ≥ h - 1 starting at (x, y) and ending at z, w ∈ N₂!
  have hex_P' : ∃ Q : List V, SquarePath G Q ∧ StartsAt Q x y ∧ Q.Disjoint S ∧
      ∃ (_hQlen : h - 1 ≤ Q.length), (∀ v ∈ Q, v ∈ H) ∧
      Q[Q.length - 2]'(by omega) ∈ N₂ ∧ Q[Q.length - 1]'(by omega) ∈ N₂ := by
    by_cases hxyN2 : x ∈ N₂ ∧ y ∈ N₂
    · let L := (N₂.erase x).erase y
      let Q := x :: y :: L.toList
      have hL_card : L.card = N₂.card - 2 := by
        have hy' : y ∈ N₂.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hxyN2.2⟩
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxyN2.1]; omega
      have hQ_len : Q.length = N₂.card := by
        simp only [Q, List.length_cons, Finset.length_toList, hL_card]; omega
      have hQ_nd : Q.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, L.nodup_toList⟩⟩
        · simp only [List.mem_cons, Finset.mem_toList, not_or]
          exact ⟨hxy, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩
        · simp only [Finset.mem_toList]
          exact fun hm => (Finset.mem_erase.mp hm).1 rfl
      have hQ_inN2 : ∀ v ∈ Q, v ∈ N₂ := by
        intro v hv; simp only [Q, List.mem_cons, Finset.mem_toList, L, Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨_, _, hv⟩
        · exact hxyN2.1
        · exact hxyN2.2
        · exact hv
      have hQ_inH : ∀ v ∈ Q, v ∈ H := fun v hv => (Finset.mem_filter.mp (hQ_inN2 v hv)).1
      exact ⟨Q, SquarePath.of_clique G hQ_nd
          (fun a ha b hb hab => hH_clique a (hQ_inH a ha) b (hQ_inH b hb) hab),
        ⟨by omega, rfl, rfl⟩,
        fun v hvQ hvS => (hmemH v).mp (hQ_inH v hvQ) hvS, by omega, hQ_inH,
        hQ_inN2 _ (List.getElem_mem _), hQ_inN2 _ (List.getElem_mem _)⟩
    · -- At least one of x, y is outside N₂, so H \ {x, y} ⊆ N₂!
      have hsubN2 : (H.erase x).erase y ⊆ N₂ := by
        intro v hv
        by_contra hvnot
        have hdiff_le1 : (H \ N₂).card ≤ 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          change h - N₂.card ≤ 1; omega
        have hvH : v ∈ H := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
        have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have hv_in : v ∈ H \ N₂ := Finset.mem_sdiff.mpr ⟨hvH, hvnot⟩
        by_cases hxN2 : x ∈ N₂
        · have hy_in : y ∈ H \ N₂ := Finset.mem_sdiff.mpr ⟨hy, fun h => hxyN2 ⟨hxN2, h⟩⟩
          have h2 : ({v, y} : Finset V) ⊆ H \ N₂ := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card h2
          rw [Finset.card_pair hvy] at this; omega
        · have hx_in : x ∈ H \ N₂ := Finset.mem_sdiff.mpr ⟨hx, hxN2⟩
          have h2 : ({v, x} : Finset V) ⊆ H \ N₂ := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card h2
          rw [Finset.card_pair hvx] at this; omega
      let L := (H.erase x).erase y
      let Q := x :: y :: L.toList
      have hL_card : L.card = h - 2 := by
        have hy' : y ∈ H.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]; omega
      have hQ_len : Q.length = h := by
        simp only [Q, List.length_cons, Finset.length_toList, hL_card]; omega
      have hQ_nd : Q.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, L.nodup_toList⟩⟩
        · simp only [List.mem_cons, Finset.mem_toList, not_or]
          exact ⟨hxy, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩
        · simp only [Finset.mem_toList]
          exact fun hm => (Finset.mem_erase.mp hm).1 rfl
      have hQ_inH : ∀ v ∈ Q, v ∈ H := by
        intro v hv; simp only [Q, List.mem_cons, Finset.mem_toList, L, Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨_, _, hv⟩ <;> assumption
      have hQ_last2 : Q[Q.length - 2]'(by omega) ∈ L := by
        have hstep : Q[Q.length - 2]'(by omega) = Q[(h - 4) + 2]'(by omega) := by congr 1; omega
        rw [hstep]; simp only [Q, List.getElem_cons_succ]
        exact Finset.mem_toList.mp (List.getElem_mem _)
      have hQ_last1 : Q[Q.length - 1]'(by omega) ∈ L := by
        have hstep : Q[Q.length - 1]'(by omega) = Q[(h - 3) + 2]'(by omega) := by congr 1; omega
        rw [hstep]; simp only [Q, List.getElem_cons_succ]
        exact Finset.mem_toList.mp (List.getElem_mem _)
      exact ⟨Q, SquarePath.of_clique G hQ_nd
          (fun a ha b hb hab => hH_clique a (hQ_inH a ha) b (hQ_inH b hb) hab),
        ⟨by omega, rfl, rfl⟩,
        fun v hvQ hvS => (hmemH v).mp (hQ_inH v hvQ) hvS, by omega, hQ_inH,
        hsubN2 hQ_last2, hsubN2 hQ_last1⟩
  rcases hex_P' with ⟨Q, hQ_sp, hQ_st, hQ_disj, hQ_len, hQ_inH, hQ_l2, hQ_l1⟩
  -- Build (S.drop (h + 2)).reverse ++ Q ++ [S[h - 2], S[h], S[h - 1], S[h + 1]] of length ≥ s + 1!
  let A := (S.drop (h + 2)).reverse
  have hA_sp : SquarePath G A := (hS.1.drop (h + 2)).reverse
  have hA_len : A.length = s - (h + 2) := by simp [A, s]
  have hAQ_sp : SquarePath G (A ++ Q) := by
    apply SquarePath.append hA_sp hQ_sp
    · intro v hvA hvQ; exact hQ_disj hvQ (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h + 2]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1, hQ_st.2.1]; exact hxh2.symm
    · intro _ _
      have hA2 : A[A.length - 2]'(by omega) = S[h + 3]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]
        simp only [List.length_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      rw [hA2, hQ_st.2.1]; exact hxh3.symm
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h + 2]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1, hQ_st.2.2]; exact hyh2.symm
  let Tail := [S[h - 2]'(by omega), S[h]'(by omega), S[h - 1]'(by omega), S[h + 1]'(by omega)]
  have hTail_sp : SquarePath G Tail := by
    have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
    have hne : ∀ (i j : ℕ) (hi : i < s) (hj : j < s), i ≠ j → S[i] ≠ S[j] :=
      fun i j hi hj hne heq => hne (congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
    refine ⟨by simp [Tail, hne (h - 2) h (by omega) (by omega) (by omega),
        hne (h - 2) (h - 1) (by omega) (by omega) (by omega),
        hne (h - 2) (h + 1) (by omega) (by omega) (by omega),
        hne h (h - 1) (by omega) (by omega) (by omega),
        hne h (h + 1) (by omega) (by omega) (by omega),
        hne (h - 1) (h + 1) (by omega) (by omega) (by omega)], ?_, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [Tail] at hi; omega
      rcases this with rfl | rfl | rfl
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 2) (j := h)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h) (j := h - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 1) (j := h + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i hi; have : i = 0 ∨ i = 1 := by simp [Tail] at hi; omega
      rcases this with rfl | rfl
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 2) (j := h - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h) (j := h + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfull_sp : SquarePath G ((A ++ Q) ++ Tail) := by
    apply SquarePath.append hAQ_sp hTail_sp
    · intro v hvAQ hvT
      simp only [Tail, List.mem_cons, List.not_mem_nil, or_false] at hvT
      simp only [List.mem_append] at hvAQ
      rcases hvAQ with hvA | hvQ
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
        simp only [List.length_drop, List.getElem_drop] at hj heq
        have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
        rcases hvT with rfl | rfl | rfl | rfl
        · have := hnd (a₁ := ⟨h + 2 + j, by omega⟩) (a₂ := ⟨h - 2, by omega⟩) heq; simp at this; omega
        · have := hnd (a₁ := ⟨h + 2 + j, by omega⟩) (a₂ := ⟨h, by omega⟩) heq; simp at this; omega
        · have := hnd (a₁ := ⟨h + 2 + j, by omega⟩) (a₂ := ⟨h - 1, by omega⟩) heq; simp at this; omega
        · have := hnd (a₁ := ⟨h + 2 + j, by omega⟩) (a₂ := ⟨h + 1, by omega⟩) heq; simp at this; omega
      · rcases hvT with rfl | rfl | rfl | rfl <;> exact hQ_disj hvQ (List.getElem_mem _)
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (A ++ Q).length - 1 - A.length = Q.length - 1 := by rw [List.length_append]; omega
      simp only [hidx, Tail, List.getElem_cons_zero]
      exact (Finset.mem_filter.mp hQ_l1).2.symm
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (A ++ Q).length - 2 - A.length = Q.length - 2 := by rw [List.length_append]; omega
      simp only [hidx, Tail, List.getElem_cons_zero]
      exact (Finset.mem_filter.mp hQ_l2).2.symm
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (A ++ Q).length - 1 - A.length = Q.length - 1 := by rw [List.length_append]; omega
      simp only [hidx, Tail, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hall_Sh _ (hQ_inH _ (List.getElem_mem _))
  have hle := (hS.2 _ hfull_sp).length_le
  simp only [List.length_append, hA_len, Tail, List.length_cons, List.length_nil] at hle
  omega

/-- Subcase 2b of lemma10_clique_contra: at least h - 1 vertices of H see S[h + 1]. -/
private lemma lemma10_clique_sub2b {S : List V} (hS : IsOptimal G S)
    (hH_clique : ∀ u ∈ S.toFinsetᶜ, ∀ v ∈ S.toFinsetᶜ, u ≠ v → G.Adj u v)
    (hh_ge4 : 4 ≤ S.toFinsetᶜ.card) (hs_ge_2h2 : 2 * S.toFinsetᶜ.card + 2 ≤ S.length)
    (hall_Sh : ∀ x ∈ S.toFinsetᶜ, G.Adj x (S[S.toFinsetᶜ.card]'(by omega)))
    (hN2_ge : S.toFinsetᶜ.card - 1 ≤ (S.toFinsetᶜ.filter (G.Adj (S[S.toFinsetᶜ.card - 2]'(by omega)))).card)
    (h2a : ∀ x ∈ S.toFinsetᶜ, ∀ y ∈ S.toFinsetᶜ, x ≠ y →
      ¬ G.Adj x (S[S.toFinsetᶜ.card + 1]'(by omega)) → G.Adj y (S[S.toFinsetᶜ.card + 1]'(by omega))) :
    False := by
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hh_def : H.card = h := rfl
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  change ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v at hH_clique
  change 4 ≤ h at hh_ge4
  change 2 * h + 2 ≤ s at hs_ge_2h2
  let N₂ := H.filter (G.Adj (S[h - 2]'(by omega)))
  change h - 1 ≤ N₂.card at hN2_ge
  change ∀ x ∈ H, G.Adj x (S[h]'(by omega)) at hall_Sh
  change ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ G.Adj x (S[h + 1]'(by omega)) → G.Adj y (S[h + 1]'(by omega)) at h2a
  -- Pick x ∈ H with G.Adj x S[h + 1]
  have hex_x : ∃ x ∈ H, G.Adj x (S[h + 1]'(by omega)) := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (H.erase u).card by
      rw [Finset.card_erase_of_mem hu]; omega)
    by_cases h1 : G.Adj u (S[h + 1]'(by omega))
    · exact ⟨u, hu, h1⟩
    · exact ⟨v, Finset.mem_of_mem_erase hv,
        h2a u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm h1⟩
  rcases hex_x with ⟨x, hx, hxh1⟩
  -- Pick distinct z, w ∈ N₂.erase x (possible since N₂.card ≥ h - 1 ≥ 3!)
  have hN2x_ge2 : 2 ≤ (N₂.erase x).card := by
    by_cases hxN2 : x ∈ N₂
    · rw [Finset.card_erase_of_mem hxN2]; omega
    · rw [Finset.erase_eq_of_notMem hxN2]; omega
  obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hN2x_ge2
  obtain ⟨z, w, hzw, hT2_eq⟩ := Finset.card_eq_two.mp hT2_card
  have hz_mem : z ∈ N₂.erase x := hT2_sub (by rw [hT2_eq]; simp)
  have hw_mem : w ∈ N₂.erase x := hT2_sub (by rw [hT2_eq]; simp)
  have hzx : z ≠ x := Finset.ne_of_mem_erase hz_mem
  have hwx : w ≠ x := Finset.ne_of_mem_erase hw_mem
  have hzN2 : z ∈ N₂ := Finset.mem_of_mem_erase hz_mem
  have hwN2 : w ∈ N₂ := Finset.mem_of_mem_erase hw_mem
  have hzH : z ∈ H := (Finset.mem_filter.mp hzN2).1
  have hwH : w ∈ H := (Finset.mem_filter.mp hwN2).1
  -- Build Hamiltonian path Q of H starting at x and ending at (z, w)!
  let Rest := ((H.erase x).erase z).erase w
  let Q := (x :: Rest.toList) ++ [z, w]
  have hRest_card : Rest.card = h - 3 := by
    have hw' : w ∈ (H.erase x).erase z := Finset.mem_erase.mpr ⟨hzw.symm, Finset.mem_erase.mpr ⟨hwx, hwH⟩⟩
    have hz' : z ∈ H.erase x := Finset.mem_erase.mpr ⟨hzx, hzH⟩
    rw [Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hx]
    omega
  have hQ_len : Q.length = h := by
    simp only [Q, List.length_append, List.length_cons, List.length_nil, Finset.length_toList, hRest_card]
    omega
  have hQ_nd : Q.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨?_, Rest.nodup_toList⟩,
      by simp [hzw], ?_⟩
    · simp only [Finset.mem_toList]
      exact fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
    · intro u hu1 v hv2 heq
      subst heq
      simp only [List.mem_cons, Finset.mem_toList] at hu1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hu1 with rfl | hvR
      · rcases hv2 with h | h
        · exact hzx h.symm
        · exact hwx h.symm
      · simp only [Rest, Finset.mem_erase] at hvR
        rcases hv2 with rfl | rfl
        · exact hvR.2.1 rfl
        · exact hvR.1 rfl
  have hQ_inH : ∀ v ∈ Q, v ∈ H := by
    intro v hv
    simp only [Q, List.mem_append, List.mem_cons, Finset.mem_toList, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | hvR) | rfl | rfl
    · exact hx
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvR))
    · exact hzH
    · exact hwH
  have hQ_sp : SquarePath G Q := SquarePath.of_clique G hQ_nd
    (fun a ha b hb hab => hH_clique a (hQ_inH a ha) b (hQ_inH b hb) hab)
  have hQ_0 : Q[0]'(by omega) = x := by simp [Q]
  have hQ_l2 : Q[Q.length - 2]'(by omega) = z := by
    have hpre : (x :: Rest.toList).length = h - 2 := by
      simp [Finset.length_toList, hRest_card]; omega
    have h1 : Q[Q.length - 2]'(by omega) = Q[h - 2]'(by omega) := by congr 1; omega
    rw [h1]; simp only [Q]
    rw [List.getElem_append_right (by omega)]
    simp [hpre]
  have hQ_l1 : Q[Q.length - 1]'(by omega) = w := by
    have hpre : (x :: Rest.toList).length = h - 2 := by
      simp [Finset.length_toList, hRest_card]; omega
    have h1 : Q[Q.length - 1]'(by omega) = Q[h - 1]'(by omega) := by congr 1; omega
    rw [h1]; simp only [Q]
    rw [List.getElem_append_right (by omega)]
    simp [hpre, show h - 1 - (h - 2) = 1 by omega]
  -- Build (S.drop h).reverse ++ Q ++ [S[h - 2]] of length (s - h) + h + 1 = s + 1!
  let A := (S.drop h).reverse
  have hA_sp : SquarePath G A := (hS.1.drop h).reverse
  have hA_len : A.length = s - h := by simp [A, s]
  have hAQ_sp : SquarePath G (A ++ Q) := by
    apply SquarePath.append hA_sp hQ_sp
    · intro v hvA hvQ
      exact (hmemH v).mp (hQ_inH v hvQ) (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1, hQ_0]; exact (hall_Sh x hx).symm
    · intro _ _
      have hA2 : A[A.length - 2]'(by omega) = S[h + 1]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]
        simp only [List.length_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      rw [hA2, hQ_0]; exact hxh1.symm
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1]; exact (hall_Sh _ (hQ_inH _ (List.getElem_mem _))).symm
  have hnot_hm2 : S[h - 2]'(by omega) ∉ A ++ Q := by
    simp only [List.mem_append, not_or]
    constructor
    · intro hvA
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
      simp only [List.length_drop, List.getElem_drop] at hj heq
      have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
      have := hnd (a₁ := ⟨h + j, by omega⟩) (a₂ := ⟨h - 2, by omega⟩) heq
      simp at this; omega
    · intro hvQ
      exact (hmemH _).mp (hQ_inH _ hvQ) (List.getElem_mem _)
  have hfull_sp : SquarePath G ((A ++ Q) ++ [S[h - 2]'(by omega)]) := by
    apply SquarePath.concat hAQ_sp hnot_hm2
    · intro _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (A ++ Q).length - 1 - A.length = Q.length - 1 := by rw [List.length_append]; omega
      simp only [hidx, hQ_l1]
      exact (Finset.mem_filter.mp hwN2).2.symm
    · intro _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (A ++ Q).length - 2 - A.length = Q.length - 2 := by rw [List.length_append]; omega
      simp only [hidx, hQ_l2]
      exact (Finset.mem_filter.mp hzN2).2.symm
  have hle := (hS.2 _ hfull_sp).length_le
  simp only [List.length_append, List.length_singleton, hA_len, hQ_len] at hle
  omega

/-- Case 1 of `lemma10_clique_contra`: every vertex of `H` sees `S[h+1], S[h+2], S[h-1]`
and misses `S[h]`. -/
private lemma lemma10_clique_case1 {S : List V} (hS : IsOptimal G S)
    (hH_clique : ∀ u ∈ S.toFinsetᶜ, ∀ v ∈ S.toFinsetᶜ, u ≠ v → G.Adj u v)
    (hh_ge4 : 4 ≤ S.toFinsetᶜ.card) (hs_ge_2h2 : 2 * S.toFinsetᶜ.card + 2 ≤ S.length)
    (hall_H : ∀ z ∈ S.toFinsetᶜ,
      G.Adj z (S[S.toFinsetᶜ.card + 1]'(by omega)) ∧
      G.Adj z (S[S.toFinsetᶜ.card + 2]'(by omega)) ∧
      G.Adj z (S[S.toFinsetᶜ.card - 1]'(by omega)) ∧
      ¬ G.Adj z (S[S.toFinsetᶜ.card]'(by omega)))
    (hstep_zero : ∀ {u v : V}, u ∈ S.toFinsetᶜ → v ∈ S.toFinsetᶜ → u ≠ v →
      degEdge G u v {S[S.toFinsetᶜ.card - 2]'(by omega)} = 0 →
      degEdge G u v {S[S.toFinsetᶜ.card - 3]'(by omega)} = 2) : False := by
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hh_def : H.card = h := rfl
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  change ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v at hH_clique
  change 4 ≤ h at hh_ge4
  change 2 * h + 2 ≤ s at hs_ge_2h2
  change ∀ z ∈ H, G.Adj z (S[h + 1]'(by omega)) ∧ G.Adj z (S[h + 2]'(by omega)) ∧
    G.Adj z (S[h - 1]'(by omega)) ∧ ¬ G.Adj z (S[h]'(by omega)) at hall_H
  have hH_ham : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      ∃ Q, SquarePath G Q ∧ StartsAt Q u v ∧ Q.Disjoint S ∧ Q.length = h ∧ ∀ z, z ∈ Q ↔ z ∈ H := by
    intro u hu v hv huv
    let R := (H.erase u).erase v
    let Q := u :: v :: R.toList
    have hQ_nd : Q.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, R.nodup_toList⟩⟩
      · simp only [List.mem_cons, Finset.mem_toList, not_or]
        exact ⟨huv, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩
      · simp only [Finset.mem_toList]
        exact fun hm => (Finset.mem_erase.mp hm).1 rfl
    have hQ_mem : ∀ z, z ∈ Q ↔ z ∈ H := fun z => by
      simp only [Q, List.mem_cons, Finset.mem_toList, R, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
      · intro hz; by_cases h1 : z = u
        · exact Or.inl h1
        · by_cases h2 : z = v
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hz⟩)
    have hQ_len : Q.length = h := by
      simp only [Q, List.length_cons, Finset.length_toList, R]
      have hv' : v ∈ H.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]; omega
    exact ⟨Q, SquarePath.of_clique G hQ_nd
        (fun a ha b hb hab => hH_clique a ((hQ_mem a).mp ha) b ((hQ_mem b).mp hb) hab),
      ⟨by omega, rfl, rfl⟩,
      fun z hzQ hzS => (hmemH z).mp ((hQ_mem z).mp hzQ) hzS, hQ_len, hQ_mem⟩
  have hno_hm2 : ∀ z ∈ H, ¬ G.Adj z (S[h - 2]'(by omega)) := by
    intro z hz hzm2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (H.erase z).card by
      rw [Finset.card_erase_of_mem hz]; omega)
    have hwH : w ∈ H := Finset.mem_of_mem_erase hw
    have hwz : w ≠ z := Finset.ne_of_mem_erase hw
    obtain ⟨Qrev, hQrev_sp, hQrev_st, _, hQrev_len, hQrev_mem⟩ := hH_ham z hz w hwH hwz.symm
    let Q := Qrev.reverse
    have hQ_sp : SquarePath G Q := hQrev_sp.reverse
    have hQ_len : Q.length = h := by simp [Q, hQrev_len]
    have hQ_mem : ∀ v, v ∈ Q ↔ v ∈ H := fun v => by simp [Q, hQrev_mem]
    have hQ_last : Q[Q.length - 1]'(by omega) = z := (hQrev_st.reverse).2.2
    have hQ_last2 : Q[Q.length - 2]'(by omega) = w := (hQrev_st.reverse).2.1
    let A := (S.drop (h + 1)).reverse
    have hA_sp : SquarePath G A := (hS.1.drop (h + 1)).reverse
    have hA_len : A.length = s - (h + 1) := by simp [A, s]
    have hAQ_sp : SquarePath G (A ++ Q) := by
      apply SquarePath.append hA_sp hQ_sp
      · intro v hvA hvQ
        exact (hmemH v).mp ((hQ_mem v).mp hvQ) (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S[h + 1]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).1.symm
      · intro _ _
        have hA2 : A[A.length - 2]'(by omega) = S[h + 2]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]
          simp only [List.length_reverse, List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [hA2]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).2.1.symm
      · intro _ _
        have hA1 : A[A.length - 1]'(by omega) = S[h + 1]'(by omega) := by
          simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
        rw [hA1]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).1.symm
    let Tail := [S[h - 1]'(by omega), S[h - 2]'(by omega)]
    have hTail_sp : SquarePath G Tail := SquarePath.pair
      (hS.1.adj_of_dist_le_two (i := h - 1) (j := h - 2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hfull_sp : SquarePath G ((A ++ Q) ++ Tail) := by
      apply SquarePath.append hAQ_sp hTail_sp
      · intro v hvAQ hvT
        simp only [Tail, List.mem_cons, List.not_mem_nil, or_false] at hvT
        simp only [List.mem_append] at hvAQ
        rcases hvAQ with hvA | hvQ
        · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
          simp only [List.length_drop, List.getElem_drop] at hj heq
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          rcases hvT with rfl | rfl
          · have := hnd (a₁ := ⟨h + 1 + j, by omega⟩) (a₂ := ⟨h - 1, by omega⟩) heq; simp at this; omega
          · have := hnd (a₁ := ⟨h + 1 + j, by omega⟩) (a₂ := ⟨h - 2, by omega⟩) heq; simp at this; omega
        · rcases hvT with rfl | rfl <;> exact (hmemH _).mp ((hQ_mem _).mp hvQ) (List.getElem_mem _)
      · intro _ _
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        have hidx : (A ++ Q).length - 1 - A.length = Q.length - 1 := by rw [List.length_append]; omega
        simp only [hidx, hQ_last, Tail, List.getElem_cons_zero]
        exact (hall_H z hz).2.2.1
      · intro _ _
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        have hidx : (A ++ Q).length - 2 - A.length = Q.length - 2 := by rw [List.length_append]; omega
        simp only [hidx, hQ_last2, Tail, List.getElem_cons_zero]
        exact (hall_H w hwH).2.2.1
      · intro _ _
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        have hidx : (A ++ Q).length - 1 - A.length = Q.length - 1 := by rw [List.length_append]; omega
        simp only [hidx, hQ_last, Tail, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hzm2
    have hle := (hS.2 _ hfull_sp).length_le
    simp only [List.length_append, hA_len, hQ_len, Tail, List.length_cons, List.length_nil] at hle
    omega
  have hall_hm3 : ∀ z ∈ H, G.Adj z (S[h - 3]'(by omega)) := by
    intro z hz
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (H.erase z).card by
      rw [Finset.card_erase_of_mem hz]; omega)
    have hwH : w ∈ H := Finset.mem_of_mem_erase hw
    have hwz : w ≠ z := Finset.ne_of_mem_erase hw
    have h0 : degEdge G z w {S[h - 2]'(by omega)} = 0 := by
      rw [degEdge_singleton_eq_zero_iff]; exact ⟨hno_hm2 z hz, hno_hm2 w hwH⟩
    exact ((degEdge_singleton_eq_two_iff G z w _).mp (hstep_zero hz hwH hwz.symm h0)).1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (H.erase x).card by
    rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨Q, hQ_sp, _, _, hQ_len, hQ_mem⟩ :=
    hH_ham x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  let A := (S.drop (h + 1)).reverse
  have hA_sp : SquarePath G A := (hS.1.drop (h + 1)).reverse
  have hA_len : A.length = s - (h + 1) := by simp [A, s]
  have hAQ_sp : SquarePath G (A ++ Q) := by
    apply SquarePath.append hA_sp hQ_sp
    · intro v hvA hvQ
      exact (hmemH v).mp ((hQ_mem v).mp hvQ) (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h + 1]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).1.symm
    · intro _ _
      have hA2 : A[A.length - 2]'(by omega) = S[h + 2]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]
        simp only [List.length_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      rw [hA2]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).2.1.symm
    · intro _ _
      have hA1 : A[A.length - 1]'(by omega) = S[h + 1]'(by omega) := by
        simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
      rw [hA1]; exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).1.symm
  let Tail := [S[h - 1]'(by omega), S[h - 3]'(by omega), S[h - 2]'(by omega)]
  have hTail_sp : SquarePath G Tail := by
    have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
    have hne : ∀ (i j : ℕ) (hi : i < s) (hj : j < s), i ≠ j → S[i] ≠ S[j] :=
      fun i j hi hj hne heq => hne (congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
    refine ⟨by simp [Tail, hne (h - 1) (h - 3) (by omega) (by omega) (by omega),
        hne (h - 1) (h - 2) (by omega) (by omega) (by omega),
        hne (h - 3) (h - 2) (by omega) (by omega) (by omega)], ?_, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 := by simp [Tail] at hi; omega
      rcases this with rfl | rfl
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 1) (j := h - 3)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 3) (j := h - 2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i hi; have : i = 0 := by simp [Tail] at hi; omega
      subst this
      simpa [Tail] using hS.1.adj_of_dist_le_two (i := h - 1) (j := h - 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfull_sp : SquarePath G ((A ++ Q) ++ Tail) := by
    apply SquarePath.append hAQ_sp hTail_sp
    · intro v hvAQ hvT
      simp only [Tail, List.mem_cons, List.not_mem_nil, or_false] at hvT
      simp only [List.mem_append] at hvAQ
      rcases hvAQ with hvA | hvQ
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp hvA)
        simp only [List.length_drop, List.getElem_drop] at hj heq
        have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
        rcases hvT with rfl | rfl | rfl
        · have := hnd (a₁ := ⟨h + 1 + j, by omega⟩) (a₂ := ⟨h - 1, by omega⟩) heq; simp at this; omega
        · have := hnd (a₁ := ⟨h + 1 + j, by omega⟩) (a₂ := ⟨h - 3, by omega⟩) heq; simp at this; omega
        · have := hnd (a₁ := ⟨h + 1 + j, by omega⟩) (a₂ := ⟨h - 2, by omega⟩) heq; simp at this; omega
      · rcases hvT with rfl | rfl | rfl <;> exact (hmemH _).mp ((hQ_mem _).mp hvQ) (List.getElem_mem _)
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).2.2.1
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact (hall_H _ ((hQ_mem _).mp (List.getElem_mem _))).2.2.1
    · intro _ _
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact hall_hm3 _ ((hQ_mem _).mp (List.getElem_mem _))
  have hle := (hS.2 _ hfull_sp).length_le
  simp only [List.length_append, hA_len, hQ_len, Tail, List.length_cons, List.length_nil] at hle
  omega

/-- Final step of Fan–Kierstead Lemma 10: if `H = Sᶜ` is a clique `K_h` with `h ≥ 4`,
`|S| ≥ 2 * h + 2`, and `n % 3 = 2`, a longer square-path exists (contradiction). -/
private lemma lemma10_clique_contra {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    (hH_clique : ∀ u ∈ S.toFinsetᶜ, ∀ v ∈ S.toFinsetᶜ, u ≠ v → G.Adj u v)
    (hh_ge4 : 4 ≤ S.toFinsetᶜ.card) (hs_ge_2h2 : 2 * S.toFinsetᶜ.card + 2 ≤ S.length)
    (hn_mod3 : Fintype.card V % 3 = 2) : False := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  change ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v at hH_clique
  change 4 ≤ h at hh_ge4
  change 2 * h + 2 ≤ s at hs_ge_2h2
  change n % 3 = 2 at hn_mod3
  -- Helper: any ordered pair of distinct vertices in H starts a Hamiltonian square-path of H!
  have hH_ham : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      ∃ Q, SquarePath G Q ∧ StartsAt Q u v ∧ Q.Disjoint S ∧ Q.length = h ∧ ∀ z, z ∈ Q ↔ z ∈ H := by
    intro u hu v hv huv
    let R := (H.erase u).erase v
    let Q := u :: v :: R.toList
    have hQ_nd : Q.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, R.nodup_toList⟩⟩
      · simp only [List.mem_cons, Finset.mem_toList, not_or]
        exact ⟨huv, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩
      · simp only [Finset.mem_toList]
        exact fun hm => (Finset.mem_erase.mp hm).1 rfl
    have hQ_mem : ∀ z, z ∈ Q ↔ z ∈ H := fun z => by
      simp only [Q, List.mem_cons, Finset.mem_toList, R, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
      · intro hz; by_cases h1 : z = u
        · exact Or.inl h1
        · by_cases h2 : z = v
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hz⟩)
    have hQ_len : Q.length = h := by
      simp only [Q, List.length_cons, Finset.length_toList, R]
      have hv' : v ∈ H.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]; omega
    exact ⟨Q, SquarePath.of_clique G hQ_nd
        (fun a ha b hb hab => hH_clique a ((hQ_mem a).mp ha) b ((hQ_mem b).mp hb) hab),
      ⟨by omega, rfl, rfl⟩,
      fun z hzQ hzS => (hmemH z).mp ((hQ_mem z).mp hzQ) hzS, hQ_len, hQ_mem⟩
  -- For every edge xy of H: (2.11) 3 * degEdge G x y S = 4s - 2h + 4, and
  -- q(xy), q'(xy) ∈ {h, h+1} satisfy q(xy) = q'(xy)!
  have h211 : ∀ {x y : V}, x ∈ H → y ∈ H → x ≠ y →
      3 * degEdge G x y S.toFinset = 4 * s - 2 * h + 4 := by
    intro x y hx hy hxy
    have h9 := (lemma9 G hS ((hmemH x).mp hx) ((hmemH y).mp hy) (p := h) (by omega) (by omega)
      (by obtain ⟨Q, a, b, c, d, _⟩ := hH_ham x hx y hy hxy; exact ⟨Q, a, b, c, by omega⟩)
      (by obtain ⟨Q, a, b, c, d, _⟩ := hH_ham y hy x hx hxy.symm; exact ⟨Q, a, b, c, by omega⟩)).1
    have hdxH : degSet G x H = h - 1 := by
      have hsub : H.filter (G.Adj x) = H.erase x := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hadj⟩ => ⟨hadj.ne', hz⟩, fun ⟨hne, hz⟩ => ⟨hz, hH_clique x hx z hz hne.symm⟩⟩
      unfold degSet; rw [hsub, Finset.card_erase_of_mem hx]
    have hdyH : degSet G y H = h - 1 := by
      have hsub : H.filter (G.Adj y) = H.erase y := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hadj⟩ => ⟨hadj.ne', hz⟩, fun ⟨hne, hz⟩ => ⟨hz, hH_clique y hy z hz hne.symm⟩⟩
      unfold degSet; rw [hsub, Finset.card_erase_of_mem hy]
    have hdx := hdeg x ((hmemH x).mp hx)
    have hdy := hdeg y ((hmemH y).mp hy)
    have hc := degEdge_compl_add G x y S.toFinset
    change degEdge G x y S.toFinset + degEdge G x y H = G.degree x + G.degree y at hc
    change 3 * degEdge G x y S.toFinset ≤ 4 * s - 2 * h + 6 at h9
    change 2 * n ≤ 3 * G.degree x + 1 at hdx
    change 2 * n ≤ 3 * G.degree y + 1 at hdy
    unfold degEdge at h9 hc ⊢
    -- Note 4s - 2h + 6 ≡ 2 (mod 3) since n = s + h ≡ 2 (mod 3), so 3 * degEdge ≤ 4s - 2h + 4!
    omega
  -- Helper: get the lemma9_decomp for any distinct x, y ∈ H
  have hdecomp_H : ∀ {x y : V}, x ∈ H → y ∈ H → x ≠ y →
      let q := if degEdge G x y {S[h]'(by omega)} ≤ 1 then h + 1 else h
      let q' := if degEdge G x y {S[s - 1 - h]'(by omega)} ≤ 1 then h + 1 else h
      q = q' ∧
      degEdge G x y (seg S 0 q).toFinset = q ∧
      (∀ i (hi : i < q), degEdge G x y {S[i]'(by have : q ≤ h + 1 := by { dsimp [q]; split_ifs <;> omega }; omega)} = 0 →
        1 ≤ i ∧ degEdge G x y {S[i - 1]'(by have : q ≤ h + 1 := by { dsimp [q]; split_ifs <;> omega }; omega)} = 2) ∧
      (q = h + 1 →
        degEdge G x y {S[h + 1]'(by omega)} = 2 ∧
        degEdge G x y {S[h + 2]'(by omega)} = 2 ∧
        degEdge G x y {S[h]'(by omega)} = 0 ∧
        degEdge G x y {S[h - 1]'(by omega)} = 2) ∧
      (q = h → 3 * degList G x (seg S h (s - 2 * h)) = 2 * (s - 2 * h) + 2) := by
    intro x y hx hy hxy
    let q := if degEdge G x y {S[h]'(by omega)} ≤ 1 then h + 1 else h
    let q' := if degEdge G x y {S[s - 1 - h]'(by omega)} ≤ 1 then h + 1 else h
    have hd := lemma9_decomp G hS ((hmemH x).mp hx) ((hmemH y).mp hy) (p := h) (by omega) (by omega)
      (by obtain ⟨Q, a, b, c, d, _⟩ := hH_ham x hx y hy hxy; exact ⟨Q, a, b, c, by omega⟩)
      (by obtain ⟨Q, a, b, c, d, _⟩ := hH_ham y hy x hx hxy.symm; exact ⟨Q, a, b, c, by omega⟩)
      (q := q) (q' := q') rfl rfl
    rcases hd with ⟨_, hQ_le, hQ_eq, hQ'_le, _, hsplit⟩
    change degEdge G x y (seg S (s - q') q').toFinset ≤ q' at hQ'_le
    change degEdge G x y S.toFinset =
      degEdge G x y (seg S 0 q).toFinset +
      degEdge G x y (seg S q (s - q - q')).toFinset +
      degEdge G x y (seg S (s - q') q').toFinset at hsplit
    have hq_rng : q = h ∨ q = h + 1 := by dsimp [q]; split_ifs <;> simp
    have hq'_rng : q' = h ∨ q' = h + 1 := by dsimp [q']; split_ifs <;> simp
    have hRx := lemma1_optimal G hS (by omega) ((hmemH x).mp hx) (a := q) (q := s - q - q') (by omega)
    have hRy := lemma1_optimal G hS (by omega) ((hmemH y).mp hy) (a := q) (q := s - q - q') (by omega)
    have hR_sum : degEdge G x y (seg S q (s - q - q')).toFinset =
        degList G x (seg S q (s - q - q')) + degList G y (seg S q (s - q - q')) := rfl
    have hEq := h211 hx hy hxy
    have hqq' : q = q' := by
      by_contra hne
      have hsum1 : q + q' = 2 * h + 1 := by omega
      have hmod1 : (s - q - q') % 3 = 1 := by omega
      have hRx1 : 3 * degList G x (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 1 := by omega
      have hRy1 : 3 * degList G y (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 1 := by omega
      omega
    have hQ_exact : degEdge G x y (seg S 0 q).toFinset = q := by
      rcases hq_rng with hqh | hqh1
      · have hRx2 : 3 * degList G x (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 2 := by omega
        have hRy2 : 3 * degList G y (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 2 := by omega
        omega
      · omega
    refine ⟨hqq', hQ_exact, hQ_eq hQ_exact, ?_, ?_⟩
    · intro hq1
      have hq'1 : q' = h + 1 := by omega
      have hRx_eq : 3 * degList G x (seg S q (s - q - q')) = 2 * (s - q - q') + 3 := by omega
      have hRy_eq : 3 * degList G y (seg S q (s - q - q')) = 2 * (s - q - q') + 3 := by omega
      have h2x := lemma2_left_optimal G hS (by omega) ((hmemH x).mp hx) (by omega) hRx_eq
      have h2y := lemma2_left_optimal G hS (by omega) ((hmemH y).mp hy) (by omega) hRy_eq
      rcases h2x with ⟨⟨_, hxq, hxq1⟩, hx_prev⟩
      rcases h2y with ⟨⟨_, hyq, hyq1⟩, hy_prev⟩
      have h_h1 : degEdge G x y {S[h + 1]'(by omega)} = 2 := by
        rw [degEdge_singleton_eq_two_iff]
        have hEqS : S[h + 1]'(by omega) = S[q]'(by omega) := by congr 1; omega
        rw [hEqS]; exact ⟨hxq, hyq⟩
      have h_h2 : degEdge G x y {S[h + 2]'(by omega)} = 2 := by
        rw [degEdge_singleton_eq_two_iff]
        have hEqS : S[h + 2]'(by omega) = S[q + 1]'(by omega) := by congr 1; omega
        rw [hEqS]; exact ⟨hxq1, hyq1⟩
      have h_h0 : degEdge G x y {S[h]'(by omega)} = 0 := by
        rw [degEdge_singleton_eq_zero_iff]
        have hEqS : S[h]'(by omega) = S[q - 1]'(by omega) := by congr 1; omega
        rw [hEqS]; exact ⟨hx_prev (by omega), hy_prev (by omega)⟩
      have h_hm1 := (hQ_eq hQ_exact h (by omega) h_h0).2
      exact ⟨h_h1, h_h2, h_h0, h_hm1⟩
    · intro hq0
      have hq'0 : q' = h := by omega
      have hRx2 : 3 * degList G x (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 2 := by omega
      have hRy2 : 3 * degList G y (seg S q (s - q - q')) ≤ 2 * (s - q - q') + 2 := by omega
      have heq_x : 3 * degList G x (seg S q (s - q - q')) = 2 * (s - q - q') + 2 := by omega
      have hseg_eq : seg S h (s - 2 * h) = seg S q (s - q - q') := by
        congr 1 <;> omega
      rw [hseg_eq, heq_x]; omega
  -- Split into Case 1 (∃ edge with q = h + 1) and Case 2 (∀ edge, q = h)!
  by_cases hcase1 : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ degEdge G x y {S[h]'(by omega)} ≤ 1
  · -- Case 1: ALL vertices of H see S[h + 1], S[h + 2], and S[h - 1], and NONE see S[h]!
    rcases hcase1 with ⟨x, hx, y, hy, hxy, hle1⟩
    have hd_xy := hdecomp_H hx hy hxy
    have hq_xy : (if degEdge G x y {S[h]'(by omega)} ≤ 1 then h + 1 else h) = h + 1 := ite_eq_left hle1
    obtain ⟨hxy_h1, hxy_h2, hxy_h0, hxy_hm1⟩ := hd_xy.2.2.2.1 hq_xy
    rw [degEdge_singleton_eq_two_iff] at hxy_h1 hxy_h2 hxy_hm1
    rw [degEdge_singleton_eq_zero_iff] at hxy_h0
    have hall_H : ∀ z ∈ H,
        G.Adj z (S[h + 1]'(by omega)) ∧ G.Adj z (S[h + 2]'(by omega)) ∧
        G.Adj z (S[h - 1]'(by omega)) ∧ ¬ G.Adj z (S[h]'(by omega)) := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; exact ⟨hxy_h1.1, hxy_h2.1, hxy_hm1.1, hxy_h0.1⟩
      · have hxz_le1 : degEdge G x z {S[h]'(by omega)} ≤ 1 := by
          rw [degEdge_singleton, ite_eq_right hxy_h0.1]; split_ifs <;> omega
        have hd_xz := hdecomp_H hx hz (Ne.symm hzx)
        have hq_xz : (if degEdge G x z {S[h]'(by omega)} ≤ 1 then h + 1 else h) = h + 1 :=
          ite_eq_left hxz_le1
        obtain ⟨h1, h2, h0, hm1⟩ := hd_xz.2.2.2.1 hq_xz
        rw [degEdge_singleton_eq_two_iff] at h1 h2 hm1
        rw [degEdge_singleton_eq_zero_iff] at h0
        exact ⟨h1.2, h2.2, hm1.2, h0.2⟩
    -- Apply Case 1 helper!
    exact lemma10_clique_case1 G hS hH_clique hh_ge4 hs_ge_2h2 hall_H (fun {u v} hu hv huv h0 => by
      have hd_uv := hdecomp_H hu hv huv
      have hq_uv : (if degEdge G u v {S[h]'(by omega)} ≤ 1 then h + 1 else h) = h + 1 := by
        rw [ite_eq_left]; rw [degEdge_singleton, ite_eq_right (hall_H u hu).2.2.2,
          ite_eq_right (hall_H v hv).2.2.2]; omega
      have h2 := (hd_uv.2.2.1 (h - 2) (by rw [hq_uv]; omega) h0).2
      have hEqS : S[h - 2 - 1]'(by omega) = S[h - 3]'(by omega) := by congr 1
      rwa [hEqS] at h2)
  · -- Case 2: For ALL distinct x, y ∈ H, degEdge G x y {S[h]} = 2, i.e., q = q' = h!
    push Not at hcase1
    have hall_Sh : ∀ x ∈ H, G.Adj x (S[h]'(by omega)) := by
      intro x hx
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (H.erase x).card by
        rw [Finset.card_erase_of_mem hx]; omega)
      have h2 := hcase1 x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have hle2 := degEdge_singleton_le_two G x y (S[h]'(by omega))
      exact ((degEdge_singleton_eq_two_iff G x y _).mp (by omega)).1
    have hR_deg : ∀ x ∈ H, 3 * degList G x (seg S h (s - 2 * h)) = 2 * (s - 2 * h) + 2 := by
      intro x hx
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (H.erase x).card by
        rw [Finset.card_erase_of_mem hx]; omega)
      have hd := hdecomp_H hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have hgt1 := hcase1 x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      exact hd.2.2.2.2 (ite_eq_right (by omega))
    -- S[h - 1] sees AT MOST 1 vertex of H!
    have hShm1_le1 : degSet G (S[h - 1]'(by omega)) H ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ (H.filter (G.Adj (S[h - 1]'(by omega)))).card := by
        unfold degSet at hgt1; omega
      obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hge2
      obtain ⟨x, y, hxy, hT2_eq⟩ := Finset.card_eq_two.mp hT2_card
      have hx_mem := hT2_sub (by rw [hT2_eq]; simp : x ∈ T2)
      have hy_mem := hT2_sub (by rw [hT2_eq]; simp : y ∈ T2)
      simp only [Finset.mem_filter] at hx_mem hy_mem
      obtain ⟨Q, hQ_sp, hQ_st, hQ_disj, hQ_len, hQ_mem⟩ := hH_ham x hx_mem.1 y hy_mem.1 hxy
      let A := (S.drop (h - 1)).reverse
      have hA_sp : SquarePath G A := (hS.1.drop (h - 1)).reverse
      have hA_len : A.length = s - (h - 1) := by simp [A, s]
      have hfull_sp : SquarePath G (A ++ Q) := by
        apply SquarePath.append hA_sp hQ_sp
        · intro v hvA hvQ
          exact hQ_disj hvQ (List.mem_of_mem_drop (List.mem_reverse.mp hvA))
        · intro _ _
          have hA1 : A[A.length - 1]'(by omega) = S[h - 1]'(by omega) := by
            simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
          rw [hA1, hQ_st.2.1]; exact hx_mem.2
        · intro _ _
          have hA2 : A[A.length - 2]'(by omega) = S[h]'(by omega) := by
            simp only [A]; rw [List.getElem_reverse]
            simp only [List.length_reverse, List.length_drop, List.getElem_drop]
            congr 1; omega
          rw [hA2, hQ_st.2.1]; exact (hall_Sh x hx_mem.1).symm
        · intro _ _
          have hA1 : A[A.length - 1]'(by omega) = S[h - 1]'(by omega) := by
            simp only [A]; rw [List.getElem_reverse]; simp [List.getElem_drop]
          rw [hA1, hQ_st.2.2]; exact hy_mem.2
      have hle := (hS.2 _ hfull_sp).length_le
      rw [List.length_append, hA_len, hQ_len] at hle
      omega
    -- (2.14): N₂ = N_H(S[h - 2]) has card ≥ h - 1!
    let N₂ := H.filter (G.Adj (S[h - 2]'(by omega)))
    have hN2_ge : h - 1 ≤ N₂.card := by
      let H₀ := H.filter (fun v => ¬ G.Adj (S[h - 1]'(by omega)) v)
      have hH0_card : H₀.card + degSet G (S[h - 1]'(by omega)) H = h := by
        unfold degSet H₀
        rw [Nat.add_comm]
        exact finset_filter_card_add_neg H (G.Adj (S[h - 1]'(by omega)))
      have hH0_ge3 : 3 ≤ H₀.card := by omega
      have hH0_sub_N2 : H₀ ⊆ N₂ := by
        intro v hv
        have hv0 : v ∈ H₀ := hv
        simp only [H₀, Finset.mem_filter] at hv
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (H₀.erase v).card by
          rw [Finset.card_erase_of_mem hv0]; omega)
        have hw_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)
        have hwv : w ≠ v := Finset.ne_of_mem_erase hw
        have hd := hdecomp_H hv.1 hw_mem.1 hwv.symm
        have hgt1 := hcase1 v hv.1 w hw_mem.1 hwv.symm
        have hq_eq : (if degEdge G v w {S[h]'(by omega)} ≤ 1 then h + 1 else h) = h :=
          ite_eq_right (Nat.not_le.mpr hgt1)
        have h0 : degEdge G v w {S[h - 1]'(by omega)} = 0 := by
          rw [degEdge_singleton_eq_zero_iff]
          exact ⟨fun ha => hv.2 ha.symm, fun ha => hw_mem.2 ha.symm⟩
        have h2 := (hd.2.2.1 (h - 1) (by rw [hq_eq]; omega) h0).2
        have hEqS : S[h - 1 - 1]'(by omega) = S[h - 2]'(by omega) := by congr 1
        rw [hEqS, degEdge_singleton_eq_two_iff] at h2
        exact Finset.mem_filter.mpr ⟨hv.1, h2.1.symm⟩
      calc h - 1 ≤ H₀.card := by omega
        _ ≤ N₂.card := Finset.card_le_card hH0_sub_N2
    -- Subcase 2a vs 2b: does ∃ distinct x, y ∈ H with x ≁ S[h + 1] and y ≁ S[h + 1]?
    by_cases h2a : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧
        ¬ G.Adj x (S[h + 1]'(by omega)) ∧ ¬ G.Adj y (S[h + 1]'(by omega))
    · rcases h2a with ⟨x, hx, y, hy, hxy, hxn, hyn⟩
      exact lemma10_clique_sub2a G hS hH_clique hh_ge4 hs_ge_2h2 hn_mod3 hall_Sh hR_deg hN2_ge
        hx hy hxy hxn hyn
    · push Not at h2a
      exact lemma10_clique_sub2b G hS hH_clique hh_ge4 hs_ge_2h2 hall_Sh hN2_ge h2a

omit [DecidableRel G.Adj] in
/-- Helper for Fan–Kierstead Lemma 10 Step 8: appending `y ∈ H \ P` to a clique ordering `L` of `P`
whose last 3 vertices are adjacent to `y` yields a length-`(p+1)` cube-path in `H`. -/
private lemma lemma10_mk_cp_ext {S : List V} {P : List V} {p : ℕ}
    (hP_inH : ∀ v ∈ P, v ∈ S.toFinsetᶜ) (hp_ge4 : 4 ≤ p)
    (hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    {u₁ u₂ z₁ z₂ z₃ y : V}
    (hy : y ∈ S.toFinsetᶜ \ P.toFinset)
    (hz1 : G.Adj z₁ y) (hz2 : G.Adj z₂ y) (hz3 : G.Adj z₃ y)
    (hL_ex : ∃ (L : List V) (_hLlen : L.length = p), L.Nodup ∧ (∀ v ∈ L, v ∈ P) ∧
      StartsAt L u₁ u₂ ∧ L[p - 3]'(by omega) = z₁ ∧ L[p - 2]'(by omega) = z₂ ∧
      L[p - 1]'(by omega) = z₃) :
    ∃ L', CubePath G L' ∧ (∀ v ∈ L', v ∈ S.toFinsetᶜ) ∧ L'.length = p + 1 ∧ StartsAt L' u₁ u₂ := by
  rcases hL_ex with ⟨L, hLlen, hLnd, hLP, hLst, hLz1, hLz2, hLz3⟩
  have hLcp : CubePath G L := CubePath.of_clique hLnd
    (fun a ha b hb hab => hP_clique a (hLP a ha) b (hLP b hb) hab)
  have hy_notL : y ∉ L := fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr (hLP y hm))
  have hcp' : CubePath G (L ++ [y]) := by
    refine ⟨SquarePath.concat hLcp.1 hy_notL
      (fun _ => by simpa [hLlen, hLz3] using hz3)
      (fun _ => by simpa [hLlen, hLz2] using hz2), ?_⟩
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 3 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hLcp.2 i hlt
    · have hi_eq : i = p - 3 := by omega
      subst hi_eq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simpa [hLz1, show p - 3 + 3 - L.length = 0 by omega] using hz1
  refine ⟨L ++ [y], hcp', fun v hv => by
      simp at hv; rcases hv with hv | rfl
      · exact hP_inH v (hLP v hv)
      · exact (Finset.mem_sdiff.mp hy).1,
    by simp [hLlen], ⟨by simp [hLlen]; omega, ?_, ?_⟩⟩
  · rw [List.getElem_append_left (by omega)]; exact hLst.2.1
  · rw [List.getElem_append_left (by omega)]; exact hLst.2.2

/-- Helper for Fan–Kierstead Lemma 10 Step 8: any vertex `y ∈ H \ P` has at most 2 neighbors
in `P \ {x₁, x₂}`. -/
private lemma lemma10_deg_non12 {S : List V} {P : List V} {p : ℕ}
    (hP_cp : CubePath G P) (hP_inH : ∀ v ∈ P, v ∈ S.toFinsetᶜ)
    (hP_len : P.length = p) (hp_ge4 : 4 ≤ p)
    (hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    (hP_bad : S.length + 2 ≤ degEdge G (P[0]'(by omega)) (P[1]'(by omega)) S.toFinset)
    (hP_max : ∀ L : List V, CubePath G L → (∀ v ∈ L, v ∈ S.toFinsetᶜ) → (h2 : 2 ≤ L.length) →
      S.length + 2 ≤ degEdge G (L[0]'(by omega)) (L[1]'(by omega)) S.toFinset → L.length ≤ p)
    {y : V} (hy : y ∈ S.toFinsetᶜ \ P.toFinset) :
    degSet G y ((P.toFinset.erase (P[0]'(by omega))).erase (P[1]'(by omega))) ≤ 2 := by
  let x₁ := P[0]'(by omega)
  let x₂ := P[1]'(by omega)
  have hx₁₂ : G.Adj x₁ x₂ := hP_cp.1.adj_dist1 (i := 0) (by omega)
  have hP_card : P.toFinset.card = p := by rw [List.toFinset_card_of_nodup hP_cp.1.1, hP_len]
  rw [Finset.mem_sdiff] at hy
  by_contra hgt
  change ¬ degSet G y ((P.toFinset.erase x₁).erase x₂) ≤ 2 at hgt
  have hge3 : 3 ≤ (((P.toFinset.erase x₁).erase x₂).filter (G.Adj y)).card := by
    unfold degSet at hgt; omega
  obtain ⟨N3, hN3_sub, hN3_card⟩ := Finset.exists_subset_card_eq hge3
  let Mid := ((P.toFinset.erase x₁).erase x₂) \ N3
  let Init := x₁ :: x₂ :: (Mid.toList ++ N3.toList)
  let L := Init ++ [y]
  have hN3_subP : N3 ⊆ (P.toFinset.erase x₁).erase x₂ :=
    hN3_sub.trans (Finset.filter_subset _ _)
  have hL_subP_init : ∀ v ∈ Init, v ∈ P := by
    intro v hv
    simp only [Init, List.mem_cons, List.mem_append, Finset.mem_toList] at hv
    rcases hv with rfl | rfl | hv | hv
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1))
    · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (hN3_subP hv)))
  have hinit_nd : Init.Nodup := by
    have hMN_nd : (Mid.toList ++ N3.toList).Nodup := by
      refine List.nodup_append.mpr ⟨Mid.nodup_toList, N3.nodup_toList, ?_⟩
      intro u hu1 v hv2 heq
      subst heq
      rw [Finset.mem_toList] at hu1 hv2
      exact (Finset.mem_sdiff.mp hu1).2 hv2
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hMN_nd⟩⟩
    · simp only [List.mem_cons, List.mem_append, Finset.mem_toList, not_or]
      refine ⟨hx₁₂.ne, fun hm => ?_, fun hn => ?_⟩
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hm).1)).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hN3_subP hn))).1 rfl
    · simp only [List.mem_append, Finset.mem_toList, not_or]
      refine ⟨fun hm => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1 rfl,
        fun hn => (Finset.mem_erase.mp (hN3_subP hn)).1 rfl⟩
  have hinit_len : Init.length = p := by
    simp only [Init, List.length_cons, List.length_append, Finset.length_toList]
    have hx1P : x₁ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hx2P : x₂ ∈ P.toFinset.erase x₁ :=
      Finset.mem_erase.mpr ⟨hx₁₂.ne', List.mem_toFinset.mpr (List.getElem_mem _)⟩
    rw [Finset.card_sdiff_of_subset hN3_subP, Finset.card_erase_of_mem hx2P,
      Finset.card_erase_of_mem hx1P, hP_card, hN3_card]
    have : 3 ≤ p - 2 := by
      have := Finset.card_le_card hN3_subP
      rw [Finset.card_erase_of_mem hx2P, Finset.card_erase_of_mem hx1P, hP_card, hN3_card] at this
      omega
    omega
  have hInit_cp : CubePath G Init := CubePath.of_clique hinit_nd
    (fun u hu v hv huv => hP_clique u (hL_subP_init u hu) v (hL_subP_init v hv) huv)
  have hy_not_Init : y ∉ Init := fun hm => hy.2 (List.mem_toFinset.mpr (hL_subP_init y hm))
  have hlast3 : ∀ j (hj1 : p - 3 ≤ j) (hj2 : j < p), G.Adj (Init[j]'(by omega)) y := by
    intro j hj1 hj2
    have hmem_N3 : Init[j]'(by omega) ∈ N3 := by
      have hpre_len : (x₁ :: x₂ :: Mid.toList).length = p - 3 := by
        simp only [List.length_cons, Finset.length_toList]
        have hx1P : x₁ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hx2P : x₂ ∈ P.toFinset.erase x₁ :=
          Finset.mem_erase.mpr ⟨hx₁₂.ne', List.mem_toFinset.mpr (List.getElem_mem _)⟩
        rw [Finset.card_sdiff_of_subset hN3_subP, Finset.card_erase_of_mem hx2P,
          Finset.card_erase_of_mem hx1P, hP_card, hN3_card]
        have := Finset.card_le_card hN3_subP
        rw [Finset.card_erase_of_mem hx2P, Finset.card_erase_of_mem hx1P, hP_card, hN3_card] at this
        omega
      have hInit_eq : Init = (x₁ :: x₂ :: Mid.toList) ++ N3.toList := by simp [Init]
      have hget : Init[j]'(by omega) =
          N3.toList[j - (p - 3)]'(by rw [Finset.length_toList, hN3_card]; omega) := by
        simp only [hInit_eq]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp (hN3_sub hmem_N3)).2.symm
  have hL_cp : CubePath G L := by
    refine ⟨SquarePath.concat hInit_cp.1 hy_not_Init
      (fun _ => by simpa [hinit_len] using hlast3 (p - 1) (by omega) (by omega))
      (fun _ => by simpa [hinit_len] using hlast3 (p - 2) (by omega) (by omega)), ?_⟩
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 3 < Init.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hInit_cp.2 i hlt
    · have hi_eq : i = p - 3 := by omega
      subst hi_eq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simpa [show p - 3 + 3 - Init.length = 0 by omega] using hlast3 (p - 3) (by omega) (by omega)
  have hL_len : L.length = p + 1 := by simp [L, hinit_len]
  have hL_inH : ∀ u ∈ L, u ∈ S.toFinsetᶜ := fun u hu => by
    simp only [L, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hP_inH u (hL_subP_init u hu)
    · exact hy.1
  have hL_0 : L[0]'(by omega) = x₁ := by simp [L, Init]
  have hL_1 : L[1]'(by omega) = x₂ := by simp [L, Init]
  have := hP_max L hL_cp hL_inH (by omega) (by rw [hL_0, hL_1]; exact hP_bad)
  omega

/-- Helper for Fan–Kierstead Lemma 10 Step 8: rules out a triangle `{a, b, c} ⊆ P` where `(a, b)`
and `(a, c)` both start length-`(p+1)` cube-paths in `H` and no vertex of `H \ P` sees all 3. -/
private lemma lemma10_contra_tri {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {P : List V} {p : ℕ}
    (hP_cp : CubePath G P) (hP_inH : ∀ v ∈ P, v ∈ S.toFinsetᶜ)
    (hP_len : P.length = p) (hp_ge4 : 4 ≤ p) (hs_ge : 2 * p + 2 ≤ S.length)
    (hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    (hP_max : ∀ L : List V, CubePath G L → (∀ v ∈ L, v ∈ S.toFinsetᶜ) → (h2 : 2 ≤ L.length) →
      S.length + 2 ≤ degEdge G (L[0]'(by omega)) (L[1]'(by omega)) S.toFinset → L.length ≤ p)
    {a b c : V} (ha : a ∈ P.toFinset) (hb : b ∈ P.toFinset) (hc : c ∈ P.toFinset)
    (_hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c)
    (hL1 : ∃ L1, CubePath G L1 ∧ (∀ v ∈ L1, v ∈ S.toFinsetᶜ) ∧ L1.length = p + 1 ∧ StartsAt L1 a b)
    (hL2 : ∃ L2, CubePath G L2 ∧ (∀ v ∈ L2, v ∈ S.toFinsetᶜ) ∧ L2.length = p + 1 ∧ StartsAt L2 a c)
    (hno_w : ∀ w ∈ S.toFinsetᶜ \ P.toFinset, degTri G a b c {w} ≤ 2) : False := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hP_sub : P.toFinset ⊆ H := fun v hv => hP_inH v (List.mem_toFinset.mp hv)
  have hP_card : P.toFinset.card = p := by rw [List.toFinset_card_of_nodup hP_cp.1.1, hP_len]
  have hnot_ab : degEdge G a b S.toFinset ≤ s + 1 := by
    by_contra hgt
    rcases hL1 with ⟨L1, hcp1, hin1, hlen1, hst1⟩
    have := hP_max L1 hcp1 hin1 (by omega) (by rw [hst1.2.1, hst1.2.2]; omega)
    omega
  have hnot_ac : degEdge G a c S.toFinset ≤ s + 1 := by
    by_contra hgt
    rcases hL2 with ⟨L2, hcp2, hin2, hlen2, hst2⟩
    have := hP_max L2 hcp2 hin2 (by omega) (by rw [hst2.2.1, hst2.2.2]; omega)
    omega
  have h9_bc : 3 * degEdge G b c S.toFinset ≤ 4 * s - 2 * p + 6 := by
    have hbc_path : ∀ u v, u ∈ P.toFinset → v ∈ P.toFinset → u ≠ v →
        ∃ Q, SquarePath G Q ∧ StartsAt Q u v ∧ Q.Disjoint S ∧ p ≤ Q.length := by
      intro u v hu hv huv
      let R := (P.toFinset.erase u).erase v
      let Q := u :: v :: R.toList
      have hQ_nd : Q.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, R.nodup_toList⟩⟩
        · simp only [List.mem_cons, Finset.mem_toList, not_or]
          exact ⟨huv, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩
        · simp only [Finset.mem_toList]
          exact fun hm => (Finset.mem_erase.mp hm).1 rfl
      have hQ_subP : ∀ z ∈ Q, z ∈ P := by
        intro z hz; simp only [Q, List.mem_cons, Finset.mem_toList] at hz
        rcases hz with rfl | rfl | hz
        · exact List.mem_toFinset.mp hu
        · exact List.mem_toFinset.mp hv
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      have hQ_len : Q.length = p := by
        simp only [Q, List.length_cons, Finset.length_toList, R]
        have hv' : v ∈ P.toFinset.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hP_card]; omega
      exact ⟨Q, SquarePath.of_clique G hQ_nd
          (fun w₁ hw₁ w₂ hw₂ hw => hP_clique w₁ (hQ_subP w₁ hw₁) w₂ (hQ_subP w₂ hw₂) hw),
        ⟨by omega, rfl, rfl⟩,
        fun z hzQ hzS => (hmemH z).mp (hP_inH z (hQ_subP z hzQ)) hzS, by omega⟩
    exact (lemma9 G hS ((hmemH b).mp (hP_sub hb)) ((hmemH c).mp (hP_sub hc))
      (p := p) (by omega) (by omega) (hbc_path b c hb hc hbc) (hbc_path c b hc hb hbc.symm)).1
  have htri_S : degTri G a b c S.toFinset ≤ 2 * s - p + 1 := by
    have h2 : 2 * degTri G a b c S.toFinset =
        degEdge G a b S.toFinset + degEdge G a c S.toFinset + degEdge G b c S.toFinset := by
      unfold degTri degEdge; omega
    omega
  have hdP' : degTri G a b c P.toFinset ≤ 3 * (p - 1) := by
    unfold degTri
    have h1 := degSet_le_card_sub_one G ha
    have h2 := degSet_le_card_sub_one G hb
    have h3 := degSet_le_card_sub_one G hc
    omega
  have hdRest : degTri G a b c (H \ P.toFinset) ≤ 2 * (h - p) := by
    have hsum : degTri G a b c (H \ P.toFinset) = ∑ v ∈ H \ P.toFinset, degTri G a b c {v} := by
      unfold degTri degSet
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _; simp
    rw [hsum]
    calc ∑ v ∈ H \ P.toFinset, degTri G a b c {v}
        ≤ ∑ _v ∈ H \ P.toFinset, 2 := finset_sum_le_sum hno_w
      _ = 2 * (H \ P.toFinset).card := by simp [Nat.mul_comm]
      _ = 2 * (h - p) := by rw [Finset.card_sdiff_of_subset hP_sub, hP_card]
  have hda := hdeg a ((hmemH a).mp (hP_sub ha))
  have hdb := hdeg b ((hmemH b).mp (hP_sub hb))
  have hdc := hdeg c ((hmemH c).mp (hP_sub hc))
  have htot : degTri G a b c S.toFinset + degTri G a b c P.toFinset +
      degTri G a b c (H \ P.toFinset) = G.degree a + G.degree b + G.degree c := by
    have hca := degSet_compl_add G a S.toFinset
    have hcb := degSet_compl_add G b S.toFinset
    have hcc := degSet_compl_add G c S.toFinset
    change degSet G a S.toFinset + degSet G a H = G.degree a at hca
    change degSet G b S.toFinset + degSet G b H = G.degree b at hcb
    change degSet G c S.toFinset + degSet G c H = G.degree c at hcc
    have hsa := degSet_sdiff G a hP_sub
    have hsb := degSet_sdiff G b hP_sub
    have hsc := degSet_sdiff G c hP_sub
    unfold degTri; omega
  have hp_le_h : p ≤ h := by
    have := Finset.card_le_card hP_sub; omega
  omega

/-- Fan–Kierstead Lemma 10 Step 8 (`p = 4` case): `|H| = p`. -/
private lemma lemma10_h_eq_p_four {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {P : List V} {p : ℕ} (hp4 : p = 4)
    (hP_cp : CubePath G P) (hP_inH : ∀ v ∈ P, v ∈ S.toFinsetᶜ)
    (hP_len : P.length = p) (hs_ge : 2 * p + 2 ≤ S.length)
    (hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    (hP_bad : S.length + 2 ≤ degEdge G (P[0]'(by omega)) (P[1]'(by omega)) S.toFinset)
    (hP_max : ∀ L : List V, CubePath G L → (∀ v ∈ L, v ∈ S.toFinsetᶜ) → (h2 : 2 ≤ L.length) →
      S.length + 2 ≤ degEdge G (L[0]'(by omega)) (L[1]'(by omega)) S.toFinset → L.length ≤ p)
    (h25_clique : ∀ a ∈ P.toFinset, ∀ b ∈ P.toFinset, ∀ c ∈ P.toFinset,
      a ≠ b → b ≠ c → a ≠ c → degTri G a b c S.toFinset ≤ 2 * S.length - p + 2) :
    S.toFinsetᶜ.card = p := by
  subst hp4
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hP_sub : P.toFinset ⊆ H := fun v hv => hP_inH v (List.mem_toFinset.mp hv)
  have hP_card : P.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup hP_cp.1.1, hP_len]
  have hp_le_h : 4 ≤ h := by have := Finset.card_le_card hP_sub; omega
  let x₁ := P[0]'(by omega)
  let x₂ := P[1]'(by omega)
  have hx₁₂ : G.Adj x₁ x₂ := hP_cp.1.adj_dist1 (i := 0) (by omega)
  have hle2 : ∀ y ∈ H \ P.toFinset, degSet G y P.toFinset ≤ 2 := by
    intro y hy
    by_contra hgt
    have hx1P : x₁ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hx2P : x₂ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hrem_card : ((P.toFinset.erase x₁).erase x₂).card = 2 := by
      have hx2' : x₂ ∈ P.toFinset.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.ne', hx2P⟩
      rw [Finset.card_erase_of_mem hx2', Finset.card_erase_of_mem hx1P, hP_card]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hu_in : u ∈ (P.toFinset.erase x₁).erase x₂ := by rw [huv_eq]; simp
    have hv_in : v ∈ (P.toFinset.erase x₁).erase x₂ := by rw [huv_eq]; simp
    have huP : u ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_in)
    have hvP : v ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv_in)
    have hux1 : u ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu_in)).1
    have hux2 : u ≠ x₂ := (Finset.mem_erase.mp hu_in).1
    have hvx1 : v ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv_in)).1
    have hvx2 : v ≠ x₂ := (Finset.mem_erase.mp hv_in).1
    have hP_eq4 : P.toFinset = {x₁, x₂, u, v} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases h1 : z = x₁
        · exact Or.inl h1
        · by_cases h2 : z = x₂
          · exact Or.inr (Or.inl h2)
          · have : z ∈ (P.toFinset.erase x₁).erase x₂ :=
              Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hz⟩⟩
            rw [huv_eq] at this; simp at this
            rcases this with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    have hdeg4 : degSet G y P.toFinset =
        (if G.Adj y x₁ then 1 else 0) + (if G.Adj y x₂ then 1 else 0) +
        (if G.Adj y u then 1 else 0) + (if G.Adj y v then 1 else 0) := by
      rw [hP_eq4]
      have h1 : degSet G y {x₁, x₂, u, v} = degSet G y {x₁} + degSet G y {x₂, u, v} := by
        rw [← degSet_union_disjoint G y (by simp [hx₁₂.ne, hux1.symm, hvx1.symm])]; rfl
      have h2 : degSet G y {x₂, u, v} = degSet G y {x₂} + degSet G y {u, v} := by
        rw [← degSet_union_disjoint G y (by simp [hux2.symm, hvx2.symm])]; rfl
      have h3 : degSet G y {u, v} = degSet G y {u} + degSet G y {v} := by
        rw [← degSet_union_disjoint G y (by simp [huv])]; rfl
      rw [h1, h2, h3, degSet_singleton, degSet_singleton, degSet_singleton, degSet_singleton]
      omega
    by_cases hboth : G.Adj y x₁ ∧ G.Adj y x₂
    · have huv_adj : G.Adj y u ∨ G.Adj y v := by
        by_contra hc; push Not at hc
        simp [hc.1, hc.2] at hdeg4; split_ifs at hdeg4 <;> omega
      have hcase_uv : ∀ (a b : V), a ∈ P.toFinset → b ∈ P.toFinset →
          a ≠ x₁ → a ≠ x₂ → b ≠ x₁ → b ≠ x₂ → a ≠ b → G.Adj y b → False := by
        intro a b haP hbP hax1 hax2 hbx1 hbx2 hab hyb
        apply lemma10_contra_tri G hS hdeg hP_cp hP_inH hP_len (by omega) hs_ge hP_clique hP_max
          haP hx2P hbP hax2 hbx2.symm hab
        · exact lemma10_mk_cp_ext G (p := 4) hP_inH (by omega) hP_clique hy hboth.2.symm hyb.symm hboth.1.symm
            ⟨[a, x₂, b, x₁], rfl,
              by simp [hax2, hab, hax1, hbx2.symm, hx₁₂.ne', hbx1],
              fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;>
                exact List.mem_toFinset.mp ‹_›,
              ⟨by simp, rfl, rfl⟩, rfl, rfl, rfl⟩
        · exact lemma10_mk_cp_ext G (p := 4) hP_inH (by omega) hP_clique hy hyb.symm hboth.2.symm hboth.1.symm
            ⟨[a, b, x₂, x₁], rfl,
              by simp [hab, hax2, hax1, hbx2, hbx1, hx₁₂.ne'],
              fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;>
                exact List.mem_toFinset.mp ‹_›,
              ⟨by simp, rfl, rfl⟩, rfl, rfl, rfl⟩
        · intro w hw
          by_contra hgtw
          have h3 : degTri G a x₂ b {w} = 3 := by
            unfold degTri at hgtw ⊢; simp only [degSet_singleton] at hgtw ⊢
            split_ifs at hgtw ⊢ <;> omega
          unfold degTri at h3; simp only [degSet_singleton] at h3
          have haw : G.Adj a w := by by_contra hc; simp [hc] at h3; split_ifs at h3 <;> omega
          have hx2w : G.Adj x₂ w := by by_contra hc; simp [haw, hc] at h3; split_ifs at h3 <;> omega
          have hbw : G.Adj b w := by by_contra hc; simp [haw, hx2w, hc] at h3
          obtain ⟨Lw, hLw_cp, hLw_in, hLw_len, hLw_st⟩ :=
            lemma10_mk_cp_ext G (p := 4) hP_inH (by omega) hP_clique hw hx2w hbw haw
              ⟨[x₁, x₂, b, a], rfl,
                by simp [hx₁₂.ne, hbx1.symm, hax1.symm, hbx2.symm, hax2.symm, hab.symm],
                fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;>
                  exact List.mem_toFinset.mp ‹_›,
                ⟨by simp, rfl, rfl⟩, rfl, rfl, rfl⟩
          have := hP_max Lw hLw_cp hLw_in (by omega) (by rw [hLw_st.2.1, hLw_st.2.2]; exact hP_bad)
          omega
      rcases huv_adj with hyu | hyv
      · exact hcase_uv v u hvP huP hvx1 hvx2 hux1 hux2 huv.symm hyu
      · exact hcase_uv u v huP hvP hux1 hux2 hvx1 hvx2 huv hyv
    · have hyu : G.Adj y u := by
        by_contra hc; simp only [hc, ↓reduceIte] at hdeg4
        by_cases h1 : G.Adj y x₁
        · have h2 : ¬ G.Adj y x₂ := fun h => hboth ⟨h1, h⟩
          simp only [h1, h2, ↓reduceIte] at hdeg4; split_ifs at hdeg4 <;> omega
        · simp only [h1, ↓reduceIte] at hdeg4; split_ifs at hdeg4 <;> omega
      have hyv : G.Adj y v := by
        by_contra hc; simp only [hc, hyu, ↓reduceIte] at hdeg4
        by_cases h1 : G.Adj y x₁
        · have h2 : ¬ G.Adj y x₂ := fun h => hboth ⟨h1, h⟩
          simp only [h1, h2, ↓reduceIte] at hdeg4; omega
        · simp only [h1, ↓reduceIte] at hdeg4; split_ifs at hdeg4 <;> omega
      have hy12 : G.Adj y x₁ ∨ G.Adj y x₂ := by
        by_contra hc; push Not at hc; simp only [hc.1, hc.2, hyu, hyv, ↓reduceIte] at hdeg4; omega
      rcases hy12 with hy1 | hy2
      · obtain ⟨Ly, hLy_cp, hLy_in, hLy_len, hLy_st⟩ :=
          lemma10_mk_cp_ext G (p := 4) hP_inH (by omega) hP_clique hy hy1.symm hyu.symm hyv.symm
            ⟨[x₂, x₁, u, v], rfl,
              by simp [hx₁₂.ne', hux2.symm, hvx2.symm, hux1.symm, hvx1.symm, huv],
              fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;>
                exact List.mem_toFinset.mp ‹_›,
              ⟨by simp, rfl, rfl⟩, rfl, rfl, rfl⟩
        have hbad_rev : S.length + 2 ≤ degEdge G x₂ x₁ S.toFinset := by
          change S.length + 2 ≤ degEdge G x₁ x₂ S.toFinset at hP_bad
          unfold degEdge at hP_bad ⊢; omega
        have := hP_max Ly hLy_cp hLy_in (by omega) (by rw [hLy_st.2.1, hLy_st.2.2]; exact hbad_rev)
        omega
      · obtain ⟨Ly, hLy_cp, hLy_in, hLy_len, hLy_st⟩ :=
          lemma10_mk_cp_ext G (p := 4) hP_inH (by omega) hP_clique hy hy2.symm hyu.symm hyv.symm
            ⟨[x₁, x₂, u, v], rfl,
              by simp [hx₁₂.ne, hux1.symm, hvx1.symm, hux2.symm, hvx2.symm, huv],
              fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;>
                exact List.mem_toFinset.mp ‹_›,
              ⟨by simp, rfl, rfl⟩, rfl, rfl, rfl⟩
        have := hP_max Ly hLy_cp hLy_in (by omega) (by rw [hLy_st.2.1, hLy_st.2.2]; exact hP_bad)
        omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hmin⟩ :=
    exists_min_triple (P := P.toFinset) (by omega) (fun v => degSet G v (H \ P.toFinset))
  have hsum_comm := sum_degSet_comm G P.toFinset (H \ P.toFinset)
  have hsum_le : ∑ w ∈ H \ P.toFinset, degSet G w P.toFinset ≤ 2 * (h - 4) := by
    calc ∑ w ∈ H \ P.toFinset, degSet G w P.toFinset
        ≤ ∑ _w ∈ H \ P.toFinset, 2 := finset_sum_le_sum hle2
      _ = 2 * (H \ P.toFinset).card := by simp [Nat.mul_comm]
      _ = 2 * (h - 4) := by rw [Finset.card_sdiff_of_subset hP_sub, hP_card]
  have hdRest : 2 * degTri G a b c (H \ P.toFinset) ≤ 3 * (h - 4) := by
    rw [hP_card] at hmin
    unfold degTri; omega
  have hdS := h25_clique a ha b hb c hc hab hbc hac
  have hdP' : degTri G a b c P.toFinset ≤ 9 := by
    unfold degTri
    have h1 := degSet_le_card_sub_one G ha
    have h2 := degSet_le_card_sub_one G hb
    have h3 := degSet_le_card_sub_one G hc
    omega
  have hda := hdeg a ((hmemH a).mp (hP_sub ha))
  have hdb := hdeg b ((hmemH b).mp (hP_sub hb))
  have hdc := hdeg c ((hmemH c).mp (hP_sub hc))
  have htot : degTri G a b c S.toFinset + degTri G a b c P.toFinset +
      degTri G a b c (H \ P.toFinset) = G.degree a + G.degree b + G.degree c := by
    have hca := degSet_compl_add G a S.toFinset
    have hcb := degSet_compl_add G b S.toFinset
    have hcc := degSet_compl_add G c S.toFinset
    change degSet G a S.toFinset + degSet G a H = G.degree a at hca
    change degSet G b S.toFinset + degSet G b H = G.degree b at hcb
    change degSet G c S.toFinset + degSet G c H = G.degree c at hcc
    have hsa := degSet_sdiff G a hP_sub
    have hsb := degSet_sdiff G b hP_sub
    have hsc := degSet_sdiff G c hP_sub
    unfold degTri; omega
  change h = 4
  omega

/-- Fan–Kierstead Lemma 10 Step 8 (`p ≥ 5` case): `|H| = p`. -/
private lemma lemma10_h_eq_p_ge5 {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {P : List V} {p : ℕ} (hp5 : 5 ≤ p)
    (hP_cp : CubePath G P) (hP_inH : ∀ v ∈ P, v ∈ S.toFinsetᶜ)
    (hP_len : P.length = p) (hs_ge : 2 * p + 2 ≤ S.length)
    (hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    (hP_bad : S.length + 2 ≤ degEdge G (P[0]'(by omega)) (P[1]'(by omega)) S.toFinset)
    (hP_max : ∀ L : List V, CubePath G L → (∀ v ∈ L, v ∈ S.toFinsetᶜ) → (h2 : 2 ≤ L.length) →
      S.length + 2 ≤ degEdge G (L[0]'(by omega)) (L[1]'(by omega)) S.toFinset → L.length ≤ p)
    (h25_clique : ∀ a ∈ P.toFinset, ∀ b ∈ P.toFinset, ∀ c ∈ P.toFinset,
      a ≠ b → b ≠ c → a ≠ c → degTri G a b c S.toFinset ≤ 2 * S.length - p + 2) :
    S.toFinsetᶜ.card = p := by
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this; omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hP_sub : P.toFinset ⊆ H := fun v hv => hP_inH v (List.mem_toFinset.mp hv)
  have hP_card : P.toFinset.card = p := by rw [List.toFinset_card_of_nodup hP_cp.1.1, hP_len]
  have hp_le_h : p ≤ h := by have := Finset.card_le_card hP_sub; omega
  let x₁ := P[0]'(by omega)
  let x₂ := P[1]'(by omega)
  have hx₁₂ : G.Adj x₁ x₂ := hP_cp.1.adj_dist1 (i := 0) (by omega)
  have hdeg_non12 : ∀ y ∈ H \ P.toFinset, degSet G y ((P.toFinset.erase x₁).erase x₂) ≤ 2 :=
    fun _ hy => lemma10_deg_non12 G hP_cp hP_inH hP_len (by omega) hP_clique hP_bad hP_max hy
  have hle3 : ∀ y ∈ H \ P.toFinset, degSet G y P.toFinset ≤ 3 := by
    intro y hy
    by_contra hgt
    have hx1P : x₁ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hx2P : x₂ ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    let P' := (P.toFinset.erase x₁).erase x₂
    have hsplit : degSet G y P.toFinset =
        (if G.Adj y x₁ then 1 else 0) + (if G.Adj y x₂ then 1 else 0) + degSet G y P' := by
      have hsub12 : ({x₁, x₂} : Finset V) ⊆ P.toFinset := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have hP'_eq : P' = P.toFinset \ {x₁, x₂} := by
        ext z; simp only [P', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨h2, h1, hz⟩; exact ⟨hz, h1, h2⟩
        · rintro ⟨hz, h1, h2⟩; exact ⟨h2, h1, hz⟩
      have hs := degSet_sdiff G y hsub12
      rw [← hP'_eq] at hs
      have h12 : degSet G y {x₁, x₂} = (if G.Adj y x₁ then 1 else 0) + (if G.Adj y x₂ then 1 else 0) := by
        have : ({x₁, x₂} : Finset V) = {x₁} ∪ {x₂} := rfl
        rw [this, degSet_union_disjoint G y (by simp [hx₁₂.ne]),
          degSet_singleton, degSet_singleton]
      omega
    have hdP'_le2 : degSet G y P' ≤ 2 := hdeg_non12 y hy
    have hyx1 : G.Adj y x₁ := by
      by_contra hc; simp only [hc, ↓reduceIte] at hsplit
      by_cases h2 : G.Adj y x₂
      · simp only [h2, ↓reduceIte] at hsplit; omega
      · simp only [h2, ↓reduceIte] at hsplit; omega
    have hyx2 : G.Adj y x₂ := by
      by_contra hc; simp only [hyx1, hc, ↓reduceIte] at hsplit; omega
    have hdP'_eq2 : degSet G y P' = 2 := by simp only [hyx1, hyx2, ↓reduceIte] at hsplit; omega
    obtain ⟨x₃, x₄, hx34, hN_eq⟩ := Finset.card_eq_two.mp hdP'_eq2
    have hx3_mem : x₃ ∈ P'.filter (G.Adj y) := by rw [hN_eq]; simp
    have hx4_mem : x₄ ∈ P'.filter (G.Adj y) := by rw [hN_eq]; simp
    have hx3P' : x₃ ∈ P' := (Finset.mem_filter.mp hx3_mem).1
    have hx4P' : x₄ ∈ P' := (Finset.mem_filter.mp hx4_mem).1
    have hyx3 : G.Adj y x₃ := (Finset.mem_filter.mp hx3_mem).2
    have hyx4 : G.Adj y x₄ := (Finset.mem_filter.mp hx4_mem).2
    have hx3P : x₃ ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3P')
    have hx4P : x₄ ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4P')
    have hx3_1 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3P')).1
    have hx3_2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx3P').1
    have hx4_1 : x₄ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx4P')).1
    have hx4_2 : x₄ ≠ x₂ := (Finset.mem_erase.mp hx4P').1
    have hno_w_P' : ∀ a ∈ P', ∀ b ∈ P', ∀ c ∈ P', a ≠ b → b ≠ c → a ≠ c →
        ∀ w ∈ H \ P.toFinset, degTri G a b c {w} ≤ 2 := by
      intro a ha b hb c hc hab hbc hac w hw
      have hsub3 : ({a, b, c} : Finset V) ⊆ P' := by
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have h3le : degSet G w P' ≤ 2 := hdeg_non12 w hw
      have htri_le : degTri G a b c {w} ≤ degSet G w P' := by
        have h1 : degTri G a b c {w} = degSet G w {a, b, c} := by
          have hA : ({a, b, c} : Finset V) = {a} ∪ ({b} ∪ {c}) := rfl
          rw [hA, degSet_union_disjoint G w (by simp [hab, hac]),
            degSet_union_disjoint G w (by simp [hbc]),
            degSet_singleton, degSet_singleton, degSet_singleton]
          unfold degTri; simp only [degSet_singleton, G.adj_comm]; omega
        rw [h1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hsub3)
      omega
    by_cases hp_eq5 : p = 5
    · have hP'_card : P'.card = 3 := by
        have hx2' : x₂ ∈ P.toFinset.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.ne', hx2P⟩
        rw [Finset.card_erase_of_mem hx2', Finset.card_erase_of_mem hx1P, hP_card]; omega
      have hrem1 : ((P'.erase x₃).erase x₄).card = 1 := by
        have hx4' : x₄ ∈ P'.erase x₃ := Finset.mem_erase.mpr ⟨hx34.symm, hx4P'⟩
        rw [Finset.card_erase_of_mem hx4', Finset.card_erase_of_mem hx3P', hP'_card]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hrem1
      have ha_mem : a ∈ (P'.erase x₃).erase x₄ := by rw [ha_eq]; simp
      have haP' : a ∈ P' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_mem)
      have haP : a ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haP')
      have ha3 : a ≠ x₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_mem)).1
      have ha4 : a ≠ x₄ := (Finset.mem_erase.mp ha_mem).1
      have ha1 : a ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase haP')).1
      have ha2 : a ≠ x₂ := (Finset.mem_erase.mp haP').1
      apply lemma10_contra_tri G hS hdeg hP_cp hP_inH hP_len (by omega) hs_ge hP_clique hP_max
        haP hx4P hx3P ha4 hx34.symm ha3
      · exact lemma10_mk_cp_ext G hP_inH (by omega) hP_clique hy hyx3.symm hyx2.symm hyx1.symm
          ⟨[a, x₄, x₃, x₂, x₁], by simp [hp_eq5],
            by simp [ha4, ha3, ha2, ha1, hx34.symm, hx4_2, hx4_1, hx3_2, hx3_1, hx₁₂.ne'],
            fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
              exact List.mem_toFinset.mp ‹_›,
            ⟨by simp, rfl, rfl⟩, by simp [hp_eq5], by simp [hp_eq5], by simp [hp_eq5]⟩
      · exact lemma10_mk_cp_ext G hP_inH (by omega) hP_clique hy hyx4.symm hyx2.symm hyx1.symm
          ⟨[a, x₃, x₄, x₂, x₁], by simp [hp_eq5],
            by simp [ha3, ha4, ha2, ha1, hx34, hx3_2, hx3_1, hx4_2, hx4_1, hx₁₂.ne'],
            fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
              exact List.mem_toFinset.mp ‹_›,
            ⟨by simp, rfl, rfl⟩, by simp [hp_eq5], by simp [hp_eq5], by simp [hp_eq5]⟩
      · exact hno_w_P' a haP' x₄ hx4P' x₃ hx3P' ha4 hx34.symm ha3
    · have hp6 : 6 ≤ p := by omega
      have hP'_card : P'.card = p - 2 := by
        have hx2' : x₂ ∈ P.toFinset.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.ne', hx2P⟩
        rw [Finset.card_erase_of_mem hx2', Finset.card_erase_of_mem hx1P, hP_card]; omega
      have hQ_card : (P'.erase x₃).card = p - 3 := by
        rw [Finset.card_erase_of_mem hx3P', hP'_card]; omega
      obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (s := P'.erase x₃) (n := 3) (by omega)
      obtain ⟨a, b, c, hab, hac, hbc, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
      have haQ : a ∈ P'.erase x₃ := hS3_sub (by rw [hS3_eq]; simp)
      have hbQ : b ∈ P'.erase x₃ := hS3_sub (by rw [hS3_eq]; simp)
      have hcQ : c ∈ P'.erase x₃ := hS3_sub (by rw [hS3_eq]; simp)
      have haP' : a ∈ P' := Finset.mem_of_mem_erase haQ
      have hbP' : b ∈ P' := Finset.mem_of_mem_erase hbQ
      have hcP' : c ∈ P' := Finset.mem_of_mem_erase hcQ
      have haP : a ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haP')
      have hbP : b ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbP')
      have hcP : c ∈ P.toFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcP')
      let Rem := (((P'.erase x₃).erase a).erase b).erase c
      have hRem_len : Rem.toList.length = p - 6 := by
        rw [Finset.length_toList]
        have hc' : c ∈ ((P'.erase x₃).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hcQ⟩⟩
        have hb' : b ∈ (P'.erase x₃).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbQ⟩
        rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb',
          Finset.card_erase_of_mem haQ, hQ_card]; omega
      have hmk_order : ∀ (u v w : V), u ∈ P'.erase x₃ → v ∈ P'.erase x₃ → w ∈ P'.erase x₃ →
          u ≠ v → v ≠ w → u ≠ w → ({u, v, w} : Finset V) = {a, b, c} →
          ∃ (L : List V) (_hLlen : L.length = p), L.Nodup ∧ (∀ z ∈ L, z ∈ P) ∧
            StartsAt L u v ∧ L[p - 3]'(by omega) = x₃ ∧ L[p - 2]'(by omega) = x₂ ∧
            L[p - 1]'(by omega) = x₁ := by
        intro u v w hu hv hw huv hvw huw hset
        let L := u :: v :: w :: (Rem.toList ++ [x₃, x₂, x₁])
        have hu_ne : u ≠ x₃ ∧ u ≠ x₂ ∧ u ≠ x₁ :=
          ⟨(Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1,
           (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1⟩
        have hv_ne : v ≠ x₃ ∧ v ≠ x₂ ∧ v ≠ x₁ :=
          ⟨(Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1,
           (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).1⟩
        have hw_ne : w ≠ x₃ ∧ w ≠ x₂ ∧ w ≠ x₁ :=
          ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1,
           (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))).1⟩
        have hnotRem : ∀ z, z ∈ ({a, b, c} : Finset V) → z ∉ Rem := fun z hz hR => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Rem, Finset.mem_erase] at hR
          rcases hz with rfl | rfl | rfl
          · exact hR.2.2.1 rfl
          · exact hR.2.1 rfl
          · exact hR.1 rfl
        have hRem_nd : (Rem.toList ++ [x₃, x₂, x₁]).Nodup := by
          refine List.nodup_append.mpr ⟨Rem.nodup_toList, by simp [hx3_2, hx3_1, hx₁₂.ne'], ?_⟩
          intro z₁ hz1 z₂ hz2 heq
          subst heq
          rw [Finset.mem_toList] at hz1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
          have hzQ : z₁ ∈ P'.erase x₃ :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz1))
          rcases hz2 with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp hzQ).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzQ)).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzQ))).1 rfl
        have hL_nd : L.Nodup := by
          have hu_abc : u ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
          have hv_abc : v ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
          have hw_abc : w ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hRem_nd⟩⟩⟩
          · simp only [List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil,
              or_false, not_or]
            exact ⟨huv, huw, hnotRem u hu_abc, hu_ne.1, hu_ne.2.1, hu_ne.2.2⟩
          · simp only [List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil,
              or_false, not_or]
            exact ⟨hvw, hnotRem v hv_abc, hv_ne.1, hv_ne.2.1, hv_ne.2.2⟩
          · simp only [List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil,
              or_false, not_or]
            exact ⟨hnotRem w hw_abc, hw_ne.1, hw_ne.2.1, hw_ne.2.2⟩
        have hL_len : L.length = p := by
          simp only [L, List.length_cons, List.length_append, List.length_nil, hRem_len]; omega
        have hL_eq_app : L = (u :: v :: w :: Rem.toList) ++ [x₃, x₂, x₁] := by simp [L]
        have hpre_len : (u :: v :: w :: Rem.toList).length = p - 3 := by
          simp only [List.length_cons, hRem_len]; omega
        refine ⟨L, hL_len, hL_nd, ?_, ⟨by omega, rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro z hz
          simp only [L, List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl | rfl | hz | rfl | rfl | rfl
          · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
          · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
          · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
          · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase hz))))))
          · exact List.mem_toFinset.mp hx3P
          · exact List.mem_toFinset.mp hx2P
          · exact List.mem_toFinset.mp hx1P
        · simp only [hL_eq_app]; rw [List.getElem_append_right (by omega)]; simp [hpre_len]
        · simp only [hL_eq_app]; rw [List.getElem_append_right (by omega)]
          simp [hpre_len, show p - 2 - (p - 3) = 1 by omega]
        · simp only [hL_eq_app]; rw [List.getElem_append_right (by omega)]
          simp [hpre_len, show p - 1 - (p - 3) = 2 by omega]
      apply lemma10_contra_tri G hS hdeg hP_cp hP_inH hP_len (by omega) hs_ge hP_clique hP_max
        haP hbP hcP hab hbc hac
      · exact lemma10_mk_cp_ext G hP_inH (by omega) hP_clique hy hyx3.symm hyx2.symm hyx1.symm
          (hmk_order a b c haQ hbQ hcQ hab hbc hac rfl)
      · exact lemma10_mk_cp_ext G hP_inH (by omega) hP_clique hy hyx3.symm hyx2.symm hyx1.symm
          (hmk_order a c b haQ hcQ hbQ hac hbc.symm hab (by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp))
      · exact hno_w_P' a haP' b hbP' c hcP' hab hbc hac
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hmin⟩ :=
    exists_min_triple (P := P.toFinset) (by omega) (fun v => degSet G v (H \ P.toFinset))
  have hsum_comm := sum_degSet_comm G P.toFinset (H \ P.toFinset)
  have hsum_le : ∑ w ∈ H \ P.toFinset, degSet G w P.toFinset ≤ 3 * (h - p) := by
    calc ∑ w ∈ H \ P.toFinset, degSet G w P.toFinset
        ≤ ∑ _w ∈ H \ P.toFinset, 3 := finset_sum_le_sum hle3
      _ = 3 * (H \ P.toFinset).card := by simp [Nat.mul_comm]
      _ = 3 * (h - p) := by rw [Finset.card_sdiff_of_subset hP_sub, hP_card]
  have hdRest : 5 * degTri G a b c (H \ P.toFinset) ≤ 9 * (h - p) := by
    have hle5 : 5 * (degSet G a (H \ P.toFinset) + degSet G b (H \ P.toFinset) +
        degSet G c (H \ P.toFinset)) ≤ P.toFinset.card * (degSet G a (H \ P.toFinset) +
        degSet G b (H \ P.toFinset) + degSet G c (H \ P.toFinset)) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold degTri; omega
  have hdS := h25_clique a ha b hb c hc hab hbc hac
  have hdP' : degTri G a b c P.toFinset ≤ 3 * (p - 1) := by
    unfold degTri
    have h1 := degSet_le_card_sub_one G ha
    have h2 := degSet_le_card_sub_one G hb
    have h3 := degSet_le_card_sub_one G hc
    omega
  have hda := hdeg a ((hmemH a).mp (hP_sub ha))
  have hdb := hdeg b ((hmemH b).mp (hP_sub hb))
  have hdc := hdeg c ((hmemH c).mp (hP_sub hc))
  have htot : degTri G a b c S.toFinset + degTri G a b c P.toFinset +
      degTri G a b c (H \ P.toFinset) = G.degree a + G.degree b + G.degree c := by
    have hca := degSet_compl_add G a S.toFinset
    have hcb := degSet_compl_add G b S.toFinset
    have hcc := degSet_compl_add G c S.toFinset
    change degSet G a S.toFinset + degSet G a H = G.degree a at hca
    change degSet G b S.toFinset + degSet G b H = G.degree b at hcb
    change degSet G c S.toFinset + degSet G c H = G.degree c at hcc
    have hsa := degSet_sdiff G a hP_sub
    have hsb := degSet_sdiff G b hP_sub
    have hsc := degSet_sdiff G c hP_sub
    unfold degTri; omega
  change h = p
  omega

/-- **Fan–Kierstead Lemma 10:** Let `S` be an optimal square-path of `G` and `H = S.toFinsetᶜ`.
If every vertex `v ∈ H` has `3 * G.degree v + 1 ≥ 2 * |V|`, then every edge `xy` inside `H`
satisfies `degEdge G x y S.toFinset ≤ S.length + 1`. -/
theorem lemma10 {S : List V} (hS : IsOptimal G S)
    (hdeg : ∀ v, v ∉ S → 2 * Fintype.card V ≤ 3 * G.degree v + 1)
    {x₀ y₀ : V} (hx₀ : x₀ ∉ S) (hy₀ : y₀ ∉ S) (hxy₀ : G.Adj x₀ y₀) :
    degEdge G x₀ y₀ S.toFinset ≤ S.length + 1 := by
  by_contra hcontra
  let n := Fintype.card V
  let s := S.length
  let H : Finset V := S.toFinsetᶜ
  let h := H.card
  have hs_def : S.length = s := rfl
  have hn_def : Fintype.card V = n := rfl
  have hh_def : H.card = h := rfl
  have hS_card : S.toFinset.card = s := List.toFinset_card_of_nodup hS.1.1
  have hn_eq : s + h = n := by
    have := Finset.card_add_card_compl S.toFinset
    change S.toFinset.card + h = n at this
    omega
  have hmemH : ∀ v, v ∈ H ↔ v ∉ S := fun v => by simp [H]
  have hs_ge2 : 2 ≤ s := by
    by_cases hs0 : s = 0
    · have : S = [] := List.eq_nil_of_length_eq_zero hs0
      subst this; simp [degEdge, degSet] at hcontra
    · by_cases hs1 : s = 1
      · have hle : degEdge G x₀ y₀ S.toFinset ≤ 2 * s := by
          unfold degEdge
          have h1 := (degSet_le_card G x₀ S.toFinset).trans (le_of_eq hS_card)
          have h2 := (degSet_le_card G y₀ S.toFinset).trans (le_of_eq hS_card)
          omega
        omega
      · omega
  -- Helper: any edge xy in H starts a cube-path of length ≥ 3 in H
  have hedge_len3 : ∀ {a b : V}, a ∈ H → b ∈ H → G.Adj a b →
      ∃ c ∈ H, G.Adj a c ∧ G.Adj b c := by
    intro a b ha hb hab
    have ha' : a ∉ S := (hmemH a).mp ha
    have hb' : b ∉ S := (hmemH b).mp hb
    have h4a := lemma4 G hS ha' (by omega)
    have h4b := lemma4 G hS hb' (by omega)
    have hda := hdeg a ha'
    have hdb := hdeg b hb'
    have hda_c := degSet_compl_add G a S.toFinset
    have hdb_c := degSet_compl_add G b S.toFinset
    have hcomm := degEdge_le_add_commonNbrs G a b H
    have hpos : 0 < (commonNbrs G a b H).card := by
      change 3 * degSet G a S.toFinset + 1 ≤ 2 * s at h4a
      change 3 * degSet G b S.toFinset + 1 ≤ 2 * s at h4b
      change degSet G a S.toFinset + degSet G a H = G.degree a at hda_c
      change degSet G b S.toFinset + degSet G b H = G.degree b at hdb_c
      unfold degEdge at hcomm
      have hHge2 : 2 ≤ h := by
        have hsub : ({a, b} : Finset V) ⊆ H := by
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab.ne] at this; exact this
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    simp only [commonNbrs, Finset.mem_filter] at hc
    exact ⟨c, hc.1, hc.2.1, hc.2.2⟩
  -- Define bad edges B and pick a cube-path P in H starting at a bad edge of MAXIMUM length p!
  let IsBad : V → V → Prop := fun a b =>
    a ∈ H ∧ b ∈ H ∧ G.Adj a b ∧ s + 2 ≤ degEdge G a b S.toFinset
  let ValidCP : List V → Prop := fun L =>
    CubePath G L ∧ (∀ v ∈ L, v ∈ H) ∧ 2 ≤ L.length ∧
      ∃ h2 : 2 ≤ L.length, IsBad (L[0]'(by omega)) (L[1]'(by omega))
  have hex_valid : ∃ k, ∃ L, ValidCP L ∧ L.length = k := by
    have hbad0 : s + 2 ≤ degEdge G x₀ y₀ S.toFinset := by
      change ¬ degEdge G x₀ y₀ S.toFinset ≤ s + 1 at hcontra; omega
    refine ⟨2, [x₀, y₀], ⟨⟨SquarePath.pair hxy₀, fun _ h => absurd h (by simp)⟩, ?_,
      by simp, by simp, (hmemH x₀).mpr hx₀, (hmemH y₀).mpr hy₀, hxy₀, hbad0⟩, rfl⟩
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact (hmemH _).mpr hx₀
    · exact (hmemH _).mpr hy₀
  have hvalid_le_h : ∀ L, ValidCP L → L.length ≤ h := by
    intro L hL
    have hsub : L.toFinset ⊆ H := fun v hv => hL.2.1 v (List.mem_toFinset.mp hv)
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.1.1.1).symm
      _ ≤ H.card := Finset.card_le_card hsub
  classical
  let lens := (Finset.range (h + 1)).filter (fun k => ∃ L, ValidCP L ∧ L.length = k)
  have hlens_ne : lens.Nonempty := by
    rcases hex_valid with ⟨k, L, hL, rfl⟩
    exact ⟨L.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvalid_le_h L hL)), L, hL, rfl⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ := lens.exists_max_image id hlens_ne
  rcases (Finset.mem_filter.mp hp_mem).2 with ⟨P, hP_valid, hP_len⟩
  have hP_max : ∀ L, ValidCP L → L.length ≤ p := fun L hL =>
    hp_max L.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvalid_le_h L hL)), L, hL, rfl⟩)
  rcases hP_valid with ⟨hP_cp, hP_inH, hP_ge2, _, hP_bad⟩
  let x₁ := P[0]'(by omega)
  let x₂ := P[1]'(by omega)
  have hx₁H : x₁ ∈ H := hP_bad.1
  have hx₂H : x₂ ∈ H := hP_bad.2.1
  have hx₁₂ : G.Adj x₁ x₂ := hP_bad.2.2.1
  have hbad_deg : s + 2 ≤ degEdge G x₁ x₂ S.toFinset := hP_bad.2.2.2
  have hp_ge3 : 3 ≤ p := by
    obtain ⟨c, hcH, hac, hbc⟩ := hedge_len3 hx₁H hx₂H hx₁₂
    have hc_ne1 : c ≠ x₁ := hac.ne'
    have hc_ne2 : c ≠ x₂ := hbc.ne'
    let L3 := [x₁, x₂, c]
    have hL3_cp : CubePath G L3 := by
      refine ⟨⟨by simp [L3, hx₁₂.ne, hc_ne1.symm, hc_ne2.symm], ?_, ?_⟩,
        fun _ h => absurd h (by simp [L3])⟩
      · intro i hi; have : i = 0 ∨ i = 1 := by simp [L3] at hi; omega
        rcases this with rfl | rfl <;> simpa [L3] using ‹_›
      · intro i hi; have : i = 0 := by simp [L3] at hi; omega
        subst this; simpa [L3] using hac
    have hL3_valid : ValidCP L3 := ⟨hL3_cp, fun v hv => by
      simp [L3] at hv; rcases hv with rfl | rfl | rfl <;> assumption,
      by simp [L3], by simp [L3], hP_bad⟩
    exact hP_max L3 hL3_valid
  have hp_le_h : p ≤ h := hP_len ▸ hvalid_le_h P ⟨hP_cp, hP_inH, hP_ge2, hP_ge2, hP_bad⟩
  -- Step 3: Prove s ≥ 2p + 2 using Lemma 7 + Lemma 8!
  have hs_ge : 2 * p + 2 ≤ s := by
    by_contra hlt
    have h7 := lemma7_start_full G hP_cp (by omega)
    rcases h7.1 with ⟨Q1, hQ1_sp, hQ1_st, hQ1_len, hQ1_mem⟩
    rcases h7.2.1 with ⟨Q2, hQ2_sp, hQ2_st, hQ2_len, hQ2_mem⟩
    have hQ1_disj : Q1.Disjoint S := fun v hv1 hvS =>
      (hmemH v).mp (hP_inH v ((hQ1_mem v).mp hv1)) hvS
    have hQ2_disj : Q2.Disjoint S := fun v hv1 hvS =>
      (hmemH v).mp (hP_inH v ((hQ2_mem v).mp hv1)) hvS
    -- Helper: if A ⊆ S is a SquarePath with 2 * |A| ≥ s + 2, A ++ [x₁, x₂] cannot be a SquarePath
    -- because A ++ Q1 would be a SquarePath of length |A| + p > s!
    have hno_attach : ∀ (A : List V), (∀ v ∈ A, v ∈ S) → s + 2 ≤ 2 * A.length →
        ¬ SquarePath G (A ++ [x₁, x₂]) ∧ ¬ SquarePath G (A ++ [x₂, x₁]) := by
      intro A hAS hA_long
      have hA_ge2 : 2 ≤ A.length := by omega
      constructor
      · intro hAxy
        have hA_sp : SquarePath G A := by
          have := hAxy.seg 0 A.length; simpa [seg] using this
        have hsp : SquarePath G (A ++ Q1) := by
          apply SquarePath.append hA_sp hQ1_sp
          · intro v hvA hvQ; exact hQ1_disj hvQ (hAS v hvA)
          · intro _ _
            have h1 := hAxy.adj_dist1 (i := A.length - 1) (by simp)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
            simpa [show A.length - 1 + 1 - A.length = 0 by omega, hQ1_st.2.1] using h1
          · intro _ _
            have h2 := hAxy.adj_dist2 (i := A.length - 2) (by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
            simpa [show A.length - 2 + 2 - A.length = 0 by omega, hQ1_st.2.1] using h2
          · intro _ _
            have h2 := hAxy.adj_dist2 (i := A.length - 1) (by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
            simpa [show A.length - 1 + 2 - A.length = 1 by omega, hQ1_st.2.2] using h2
        have hle := (hS.2 _ hsp).length_le
        rw [List.length_append, hQ1_len, hP_len] at hle
        omega
      · intro hAyx
        have hA_sp : SquarePath G A := by
          have := hAyx.seg 0 A.length; simpa [seg] using this
        have hsp : SquarePath G (A ++ Q2) := by
          apply SquarePath.append hA_sp hQ2_sp
          · intro v hvA hvQ; exact hQ2_disj hvQ (hAS v hvA)
          · intro _ _
            have h1 := hAyx.adj_dist1 (i := A.length - 1) (by simp)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
            simpa [show A.length - 1 + 1 - A.length = 0 by omega, hQ2_st.2.1] using h1
          · intro _ _
            have h2 := hAyx.adj_dist2 (i := A.length - 2) (by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
            simpa [show A.length - 2 + 2 - A.length = 0 by omega, hQ2_st.2.1] using h2
          · intro _ _
            have h2 := hAyx.adj_dist2 (i := A.length - 1) (by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h2
            simpa [show A.length - 1 + 2 - A.length = 1 by omega, hQ2_st.2.2] using h2
        have hle := (hS.2 _ hsp).length_le
        rw [List.length_append, hQ2_len, hP_len] at hle
        omega
    have h8 := (lemma8 G hS.1 ((hmemH x₁).mp hx₁H) ((hmemH x₂).mp hx₂H) hx₁₂
      (fun k hk h2k => hno_attach (S.take k) (fun _ hv => List.mem_of_mem_take hv) (by simp; omega))
      (fun i hi h2i => hno_attach (S.drop i).reverse
        (fun _ hv => List.mem_of_mem_drop (List.mem_reverse.mp hv)) (by simp; omega))).1
    omega
  -- Helper: any cube-path P' in H of length p has Lemma 9 bounds on its last 3 vertices,
  -- and Claim (2.5): degTri G a b c S.toFinset ≤ 2 * s - p + 2!
  have h25 : ∀ (P' : List V), CubePath G P' → (∀ v ∈ P', v ∈ H) → ∀ (hP'_len : P'.length = p),
      degTri G (P'[p - 3]'(by omega)) (P'[p - 2]'(by omega)) (P'[p - 1]'(by omega)) S.toFinset
        ≤ 2 * s - p + 2 :=
    fun P' hcp hin hlen => lemma10_h25 G hS hdeg hp_ge3 hs_ge P' hcp hin hlen
  -- Step 5: Equality (2.8) for ANY maximal cube-path P' in H of length p starting at a bad edge!
  have h28 : ∀ (P' : List V), ValidCP P' → ∀ (hP'_len : P'.length = p),
      degTri G (P'[p - 3]'(by omega)) (P'[p - 2]'(by omega)) (P'[p - 1]'(by omega)) S.toFinset = 2 * s - p + 2 ∧
      degTri G (P'[p - 3]'(by omega)) (P'[p - 2]'(by omega)) (P'[p - 1]'(by omega)) P'.toFinset = 3 * (p - 1) ∧
      degTri G (P'[p - 3]'(by omega)) (P'[p - 2]'(by omega)) (P'[p - 1]'(by omega)) (H \ P'.toFinset) = 2 * (h - p) ∧
      n % 3 = 2 := by
    intro P' hP'_v hP'_len
    rcases hP'_v with ⟨hP'_cp, hP'_inH, hP'_ge2, _, hP'_bad⟩
    let a := P'[p - 3]'(by omega)
    let b := P'[p - 2]'(by omega)
    let c := P'[p - 1]'(by omega)
    have hP'_sub : P'.toFinset ⊆ H := fun v hv => hP'_inH v (List.mem_toFinset.mp hv)
    have hP'_card : P'.toFinset.card = p := by
      rw [List.toFinset_card_of_nodup hP'_cp.1.1, hP'_len]
    have ha_in : a ∈ P'.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hb_in : b ∈ P'.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hc_in : c ∈ P'.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hdS : degTri G a b c S.toFinset ≤ 2 * s - p + 2 := h25 P' hP'_cp hP'_inH hP'_len
    have hdP' : degTri G a b c P'.toFinset ≤ 3 * (p - 1) := by
      unfold degTri
      have h1 := degSet_le_card_sub_one G ha_in
      have h2 := degSet_le_card_sub_one G hb_in
      have h3 := degSet_le_card_sub_one G hc_in
      omega
    have hno_ext : ∀ v ∈ H \ P'.toFinset, degTri G a b c {v} ≤ 2 := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      by_contra hgt
      have h3 : degTri G a b c {v} = 3 := by
        unfold degTri at hgt ⊢; simp only [degSet_singleton] at hgt ⊢; split_ifs at hgt ⊢ <;> omega
      unfold degTri at h3; simp only [degSet_singleton] at h3
      have hav : G.Adj a v := by by_contra hc; simp [hc] at h3; split_ifs at h3 <;> omega
      have hbv : G.Adj b v := by by_contra hc; simp [hav, hc] at h3; split_ifs at h3 <;> omega
      have hcv : G.Adj c v := by by_contra hc; simp [hav, hbv, hc] at h3
      have hvnot : v ∉ P' := fun hm => hv.2 (List.mem_toFinset.mpr hm)
      have hsp_ext : SquarePath G (P' ++ [v]) := by
        apply SquarePath.concat hP'_cp.1 hvnot
        · intro _; simpa [c, hP'_len] using hcv
        · intro _; simpa [b, hP'_len] using hbv
      have hcp_ext : CubePath G (P' ++ [v]) := by
        refine ⟨hsp_ext, ?_⟩
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 3 < P'.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hP'_cp.2 i hlt
        · have hi_eq : i = p - 3 := by omega
          subst hi_eq
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa [a, show p - 3 + 3 - P'.length = 0 by omega] using hav
      have hval_ext : ValidCP (P' ++ [v]) := by
        refine ⟨hcp_ext, ?_, by simp; omega, by simp; omega, ?_⟩
        · intro u hu; simp at hu; rcases hu with hu | rfl
          · exact hP'_inH u hu
          · exact hv.1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hP'_bad
      have := hP_max (P' ++ [v]) hval_ext
      simp [hP'_len] at this
    have hdRest : degTri G a b c (H \ P'.toFinset) ≤ 2 * (h - p) := by
      have hsum : degTri G a b c (H \ P'.toFinset) = ∑ v ∈ H \ P'.toFinset, degTri G a b c {v} := by
        unfold degTri degSet
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _; simp
      rw [hsum]
      calc ∑ v ∈ H \ P'.toFinset, degTri G a b c {v}
          ≤ ∑ _v ∈ H \ P'.toFinset, 2 := finset_sum_le_sum hno_ext
        _ = 2 * (H \ P'.toFinset).card := by simp [Nat.mul_comm]
        _ = 2 * (h - p) := by rw [Finset.card_sdiff_of_subset hP'_sub, hP'_card]
    have hda := hdeg a ((hmemH a).mp (hP'_inH a (List.getElem_mem _)))
    have hdb := hdeg b ((hmemH b).mp (hP'_inH b (List.getElem_mem _)))
    have hdc := hdeg c ((hmemH c).mp (hP'_inH c (List.getElem_mem _)))
    have htot : degTri G a b c S.toFinset + degTri G a b c P'.toFinset +
        degTri G a b c (H \ P'.toFinset) = G.degree a + G.degree b + G.degree c := by
      have hca := degSet_compl_add G a S.toFinset
      have hcb := degSet_compl_add G b S.toFinset
      have hcc := degSet_compl_add G c S.toFinset
      change degSet G a S.toFinset + degSet G a H = G.degree a at hca
      change degSet G b S.toFinset + degSet G b H = G.degree b at hcb
      change degSet G c S.toFinset + degSet G c H = G.degree c at hcc
      have hsa := degSet_sdiff G a hP'_sub
      have hsb := degSet_sdiff G b hP'_sub
      have hsc := degSet_sdiff G c hP'_sub
      unfold degTri; change _ at hsa hsb hsc; omega
    change degTri G a b c S.toFinset = 2 * s - p + 2 ∧
      degTri G a b c P'.toFinset = 3 * (p - 1) ∧
      degTri G a b c (H \ P'.toFinset) = 2 * (h - p) ∧
      n % 3 = 2
    refine ⟨by omega, by omega, by omega, ?_⟩
    -- Since 3*(d(a)+d(b)+d(c)) = 6n - 3 and each 3*d(v) ≥ 2n - 1, we must have 3 ∣ (2n - 1), i.e., n % 3 = 2!
    have h3a : 3 * G.degree a = 2 * n - 1 := by omega
    omega
  -- Apply h28 to P!
  have hP_28 := h28 P ⟨hP_cp, hP_inH, hP_ge2, hP_ge2, hP_bad⟩ hP_len
  have hn_mod3 : n % 3 = 2 := hP_28.2.2.2
  -- Step 6: Prove p ≥ 4 using Lemma 6!
  have hp_ge4 : 4 ≤ p := by
    by_contra hlt4
    have hp3 : p = 3 := by omega
    let a := P[0]'(by omega)
    let b := P[1]'(by omega)
    let c := P[2]'(by omega)
    have h6 := lemma6 G hS ((hmemH a).mp (hP_inH a (List.getElem_mem _)))
      ((hmemH b).mp (hP_inH b (List.getElem_mem _)))
      ((hmemH c).mp (hP_inH c (List.getElem_mem _)))
      (hP_cp.1.adj_dist1 (i := 0) (by omega))
      (hP_cp.1.adj_dist1 (i := 1) (by omega))
      (hP_cp.1.adj_dist2 (i := 0) (by omega))
    have hda := hdeg a ((hmemH a).mp (hP_inH a (List.getElem_mem _)))
    have hdb := hdeg b ((hmemH b).mp (hP_inH b (List.getElem_mem _)))
    have hdc := hdeg c ((hmemH c).mp (hP_inH c (List.getElem_mem _)))
    have hP_sub : P.toFinset ⊆ H := fun v hv => hP_inH v (List.mem_toFinset.mp hv)
    have hP_card : P.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hP_cp.1.1]; omega
    have htot : degTri G a b c S.toFinset + degTri G a b c P.toFinset +
        degTri G a b c (H \ P.toFinset) = G.degree a + G.degree b + G.degree c := by
      have hca := degSet_compl_add G a S.toFinset
      have hcb := degSet_compl_add G b S.toFinset
      have hcc := degSet_compl_add G c S.toFinset
      change degSet G a S.toFinset + degSet G a H = G.degree a at hca
      change degSet G b S.toFinset + degSet G b H = G.degree b at hcb
      change degSet G c S.toFinset + degSet G c H = G.degree c at hcc
      have hsa := degSet_sdiff G a hP_sub
      have hsb := degSet_sdiff G b hP_sub
      have hsc := degSet_sdiff G c hP_sub
      unfold degTri; omega
    have hdP : degTri G a b c P.toFinset ≤ 6 := by
      unfold degTri
      have haP : a ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hbP : b ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hcP : c ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have h1 := degSet_le_card_sub_one G haP
      have h2 := degSet_le_card_sub_one G hbP
      have h3 := degSet_le_card_sub_one G hcP
      omega
    -- By h28 on P, degTri G a b c (H \ P.toFinset) = 2 * (h - 3)
    have hdRest : degTri G a b c (H \ P.toFinset) = 2 * (h - 3) := by
      simpa [a, b, c, hp3] using hP_28.2.2.1
    omega
  -- Step 7: Show P induces a complete graph K_p!
  have hP_card : P.toFinset.card = p := by rw [List.toFinset_card_of_nodup hP_cp.1.1, hP_len]
  have huniv_of_deg : ∀ v ∈ P, degSet G v P.toFinset = p - 1 →
      ∀ u ∈ P, u ≠ v → G.Adj v u := by
    intro v hv hdv u hu huv
    have hsub : P.toFinset.filter (G.Adj v) ⊆ P.toFinset.erase v := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
      exact ⟨hw.2.ne', hw.1⟩
    have heq : P.toFinset.filter (G.Adj v) = P.toFinset.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv), hP_card]; exact hdv.ge)
    have hu_mem : u ∈ P.toFinset.erase v := Finset.mem_erase.mpr ⟨huv, List.mem_toFinset.mpr hu⟩
    rw [← heq] at hu_mem
    exact (Finset.mem_filter.mp hu_mem).2
  have hT_univ : ∀ k (hk : p - 3 ≤ k) (hk' : k < p),
      ∀ u ∈ P, u ≠ P[k]'(by omega) → G.Adj (P[k]'(by omega)) u := by
    have h3eq := hP_28.2.1
    have h1 := degSet_le_card_sub_one G (List.mem_toFinset.mpr (List.getElem_mem (l := P) (n := p - 3) (by omega)))
    have h2 := degSet_le_card_sub_one G (List.mem_toFinset.mpr (List.getElem_mem (l := P) (n := p - 2) (by omega)))
    have h3 := degSet_le_card_sub_one G (List.mem_toFinset.mpr (List.getElem_mem (l := P) (n := p - 1) (by omega)))
    unfold degTri at h3eq
    intro k hk hk'
    have hcases : k = p - 3 ∨ k = p - 2 ∨ k = p - 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact huniv_of_deg _ (List.getElem_mem _) (by omega)
    · exact huniv_of_deg _ (List.getElem_mem _) (by omega)
    · exact huniv_of_deg _ (List.getElem_mem _) (by omega)
  have hall_univ : ∀ k (hk1 : 2 ≤ k) (hk2 : k < p),
      ∀ u ∈ P, u ≠ P[k]'(by omega) → G.Adj (P[k]'(by omega)) u := by
    intro k hk1 hk2
    by_cases hbig : p - 3 ≤ k
    · exact hT_univ k hbig hk2
    · -- Flip tail: P' = P.take k ++ (P.drop k).reverse is a length-p cube-path ending at P[k]!
      let P' := P.take k ++ (P.drop k).reverse
      have hP'_len : P'.length = p := by simp [P']; omega
      have hP'_mem : ∀ v, v ∈ P' ↔ v ∈ P := by
        intro v
        simp only [P', List.mem_append, List.mem_reverse]
        constructor
        · rintro (h | h)
          · exact List.mem_of_mem_take h
          · exact List.mem_of_mem_drop h
        · intro hv
          have hsp : P = P.take k ++ P.drop k := (List.take_append_drop k P).symm
          rw [hsp, List.mem_append] at hv
          exact hv
      have hP'_nd : P'.Nodup := by
        have hdisj : ∀ a ∈ P.take k, ∀ b ∈ (P.drop k).reverse, a ≠ b := by
          intro a ha b hb
          have hb' := List.mem_reverse.mp hb
          have hnd_sp := (List.nodup_append.mp ((List.take_append_drop k P).symm ▸ hP_cp.1.1)).2.2
          exact hnd_sp a ha b hb'
        exact List.nodup_append.mpr ⟨hP_cp.1.1.take, List.nodup_reverse.mpr hP_cp.1.1.drop, hdisj⟩
      have hP'_get_lt : ∀ i (hi : i < k), P'[i]'(by omega) = P[i]'(by omega) := by
        intro i hi
        simp only [P']
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      have hP'_get_ge : ∀ i (hi1 : k ≤ i) (hi2 : i < p),
          P'[i]'(by omega) = P[p - 1 - (i - k)]'(by omega) := by
        intro i hi1 hi2
        simp only [P']
        rw [List.getElem_append_right (by simp; omega), List.getElem_reverse]
        simp only [List.length_take, List.length_drop, List.getElem_drop]
        congr 1; omega
      have hP'_adj : ∀ d, 1 ≤ d → d ≤ 3 → ∀ i (hi : i + d < p),
          G.Adj (P'[i]'(by omega)) (P'[i + d]'(by omega)) := by
        intro d hd1 hd3 i hi
        by_cases h1 : i + d < k
        · rw [hP'_get_lt i (by omega), hP'_get_lt (i + d) h1]
          exact hP_cp.adj_of_dist_le_three (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases h2 : k ≤ i
          · rw [hP'_get_ge i h2 (by omega), hP'_get_ge (i + d) (by omega) hi]
            exact hP_cp.adj_of_dist_le_three (by omega) (by omega) (by omega) (by omega) (by omega)
          · -- Crosses boundary: i < k ≤ i + d, so (i + d) - k < d ≤ 3,
            -- hence p - 1 - (i + d - k) ∈ {p - 3, p - 2, p - 1} -> UNIVERSAL in P!
            rw [hP'_get_lt i (by omega), hP'_get_ge (i + d) (by omega) hi]
            have hne : P[i]'(by omega) ≠ P[p - 1 - (i + d - k)]'(by omega) := by
              intro heq
              have hnd := List.nodup_iff_injective_getElem.mp hP_cp.1.1
              have := hnd (a₁ := ⟨i, by omega⟩) (a₂ := ⟨p - 1 - (i + d - k), by omega⟩) heq
              simp at this; omega
            exact (hT_univ (p - 1 - (i + d - k)) (by omega) (by omega) _ (List.getElem_mem _) hne).symm
      have hP'_cp : CubePath G P' :=
        ⟨⟨hP'_nd, fun i hi => hP'_adj 1 (by omega) (by omega) i (by omega),
          fun i hi => hP'_adj 2 (by omega) (by omega) i (by omega)⟩,
          fun i hi => hP'_adj 3 (by omega) (by omega) i (by omega)⟩
      have hP'_valid : ValidCP P' := by
        refine ⟨hP'_cp, fun v hv => hP_inH v ((hP'_mem v).mp hv), by omega, by omega, ?_⟩
        rw [hP'_get_lt 0 (by omega), hP'_get_lt 1 (by omega)]
        exact hP_bad
      have h28' := h28 P' hP'_valid hP'_len
      have hfinset_eq : P'.toFinset = P.toFinset := by ext v; simp [hP'_mem]
      have hlast : P'[p - 1]'(by omega) = P[k]'(by omega) := by
        rw [hP'_get_ge (p - 1) (by omega) (by omega)]; congr 1; omega
      have h3eq := h28'.2.1
      rw [hfinset_eq, hlast] at h3eq
      have h1 := degSet_le_card_sub_one G (List.mem_toFinset.mpr
        ((hP'_mem _).mp (List.getElem_mem (l := P') (n := p - 3) (by omega))))
      have h2 := degSet_le_card_sub_one G (List.mem_toFinset.mpr
        ((hP'_mem _).mp (List.getElem_mem (l := P') (n := p - 2) (by omega))))
      have h3 := degSet_le_card_sub_one G (List.mem_toFinset.mpr (List.getElem_mem (l := P) (n := k) (by omega)))
      unfold degTri at h3eq
      exact huniv_of_deg _ (List.getElem_mem _) (by omega)
  have hP_clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    by_cases hi2 : 2 ≤ i
    · exact hall_univ i hi2 (by omega) _ (List.getElem_mem _) huv.symm
    · by_cases hj2 : 2 ≤ j
      · exact (hall_univ j hj2 (by omega) _ (List.getElem_mem _) huv).symm
      · have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          have hij : i ≠ j := fun h => huv (by subst h; rfl)
          omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx₁₂
        · exact hx₁₂.symm
  -- Helper: any triple (a, b, c) of distinct vertices in P satisfies h25 (since P is a clique!)
  have h25_clique : ∀ a ∈ P.toFinset, ∀ b ∈ P.toFinset, ∀ c ∈ P.toFinset,
      a ≠ b → b ≠ c → a ≠ c → degTri G a b c S.toFinset ≤ 2 * s - p + 2 := by
    intro a ha b hb c hc hab hbc hac
    let Rest := ((P.toFinset.erase a).erase b).erase c
    let P' := Rest.toList ++ [a, b, c]
    have hRest_nd : Rest.toList.Nodup := Rest.nodup_toList
    have hP'_nd : P'.Nodup := by
      refine List.nodup_append.mpr ⟨hRest_nd, by simp [hab, hbc, hac], ?_⟩
      intro u hu1 v hv2 heq
      subst heq
      rw [Finset.mem_toList] at hu1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      simp only [Rest, Finset.mem_erase] at hu1
      rcases hv2 with rfl | rfl | rfl
      · exact hu1.2.2.1 rfl
      · exact hu1.2.1 rfl
      · exact hu1.1 rfl
    have hP'_subP : ∀ v ∈ P', v ∈ P := by
      intro v hv
      simp only [P', List.mem_append, Finset.mem_toList, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h | rfl | rfl | rfl
      · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      · exact List.mem_toFinset.mp ha
      · exact List.mem_toFinset.mp hb
      · exact List.mem_toFinset.mp hc
    have hRest_len : Rest.toList.length = p - 3 := by
      rw [Finset.length_toList]
      have hc' : c ∈ (P.toFinset.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
      have hb' : b ∈ P.toFinset.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb',
        Finset.card_erase_of_mem ha, hP_card]; omega
    have hP'_len : P'.length = p := by simp [P', hRest_len]; omega
    have hP'_cp : CubePath G P' := CubePath.of_clique hP'_nd
      (fun u hu v hv huv => hP_clique u (hP'_subP u hu) v (hP'_subP v hv) huv)
    have hres := h25 P' hP'_cp (fun v hv => hP_inH v (hP'_subP v hv)) hP'_len
    have ha' : P'[p - 3]'(by omega) = a := by
      simp only [P']; rw [List.getElem_append_right (by omega)]
      simp [hRest_len]
    have hb' : P'[p - 2]'(by omega) = b := by
      simp only [P']; rw [List.getElem_append_right (by omega)]
      simp [hRest_len, show p - 2 - (p - 3) = 1 by omega]
    have hc' : P'[p - 1]'(by omega) = c := by
      simp only [P']; rw [List.getElem_append_right (by omega)]
      simp [hRest_len, show p - 1 - (p - 3) = 2 by omega]
    rwa [ha', hb', hc'] at hres
  -- Step 8: Prove (2.9): h = p (i.e. H = P.toFinset)!
  have hP_sub : P.toFinset ⊆ H := fun v hv => hP_inH v (List.mem_toFinset.mp hv)
  have hP_max_clean : ∀ L : List V, CubePath G L → (∀ v ∈ L, v ∈ S.toFinsetᶜ) → (h2 : 2 ≤ L.length) →
      S.length + 2 ≤ degEdge G (L[0]'(by omega)) (L[1]'(by omega)) S.toFinset → L.length ≤ p := by
    intro L hLcp hLin h2 hLbad
    exact hP_max L ⟨hLcp, hLin, h2, h2,
      hLin _ (List.getElem_mem _), hLin _ (List.getElem_mem _),
      hLcp.1.adj_dist1 (i := 0) (by omega), hLbad⟩
  have hh_eq_p : h = p := by
    by_cases hp4 : p = 4
    · exact lemma10_h_eq_p_four G hS hdeg hp4 hP_cp hP_inH hP_len hs_ge hP_clique hbad_deg
        hP_max_clean h25_clique
    · exact lemma10_h_eq_p_ge5 G hS hdeg (by omega) hP_cp hP_inH hP_len hs_ge hP_clique hbad_deg
        hP_max_clean h25_clique
  -- Step 9: H = P.toFinset is a complete graph K_h with h ≥ 4, s ≥ 2h + 2, n % 3 = 2!
  have hH_eq_P : H = P.toFinset := (Finset.eq_of_subset_of_card_le hP_sub (by omega)).symm
  have hH_clique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := fun u hu v hv huv =>
    hP_clique u (List.mem_toFinset.mp (hH_eq_P ▸ hu)) v (List.mem_toFinset.mp (hH_eq_P ▸ hv)) huv
  have hh_ge4 : 4 ≤ h := by omega
  have hs_ge_2h2 : 2 * h + 2 ≤ s := by omega
  exact lemma10_clique_contra G hS hdeg hH_clique hh_ge4 hs_ge_2h2 hn_mod3

end Lemma10

/-! ### Lemma 11 -/

section Lemma11
variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- **Fan–Kierstead Lemma 11:** If `∀ v, 3 * G.degree v ≥ 2 * n` and every edge `uv` satisfies
`3 * (G.degree u + G.degree v) ≥ 5 * (n - 1)`, then every ordered edge `(x₁, x₂)` starts a
Hamiltonian square-path of `G`. -/
theorem lemma11
    (hdeg : ∀ v, 2 * Fintype.card V ≤ 3 * G.degree v)
    (hedge : ∀ u v, G.Adj u v → 5 * (Fintype.card V - 1) ≤ 3 * (G.degree u + G.degree v))
    {x₁ x₂ : V} (hx₁₂ : G.Adj x₁ x₂) :
    ∃ P : List V, SquarePath G P ∧ StartsAt P x₁ x₂ ∧ P.length = Fintype.card V := by
  let n := Fintype.card V
  obtain ⟨P, hP_opt⟩ := exists_optimalFrom G hx₁₂
  let p := P.length
  have hp2 : 2 ≤ p := hP_opt.2.1.1
  have hp_le_n : p ≤ n := hP_opt.1.1.length_le_card
  have hP_card : P.toFinset.card = p := List.toFinset_card_of_nodup hP_opt.1.1
  have hn2 : 2 ≤ n := hp2.trans hp_le_n
  -- Common neighbors of P[p - 2], P[p - 1] all lie in P (else P ++ [v] is longer!)
  let u := P[p - 2]'(by omega)
  let v := P[p - 1]'(by omega)
  have hcomm_sub : commonNbrs G u v Finset.univ ⊆ P.toFinset \ {u, v} := by
    intro w hw
    simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
    refine ⟨?_, ?_⟩
    · by_contra hwnot
      have hsp_ext : SquarePath G (P ++ [w]) :=
        SquarePath.concat hP_opt.1 hwnot (fun _ => hw.2) (fun _ => hw.1)
      have hst_ext : StartsAt (P ++ [w]) x₁ x₂ := by
        rcases hP_opt.2.1 with ⟨_, h0, h1⟩
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact h0
        · rw [List.getElem_append_left (by omega)]; exact h1
      have hle := (hP_opt.2.2 _ hsp_ext hst_ext).length_le
      simp at hle
    · rintro (rfl | rfl)
      · exact G.loopless.irrefl u hw.1
      · exact G.loopless.irrefl v hw.2
  have huv_ne : u ≠ v := by
    have hEq : P[p - 2 + 1]'(by omega) = v := by simp only [v]; congr 1; omega
    rw [← hEq]
    exact (hP_opt.1.adj_dist1 (i := p - 2) (by omega)).ne
  have huv_sub : ({u, v} : Finset V) ⊆ P.toFinset := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hcomm_le : (commonNbrs G u v Finset.univ).card ≤ p - 2 := by
    calc (commonNbrs G u v Finset.univ).card
        ≤ (P.toFinset \ {u, v}).card := Finset.card_le_card hcomm_sub
      _ = p - 2 := by rw [Finset.card_sdiff_of_subset huv_sub, hP_card, Finset.card_pair huv_ne]
  have huv_adj : G.Adj u v := by
    have hEq : P[p - 2 + 1]'(by omega) = v := by simp only [v]; congr 1; omega
    rw [← hEq]
    exact hP_opt.1.adj_dist1 (i := p - 2) (by omega)
  have hcomm_ge := degEdge_le_add_commonNbrs G u v Finset.univ
  have hdeg_uv : degEdge G u v Finset.univ = G.degree u + G.degree v := by
    unfold degEdge; rw [degSet_univ, degSet_univ]
  have hedge_uv := hedge u v huv_adj
  have hp_ge : 2 * n + 1 ≤ 3 * p := by
    rw [hdeg_uv, Finset.card_univ] at hcomm_ge
    omega
  -- If p = n we are done! Otherwise Pᶜ has an edge ab, giving contradiction!
  by_cases hpn : p = n
  · exact ⟨P, hP_opt.1, hP_opt.2.1, hpn⟩
  · exfalso
    have hlt : p < n := by omega
    have hcompl_card : P.toFinsetᶜ.card = n - p := by
      have := Finset.card_add_card_compl P.toFinset; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < P.toFinsetᶜ.card by omega)
    have ha_not : a ∉ P := by simpa using ha
    have h3a := lemma3 G hP_opt ha_not
    have hda := hdeg a
    have hda_c := degSet_compl_add G a P.toFinset
    have hda_pos : 0 < degSet G a P.toFinsetᶜ := by
      change 3 * degSet G a P.toFinset ≤ 2 * p + 1 at h3a
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hda_pos
    simp only [Finset.mem_filter] at hb
    have hb_not : b ∉ P := by simpa using hb.1
    have h3b := lemma3 G hP_opt hb_not
    have hdb_c := degSet_compl_add G b P.toFinset
    have ha_in_c : degSet G a P.toFinsetᶜ ≤ n - p - 1 := by
      have := degSet_le_card_sub_one G ha; omega
    have hb_in_c : degSet G b P.toFinsetᶜ ≤ n - p - 1 := by
      have := degSet_le_card_sub_one G hb.1; omega
    have hedge_ab := hedge a b hb.2
    change 3 * degSet G a P.toFinset ≤ 2 * p + 1 at h3a
    change 3 * degSet G b P.toFinset ≤ 2 * p + 1 at h3b
    omega

end Lemma11

end AignerBrandt
