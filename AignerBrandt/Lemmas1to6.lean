module

public import AignerBrandt.Defs

/-!
# Fan–Kierstead (1996) Lemmas 1–6

Proves Lemmas 1 through 6 of Fan and Kierstead, *Hamiltonian Square-Paths*,
J. Combin. Theory Ser. B 67 (1996), 167–182:
- `lemma1`: `3 * degList G x (seg S a q) ≤ 2 * q + 3` for optimal `S` between fixed end-edges.
- `lemma2_left`, `lemma2_right`: equality characterization in Lemma 1.
- `lemma3`: `3 * degList G x S ≤ 2 * S.length + 1` for optimal `S` from a fixed start-edge.
- `lemma4`: `3 * degList G x S + 1 ≤ 2 * S.length` for optimal `S`.
- `lemma5`: `degTri G x₁ x₂ x₃ (seg S a q).toFinset ≤ 2 * q + 2` for `q ≠ 3`.
- `lemma6`: `degTri G x₁ x₂ x₃ S.toFinset + 2 ≤ 2 * S.length` for a triangle `T` in `G - S`.
-/

@[expose] public section

open SimpleGraph

namespace AignerBrandt

variable {V : Type*}

/-! ### Helper: Twisted 3-blocks for Lemma 1 -/

section TwistHelper
variable (G : SimpleGraph V)

/-- Concatenation of `m` twisted 3-blocks `[S[a+3j-1], S[a+3j+1], S[a+3j]]` for `j = 1 .. m`.
Permutes the slice `S[a+2 .. a+3m+1]`. -/
def twistBlocks (S : List V) (a : ℕ) : (m : ℕ) → (a + 3 * m + 2 ≤ S.length) → List V
  | 0, _ => []
  | m + 1, h =>
    twistBlocks S a m (by omega) ++
      [S[a + 3 * m + 2]'(by omega), S[a + 3 * m + 4]'(by omega), S[a + 3 * m + 3]'(by omega)]

lemma twistBlocks_length (S : List V) (a m : ℕ) (h : a + 3 * m + 2 ≤ S.length) :
    (twistBlocks S a m h).length = 3 * m := by
  induction m with
  | zero => simp [twistBlocks]
  | succ m ih =>
    simp only [twistBlocks, List.length_append, List.length_cons, List.length_nil]
    rw [ih (by omega)]
    omega

lemma twistBlocks_mem_iff (S : List V) (a m : ℕ) (h : a + 3 * m + 2 ≤ S.length) (v : V) :
    v ∈ twistBlocks S a m h ↔
      ∃ idx, ∃ (_h1 : a + 2 ≤ idx), ∃ (_h2 : idx < a + 3 * m + 2), S[idx]'(by omega) = v := by
  induction m with
  | zero =>
    simp only [twistBlocks, List.not_mem_nil]
    constructor
    · intro h0; exact False.elim h0
    · rintro ⟨idx, h1, h2, _⟩; omega
  | succ m ih =>
    simp only [twistBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rw [ih (by omega)]
    constructor
    · rintro (⟨idx, h1, h2, rfl⟩ | rfl | rfl | rfl)
      · exact ⟨idx, h1, by omega, rfl⟩
      · exact ⟨a + 3 * m + 2, by omega, by omega, rfl⟩
      · exact ⟨a + 3 * m + 4, by omega, by omega, rfl⟩
      · exact ⟨a + 3 * m + 3, by omega, by omega, rfl⟩
    · rintro ⟨idx, h1, h2, rfl⟩
      by_cases hlt : idx < a + 3 * m + 2
      · exact Or.inl ⟨idx, h1, hlt, rfl⟩
      · have hcases : idx = a + 3 * m + 2 ∨ idx = a + 3 * m + 3 ∨ idx = a + 3 * m + 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))

lemma twistBlocks_getElem_start (S : List V) (a m : ℕ) (hm : 1 ≤ m)
    (h : a + 3 * m + 2 ≤ S.length) :
    (twistBlocks S a m h)[0]'(by rw [twistBlocks_length]; omega) = S[a + 2]'(by omega) ∧
    (twistBlocks S a m h)[1]'(by rw [twistBlocks_length]; omega) = S[a + 4]'(by omega) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [twistBlocks]
    | succ m' =>
      have hlen : 2 ≤ (twistBlocks S a (m' + 1) (by omega)).length := by
        rw [twistBlocks_length]; omega
      have hstep : twistBlocks S a (m' + 1 + 1) h =
          twistBlocks S a (m' + 1) (by omega) ++
          [S[a + 3 * (m' + 1) + 2]'(by omega), S[a + 3 * (m' + 1) + 4]'(by omega),
           S[a + 3 * (m' + 1) + 3]'(by omega)] := rfl
      simp only [hstep]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact ih (by omega) (by omega)

lemma twistBlocks_getElem_end (S : List V) (a m : ℕ) (hm : 1 ≤ m)
    (h : a + 3 * m + 2 ≤ S.length) :
    (twistBlocks S a m h)[(twistBlocks S a m h).length - 2]'(by rw [twistBlocks_length]; omega) =
      S[a + 3 * m + 1]'(by omega) ∧
    (twistBlocks S a m h)[(twistBlocks S a m h).length - 1]'(by rw [twistBlocks_length]; omega) =
      S[a + 3 * m]'(by omega) := by
  cases m with
  | zero => omega
  | succ m' =>
    have hprev : (twistBlocks S a m' (by omega)).length = 3 * m' := twistBlocks_length S a m' _
    have hfull : (twistBlocks S a m' (by omega) ++
        [S[a + 3 * m' + 2]'(by omega), S[a + 3 * m' + 4]'(by omega),
         S[a + 3 * m' + 3]'(by omega)]).length = 3 * m' + 3 := by
      simp [hprev]
    simp only [twistBlocks]
    constructor
    · rw [List.getElem_append_right (by omega)]
      have hidx : (twistBlocks S a m' (by omega) ++
        [S[a + 3 * m' + 2]'(by omega), S[a + 3 * m' + 4]'(by omega),
         S[a + 3 * m' + 3]'(by omega)]).length - 2 - (twistBlocks S a m' (by omega)).length = 1 := by
        omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      congr 1
    · rw [List.getElem_append_right (by omega)]
      have hidx : (twistBlocks S a m' (by omega) ++
        [S[a + 3 * m' + 2]'(by omega), S[a + 3 * m' + 4]'(by omega),
         S[a + 3 * m' + 3]'(by omega)]).length - 1 - (twistBlocks S a m' (by omega)).length = 2 := by
        omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      congr 1

lemma twistBlocks_squarePath {S : List V} (hS : SquarePath G S) (a m : ℕ)
    (h : a + 3 * m + 2 ≤ S.length)
    (h4 : ∀ j, ∀ (_hj1 : 1 ≤ j), ∀ (_hj2 : j < m),
      G.Adj (S[a + 3 * j]'(by omega)) (S[a + 3 * j + 4]'(by omega))) :
    SquarePath G (twistBlocks S a m h) := by
  induction m with
  | zero => exact SquarePath.nil G
  | succ m ih =>
    have hprev_sp : SquarePath G (twistBlocks S a m (by omega)) :=
      ih (by omega) (fun j hj1 hj2 => h4 j hj1 (by omega))
    have hblk_sp : SquarePath G [S[a + 3 * m + 2]'(by omega),
        S[a + 3 * m + 4]'(by omega), S[a + 3 * m + 3]'(by omega)] := by
      have hnd := List.nodup_iff_injective_getElem.mp hS.1
      have hne1 : S[a + 3 * m + 2]'(by omega) ≠ S[a + 3 * m + 4]'(by omega) := fun heq => by
        have := hnd (a₁ := ⟨a + 3 * m + 2, by omega⟩) (a₂ := ⟨a + 3 * m + 4, by omega⟩) heq
        simp at this
      have hne2 : S[a + 3 * m + 2]'(by omega) ≠ S[a + 3 * m + 3]'(by omega) := fun heq => by
        have := hnd (a₁ := ⟨a + 3 * m + 2, by omega⟩) (a₂ := ⟨a + 3 * m + 3, by omega⟩) heq
        simp at this
      have hne3 : S[a + 3 * m + 4]'(by omega) ≠ S[a + 3 * m + 3]'(by omega) := fun heq => by
        have := hnd (a₁ := ⟨a + 3 * m + 4, by omega⟩) (a₂ := ⟨a + 3 * m + 3, by omega⟩) heq
        simp at this
      refine ⟨by simp [hne1, hne2, hne3], ?_, ?_⟩
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi' with rfl | rfl
        · simpa using hS.adj_of_dist_le_two (i := a + 3 * m + 2) (j := a + 3 * m + 4)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · simpa using hS.adj_of_dist_le_two (i := a + 3 * m + 4) (j := a + 3 * m + 3)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro i hi
        have hi' : i = 0 := by simp at hi; omega
        subst hi'
        simpa using hS.adj_of_dist_le_two (i := a + 3 * m + 2) (j := a + 3 * m + 3)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [twistBlocks]
    apply SquarePath.append hprev_sp hblk_sp
    · intro v hv1 hv2
      rw [twistBlocks_mem_iff] at hv1
      rcases hv1 with ⟨idx, _, hlt, rfl⟩
      have hnd := List.nodup_iff_injective_getElem.mp hS.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · have := hnd (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨a + 3 * m + 2, by omega⟩) heq; simp at this; omega
      · have := hnd (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨a + 3 * m + 4, by omega⟩) heq; simp at this; omega
      · have := hnd (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨a + 3 * m + 3, by omega⟩) heq; simp at this; omega
    · intro ha _
      have hm1 : 1 ≤ m := by rw [twistBlocks_length] at ha; omega
      have hend := (twistBlocks_getElem_end S a m hm1 (by omega)).2
      rw [hend]
      simpa using hS.adj_of_dist_le_two (i := a + 3 * m) (j := a + 3 * m + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro ha _
      have hm1 : 1 ≤ m := by rw [twistBlocks_length] at ha; omega
      have hend := (twistBlocks_getElem_end S a m hm1 (by omega)).1
      rw [hend]
      simpa using hS.adj_of_dist_le_two (i := a + 3 * m + 1) (j := a + 3 * m + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro ha _
      have hm1 : 1 ≤ m := by rw [twistBlocks_length] at ha; omega
      have hend := (twistBlocks_getElem_end S a m hm1 (by omega)).2
      rw [hend]
      simpa using h4 m hm1 (by omega)

/-- Inserting `x` before `m ≥ 1` twisted blocks into `S`, assuming the exit 3-chord
`G.Adj S[a + 3*m] S[a + 3*m + 3]` holds. Yields a square-path of length `S.length + 1`
with the same start and end ordered edges! -/
lemma twist_insert_longer {S : List V} (hS : SquarePath G S) {x : V} (hx : x ∉ S)
    {a m : ℕ} (hm : 1 ≤ m) (hbound : a + 3 * m + 4 ≤ S.length)
    (hx0 : G.Adj x (S[a]'(by omega)))
    (hx1 : G.Adj x (S[a + 1]'(by omega)))
    (hx2 : G.Adj x (S[a + 2]'(by omega)))
    (hx4 : G.Adj x (S[a + 4]'(by omega)))
    (h4 : ∀ j, ∀ (_hj1 : 1 ≤ j), ∀ (_hj2 : j < m),
      G.Adj (S[a + 3 * j]'(by omega)) (S[a + 3 * j + 4]'(by omega)))
    (hexit : G.Adj (S[a + 3 * m]'(by omega)) (S[a + 3 * m + 3]'(by omega))) :
    ∃ T : List V, SquarePath G T ∧ T.length = S.length + 1 ∧
      (∀ u₁ u₂, StartsAt S u₁ u₂ → StartsAt T u₁ u₂) ∧
      (∀ v₁ v₂, EndsAt S v₁ v₂ → EndsAt T v₁ v₂) := by
  let P₁ := S.take (a + 2)
  let B := twistBlocks S a m (by omega)
  let P₂ := S.drop (a + 3 * m + 2)
  let T := (P₁ ++ [x]) ++ (B ++ P₂)
  have hP₁_len : P₁.length = a + 2 := by simp [P₁]; omega
  have hB_len : B.length = 3 * m := twistBlocks_length S a m _
  have hP₂_len : P₂.length = S.length - (a + 3 * m + 2) := by simp [P₂]
  have hP₁_sp : SquarePath G P₁ := by
    have := hS.seg 0 (a + 2); simpa [seg, P₁] using this
  have hP₂_sp : SquarePath G P₂ := by
    have := hS.seg (a + 3 * m + 2) (S.length - (a + 3 * m + 2))
    have hEq : seg S (a + 3 * m + 2) (S.length - (a + 3 * m + 2)) = P₂ := by
      simp [seg, P₂]
    rwa [hEq] at this
  have hB_sp : SquarePath G B := twistBlocks_squarePath G hS a m (by omega) h4
  have hP₁x_sp : SquarePath G (P₁ ++ [x]) := by
    apply SquarePath.concat hP₁_sp (fun h => hx (List.mem_of_mem_take h))
    · intro _; simp only [P₁, List.getElem_take, hP₁_len]; exact hx1.symm
    · intro _; simp only [P₁, List.getElem_take, hP₁_len]; exact hx0.symm
  have hBP₂_sp : SquarePath G (B ++ P₂) := by
    apply SquarePath.append hB_sp hP₂_sp
    · intro v hvB hvP₂
      rw [twistBlocks_mem_iff] at hvB
      rcases hvB with ⟨i1, _, hi1, rfl⟩
      obtain ⟨i2, hi2, heq⟩ := List.getElem_of_mem hvP₂
      simp only [P₂, List.length_drop, List.getElem_drop] at hi2 heq
      have hnd := List.nodup_iff_injective_getElem.mp hS.1
      have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a + 3 * m + 2 + i2, by omega⟩) heq.symm
      simp at this; omega
    · intro _ _
      rw [(twistBlocks_getElem_end S a m hm (by omega)).2]
      simp only [P₂, List.getElem_drop, Nat.add_zero]
      exact hS.adj_of_dist_le_two (i := a + 3 * m) (j := a + 3 * m + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro _ _
      rw [(twistBlocks_getElem_end S a m hm (by omega)).1]
      simp only [P₂, List.getElem_drop, Nat.add_zero]
      exact hS.adj_of_dist_le_two (i := a + 3 * m + 1) (j := a + 3 * m + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro _ _
      rw [(twistBlocks_getElem_end S a m hm (by omega)).2]
      simp only [P₂, List.getElem_drop]
      have : a + 3 * m + 2 + 1 = a + 3 * m + 3 := by omega
      simpa [this] using hexit
  have hT_sp : SquarePath G T := by
    apply SquarePath.append hP₁x_sp hBP₂_sp
    · intro v hv1 hv2
      simp only [List.mem_append, List.mem_singleton] at hv1 hv2
      rcases hv1 with hvP₁ | rfl
      · obtain ⟨i1, hi1, heq1⟩ := List.getElem_of_mem hvP₁
        simp only [P₁, List.length_take, List.getElem_take] at hi1 heq1
        have hnd := List.nodup_iff_injective_getElem.mp hS.1
        rcases hv2 with hvB | hvP₂
        · rw [twistBlocks_mem_iff] at hvB
          rcases hvB with ⟨i2, hi2, _, heq2⟩
          have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨i2, by omega⟩) (heq1.trans heq2.symm)
          simp at this; omega
        · obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem hvP₂
          simp only [P₂, List.length_drop, List.getElem_drop] at hi2 heq2
          have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a + 3 * m + 2 + i2, by omega⟩) (heq1.trans heq2.symm)
          simp at this; omega
      · rcases hv2 with hvB | hvP₂
        · rw [twistBlocks_mem_iff] at hvB
          rcases hvB with ⟨i2, _, _, heq2⟩
          exact hx (heq2 ▸ List.getElem_mem _)
        · exact hx (List.mem_of_mem_drop hvP₂)
    · intro _ _
      have hlast : (P₁ ++ [x])[(P₁ ++ [x]).length - 1]'(by simp) = x := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hlast, List.getElem_append_left (by omega), (twistBlocks_getElem_start S a m hm (by omega)).1]
      exact hx2
    · intro _ _
      have hlast2 : (P₁ ++ [x])[(P₁ ++ [x]).length - 2]'(by simp [hP₁_len]) =
          S[a + 1]'(by omega) := by
        rw [List.getElem_append_left (by simp [hP₁_len])]
        simp [P₁, hP₁_len]
      rw [hlast2, List.getElem_append_left (by omega), (twistBlocks_getElem_start S a m hm (by omega)).1]
      exact hS.adj_dist1 (by omega)
    · intro _ _
      have hlast : (P₁ ++ [x])[(P₁ ++ [x]).length - 1]'(by simp) = x := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hlast, List.getElem_append_left (by omega), (twistBlocks_getElem_start S a m hm (by omega)).2]
      exact hx4
  have hT_len : T.length = S.length + 1 := by
    simp only [T, List.length_append, List.length_singleton, hP₁_len, hB_len, hP₂_len]
    omega
  refine ⟨T, hT_sp, hT_len, ?_, ?_⟩
  · rintro u₁ u₂ ⟨hs2, h0, h1⟩
    refine ⟨by omega, ?_, ?_⟩
    · simp only [T]
      rw [List.getElem_append_left (by simp [hP₁_len]),
          List.getElem_append_left (by omega)]
      simpa [P₁] using h0
    · simp only [T]
      rw [List.getElem_append_left (by simp [hP₁_len]),
          List.getElem_append_left (by omega)]
      simpa [P₁] using h1
  · rintro v₁ v₂ ⟨hs2, h1, h2⟩
    refine ⟨by omega, ?_, ?_⟩
    · simp only [T]
      have hpre : (P₁ ++ [x]).length = a + 3 := by simp [hP₁_len]
      rw [List.getElem_append_right (by rw [hT_len, hpre]; omega),
          List.getElem_append_right (by rw [hT_len, hpre, hB_len]; omega)]
      simp only [P₂, List.getElem_drop]
      have hidx : a + 3 * m + 2 + (T.length - 2 - (P₁ ++ [x]).length - B.length) = S.length - 2 := by
        rw [hT_len, hpre, hB_len]; omega
      exact (by congr 1 : S[a + 3 * m + 2 + (T.length - 2 - (P₁ ++ [x]).length - B.length)] =
        S[S.length - 2]).trans h1
    · simp only [T]
      have hpre : (P₁ ++ [x]).length = a + 3 := by simp [hP₁_len]
      rw [List.getElem_append_right (by rw [hT_len, hpre]; omega),
          List.getElem_append_right (by rw [hT_len, hpre, hB_len]; omega)]
      simp only [P₂, List.getElem_drop]
      have hidx : a + 3 * m + 2 + (T.length - 1 - (P₁ ++ [x]).length - B.length) = S.length - 1 := by
        rw [hT_len, hpre, hB_len]; omega
      exact (by congr 1 : S[a + 3 * m + 2 + (T.length - 1 - (P₁ ++ [x]).length - B.length)] =
        S[S.length - 1]).trans h2

end TwistHelper

/-! ### Lemma 1 & Lemma 2 -/

section Lemma12
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- **Fan–Kierstead Lemma 1:** If `S` is an optimal square-path between fixed ordered end-edges
and `x ∉ S`, then `3 * d(x, Q) ≤ 2 * |Q| + 3` for every segment `Q` of `S`. -/
theorem lemma1 {u₁ u₂ v₁ v₂ : V} {S : List V} (hS : IsOptimalBetween G u₁ u₂ v₁ v₂ S)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length) :
    3 * degList G x (seg S a q) ≤ 2 * q + 3 := by
  by_contra hcontra
  -- Choose minimal q with a violating segment
  have hex : ∃ q, ∃ a, a + q ≤ S.length ∧ 2 * q + 3 < 3 * degList G x (seg S a q) :=
    ⟨q, a, haq, by omega⟩
  classical
  obtain ⟨q₀, hq₀_spec, hq₀_min⟩ :
      ∃ q₀, (∃ a, a + q₀ ≤ S.length ∧ 2 * q₀ + 3 < 3 * degList G x (seg S a q₀)) ∧
            (∀ q' < q₀, ∀ a', a' + q' ≤ S.length → 3 * degList G x (seg S a' q') ≤ 2 * q' + 3) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q' hlt a' ha' => by
      by_contra hc
      exact Nat.find_min hex hlt ⟨a', ha', by omega⟩⟩
  rcases hq₀_spec with ⟨a₀, ha₀, hviol⟩
  -- Write q₀ = 3k + r
  let k := q₀ / 3
  let r := q₀ % 3
  have hqr : q₀ = 3 * k + r := (Nat.div_add_mod q₀ 3).symm
  have hr : r < 3 := Nat.mod_lt q₀ (by omega)
  have hdeg_pos : 2 * q₀ + 4 ≤ 3 * degList G x (seg S a₀ q₀) := by omega
  have hq₀_ge4 : 4 ≤ q₀ := by
    have hle := degList_le_length G x (seg S a₀ q₀)
    rw [seg_length ha₀] at hle
    omega
  -- Show ∃ t ≥ 1 with 3 * t < q₀ and G.Adj x S[a₀ + 3 * t]
  have hex_t : ∃ t, 1 ≤ t ∧ ∃ (_hlt : 3 * t < q₀), G.Adj x (S[a₀ + 3 * t]'(by omega)) := by
    by_contra hno
    push Not at hno
    have hcard_deg := degList_eq_card_range G x (seg_nodup hS.1.1 a₀ q₀)
    let bad := (Finset.range ((q₀ - 1) / 3)).image (fun i => 3 * (i + 1))
    have hbad_sub : bad ⊆ Finset.range q₀ := by
      intro i hi
      simp only [bad, Finset.mem_image, Finset.mem_range] at hi
      rcases hi with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (by omega)
    have hbad_card : bad.card = (q₀ - 1) / 3 := by
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by omega), Finset.card_range]
    have hsub : (Finset.range q₀).filter (fun i =>
        if h : i < q₀ then G.Adj x ((seg S a₀ q₀)[i]'(by rw [seg_length ha₀]; exact h)) else False)
        ⊆ (Finset.range q₀) \ bad := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff] at hi ⊢
      refine ⟨hi.1, ?_⟩
      intro hmem
      simp only [bad, Finset.mem_image, Finset.mem_range] at hmem
      rcases hmem with ⟨t, ht, rfl⟩
      have hadj := hi.2
      rw [dite_eq_left hi.1, seg_getElem] at hadj
      exact hno (t + 1) (by omega) hi.1 hadj
    have hle1 : degList G x (seg S a₀ q₀) ≤ ((Finset.range q₀) \ bad).card := by
      rw [hcard_deg]
      have hcard_eq : ((Finset.range (seg S a₀ q₀).length).filter (fun i =>
          if h : i < (seg S a₀ q₀).length then G.Adj x (seg S a₀ q₀)[i] else False)).card =
          ((Finset.range q₀).filter (fun i =>
          if h : i < q₀ then G.Adj x ((seg S a₀ q₀)[i]'(by rw [seg_length ha₀]; exact h)) else False)).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have hlen_seg := seg_length ha₀
        constructor
        · rintro ⟨hi, h⟩
          have hi' : i < q₀ := by omega
          refine ⟨hi', ?_⟩
          rw [dite_eq_left hi']; rw [dite_eq_left hi] at h; exact h
        · rintro ⟨hi, h⟩
          have hi' : i < (seg S a₀ q₀).length := by omega
          refine ⟨hi', ?_⟩
          rw [dite_eq_left hi']; rw [dite_eq_left hi] at h; exact h
      rw [hcard_eq]
      exact Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hbad_sub, Finset.card_range, hbad_card] at hle1
    omega
  -- Choose minimal t₀ ≥ 1 with 3 * t₀ < q₀ and G.Adj x S[a₀ + 3 * t₀]
  obtain ⟨t₀, ⟨ht₀_ge1, ht₀_lt, ht₀_adj⟩, ht₀_min⟩ :
      ∃ t₀, (1 ≤ t₀ ∧ ∃ (_hlt : 3 * t₀ < q₀), G.Adj x (S[a₀ + 3 * t₀]'(by omega))) ∧
            (∀ t' < t₀, 1 ≤ t' → ∀ (_h2 : 3 * t' < q₀), ¬ G.Adj x (S[a₀ + 3 * t']'(by omega))) :=
    ⟨Nat.find hex_t, Nat.find_spec hex_t, fun t' hlt h1 h2 hadj =>
      Nat.find_min hex_t hlt ⟨h1, h2, hadj⟩⟩
  -- Let Q₁ = seg S a₀ (3 * t₀), Q' = seg S a₀ (3 * t₀ + 1)
  have hQ₁_ge : 2 * t₀ + 1 ≤ degList G x (seg S a₀ (3 * t₀)) := by
    have hsplit : degList G x (seg S a₀ q₀) =
        degList G x (seg S a₀ (3 * t₀)) + degList G x (seg S (a₀ + 3 * t₀) (q₀ - 3 * t₀)) := by
      have hsum : 3 * t₀ + (q₀ - 3 * t₀) = q₀ := by omega
      conv_lhs => rw [← hsum]
      exact degList_seg_add G x hS.1.1 a₀ (3 * t₀) (q₀ - 3 * t₀)
    have hrest := hq₀_min (q₀ - 3 * t₀) (by omega) (a₀ + 3 * t₀) (by omega)
    omega
  have hQ'_gt : 2 * (3 * t₀ + 1) + 3 < 3 * degList G x (seg S a₀ (3 * t₀ + 1)) := by
    have hsplit : degList G x (seg S a₀ (3 * t₀ + 1)) =
        degList G x (seg S a₀ (3 * t₀)) + degList G x (seg S (a₀ + 3 * t₀) 1) :=
      degList_seg_add G x hS.1.1 a₀ (3 * t₀) 1
    rw [seg_one (by omega), degList_singleton, ite_eq_left ht₀_adj] at hsplit
    omega
  -- By minimality of q₀, q₀ = 3 * t₀ + 1!
  have hq₀_eq : q₀ = 3 * t₀ + 1 := by
    by_contra hne
    have hlt : 3 * t₀ + 1 < q₀ := by omega
    have := hq₀_min (3 * t₀ + 1) hlt a₀ (by omega)
    omega
  -- Exact neighborhood of x on seg S a₀ (3 * t₀ + 1):
  -- non-neighbors are precisely j = 3 * i for 1 ≤ i < t₀!
  let bad₀ := (Finset.range (t₀ - 1)).image (fun i => 3 * (i + 1))
  have hbad₀_sub : bad₀ ⊆ Finset.range (3 * t₀ + 1) := by
    intro j hj
    simp only [bad₀, Finset.mem_image, Finset.mem_range] at hj
    rcases hj with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (by omega)
  have hbad₀_card : bad₀.card = t₀ - 1 := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by omega), Finset.card_range]
  let good₀ := (Finset.range (3 * t₀ + 1)).filter (fun j =>
    if h : j < 3 * t₀ + 1 then G.Adj x (S[a₀ + j]'(by omega)) else False)
  have hgood₀_card_eq : good₀.card = degList G x (seg S a₀ (3 * t₀ + 1)) := by
    rw [degList_eq_card_range G x (seg_nodup hS.1.1 a₀ (3 * t₀ + 1))]
    congr 1; ext j
    simp only [good₀, Finset.mem_filter, Finset.mem_range]
    have hlen_seg := seg_length (S := S) (a := a₀) (q := 3 * t₀ + 1) (by omega)
    constructor
    · rintro ⟨hj, h⟩
      have hj' : j < (seg S a₀ (3 * t₀ + 1)).length := by omega
      refine ⟨hj', ?_⟩
      rw [dite_eq_left hj', seg_getElem]
      rw [dite_eq_left hj] at h; exact h
    · rintro ⟨hj, h⟩
      have hj' : j < 3 * t₀ + 1 := by omega
      refine ⟨hj', ?_⟩
      rw [dite_eq_left hj']
      rw [dite_eq_left hj, seg_getElem] at h; exact h
  have hgood₀_sub : good₀ ⊆ (Finset.range (3 * t₀ + 1)) \ bad₀ := by
    intro j hj
    simp only [good₀, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff] at hj ⊢
    refine ⟨hj.1, ?_⟩
    intro hmem
    simp only [bad₀, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    rw [dite_eq_left hj.1] at hj
    exact ht₀_min (i + 1) (by omega) (by omega) (by omega) hj.2
  have hdeg_exact : degList G x (seg S a₀ (3 * t₀ + 1)) = 2 * t₀ + 2 := by
    have hle : degList G x (seg S a₀ (3 * t₀ + 1)) ≤ 2 * t₀ + 2 := by
      rw [← hgood₀_card_eq]
      have h1 := Finset.card_le_card hgood₀_sub
      rw [Finset.card_sdiff_of_subset hbad₀_sub, Finset.card_range, hbad₀_card] at h1
      omega
    omega
  have hadj_iff : ∀ j (hj : j < 3 * t₀ + 1),
      G.Adj x (S[a₀ + j]'(by omega)) ↔ ¬ (1 ≤ j / 3 ∧ j / 3 < t₀ ∧ j % 3 = 0) := by
    have heq_sets : good₀ = (Finset.range (3 * t₀ + 1)) \ bad₀ :=
      Finset.eq_of_subset_of_card_le hgood₀_sub (by
        rw [Finset.card_sdiff_of_subset hbad₀_sub, Finset.card_range, hbad₀_card, hgood₀_card_eq, hdeg_exact]; omega)
    intro j hj
    have hmem_iff : j ∈ good₀ ↔ j ∈ (Finset.range (3 * t₀ + 1)) \ bad₀ := by rw [heq_sets]
    simp only [good₀, Finset.mem_filter, Finset.mem_range, hj, true_and, ↓reduceDIte,
      Finset.mem_sdiff, bad₀, Finset.mem_image] at hmem_iff
    rw [hmem_iff]
    constructor
    · rintro hnot ⟨h1, h2, h3⟩
      exact hnot ⟨j / 3 - 1, by omega, by omega⟩
    · rintro hnot ⟨i, hi, rfl⟩
      exact hnot ⟨by omega, by omega, by omega⟩
  have hadj_x : ∀ j (hj : j < 3 * t₀ + 1), (j = 0 ∨ j = 3 * t₀ ∨ j % 3 ≠ 0) →
      G.Adj x (S[a₀ + j]'(by omega)) := by
    intro j hj hcond
    rw [hadj_iff j hj]
    rintro ⟨h1, h2, h3⟩
    omega
  -- Rule out t₀ = 1 (four consecutive neighbors of x -> insert x directly!)
  have ht₀_ge2 : 2 ≤ t₀ := by
    by_contra ht1
    have ht_eq : t₀ = 1 := by omega
    let T := S.take (a₀ + 2) ++ [x] ++ S.drop (a₀ + 2)
    have hP₁ : SquarePath G (S.take (a₀ + 2)) := by
      have := hS.1.seg 0 (a₀ + 2); simpa [seg] using this
    have hP₂ : SquarePath G (S.drop (a₀ + 2)) := by
      have := hS.1.seg (a₀ + 2) (S.length - (a₀ + 2))
      have hEq : seg S (a₀ + 2) (S.length - (a₀ + 2)) = S.drop (a₀ + 2) := by simp [seg]
      rwa [hEq] at this
    have hP₁x : SquarePath G (S.take (a₀ + 2) ++ [x]) := by
      apply SquarePath.concat hP₁ (fun h => hx (List.mem_of_mem_take h))
      · intro _; simp only [List.length_take, List.getElem_take]
        have : min (a₀ + 2) S.length - 1 = a₀ + 1 := by omega
        simpa [this] using (hadj_x 1 (by omega) (by omega)).symm
      · intro _; simp only [List.length_take, List.getElem_take]
        have : min (a₀ + 2) S.length - 2 = a₀ + 0 := by omega
        simpa [this] using (hadj_x 0 (by omega) (by omega)).symm
    have hT_sp : SquarePath G T := by
      apply SquarePath.append hP₁x hP₂
      · intro v hv1 hv2
        simp only [List.mem_append, List.mem_singleton] at hv1
        rcases hv1 with hv1 | rfl
        · obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hv1
          obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hv2
          simp only [List.length_take, List.getElem_take] at hi1 h1
          simp only [List.length_drop, List.getElem_drop] at hi2 h2
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a₀ + 2 + i2, by omega⟩) (h1.trans h2.symm)
          simp at this; omega
        · exact hx (List.mem_of_mem_drop hv2)
      · intro _ _
        have hlast : (S.take (a₀ + 2) ++ [x])[(S.take (a₀ + 2) ++ [x]).length - 1]'(by simp) = x := by
          rw [List.getElem_append_right (by simp)]; simp
        rw [hlast]; simp only [List.getElem_drop, Nat.add_zero]
        exact hadj_x 2 (by omega) (by omega)
      · intro _ _
        have hlen1 : (S.take (a₀ + 2)).length = a₀ + 2 := by simp; omega
        rw [List.getElem_append_left (by simp [hlen1])]
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.length_append,
          List.length_singleton, hlen1]
        have hidx : a₀ + 2 + 1 - 2 = a₀ + 1 := by omega
        simpa [hidx] using hS.1.adj_dist1 (i := a₀ + 1) (by omega)
      · intro _ _
        have hlast : (S.take (a₀ + 2) ++ [x])[(S.take (a₀ + 2) ++ [x]).length - 1]'(by simp) = x := by
          rw [List.getElem_append_right (by simp)]; simp
        rw [hlast]; simp only [List.getElem_drop]
        have : a₀ + 2 + 1 = a₀ + 3 := by omega
        simpa [this] using hadj_x 3 (by omega) (by omega)
    have hT_len : T.length = S.length + 1 := by simp [T]; omega
    have hT_start : StartsAt T u₁ u₂ := by
      rcases hS.2.1 with ⟨hs2, h0, h1⟩
      have hlen1 : (S.take (a₀ + 2)).length = a₀ + 2 := by simp; omega
      refine ⟨by omega, ?_, ?_⟩
      · simp only [T]
        rw [List.getElem_append_left (by simp [hlen1]),
            List.getElem_append_left (by omega)]
        simpa using h0
      · simp only [T]
        rw [List.getElem_append_left (by simp [hlen1]),
            List.getElem_append_left (by omega)]
        simpa using h1
    have hT_end : EndsAt T v₁ v₂ := by
      rcases hS.2.2.1 with ⟨hs2, h1, h2⟩
      have hpre : (S.take (a₀ + 2) ++ [x]).length = a₀ + 3 := by simp; omega
      refine ⟨by omega, ?_, ?_⟩
      · simp only [T]
        rw [List.getElem_append_right (by rw [hT_len, hpre]; omega)]
        simp only [List.getElem_drop]
        have hidx : a₀ + 2 + (T.length - 2 - (S.take (a₀ + 2) ++ [x]).length) = S.length - 2 := by
          rw [hT_len, hpre]; omega
        exact (by congr 1 : S[a₀ + 2 + (T.length - 2 - (S.take (a₀ + 2) ++ [x]).length)]'(by omega) =
          S[S.length - 2]'(by omega)).trans h1
      · simp only [T]
        rw [List.getElem_append_right (by rw [hT_len, hpre]; omega)]
        simp only [List.getElem_drop]
        have hidx : a₀ + 2 + (T.length - 1 - (S.take (a₀ + 2) ++ [x]).length) = S.length - 1 := by
          rw [hT_len, hpre]; omega
        exact (by congr 1 : S[a₀ + 2 + (T.length - 1 - (S.take (a₀ + 2) ++ [x]).length)]'(by omega) =
          S[S.length - 1]'(by omega)).trans h2
    have hle := (hS.2.2.2 T hT_sp hT_start hT_end).length_le
    omega
  -- Helper: replacing S[a₀ + 3 * i] by x (1 ≤ i < t₀) gives a valid square-path with same ends!
  have hreplace : ∀ i (hi1 : 1 ≤ i) (hi2 : i < t₀),
      SquarePath G (S.set (a₀ + 3 * i) x) ∧
      StartsAt (S.set (a₀ + 3 * i) x) u₁ u₂ ∧
      EndsAt (S.set (a₀ + 3 * i) x) v₁ v₂ := by
    intro i hi1 hi2
    have hidx : a₀ + 3 * i < S.length := by omega
    refine ⟨SquarePath.set hS.1 hidx hx ?_ ?_ ?_ ?_, ?_, ?_⟩
    · intro _; have : a₀ + 3 * i - 2 = a₀ + (3 * i - 2) := by omega
      simpa [this] using (hadj_x (3 * i - 2) (by omega) (by omega)).symm
    · intro _; have : a₀ + 3 * i - 1 = a₀ + (3 * i - 1) := by omega
      simpa [this] using (hadj_x (3 * i - 1) (by omega) (by omega)).symm
    · intro _; have : a₀ + 3 * i + 1 = a₀ + (3 * i + 1) := by omega
      simpa [this] using hadj_x (3 * i + 1) (by omega) (by omega)
    · intro _; have : a₀ + 3 * i + 2 = a₀ + (3 * i + 2) := by omega
      simpa [this] using hadj_x (3 * i + 2) (by omega) (by omega)
    · rcases hS.2.1 with ⟨hs2, h0, h1⟩
      refine ⟨by simpa using hs2, ?_, ?_⟩
      · rw [List.getElem_set_of_ne (by omega)]; exact h0
      · rw [List.getElem_set_of_ne (by omega)]; exact h1
    · rcases hS.2.2.1 with ⟨hs2, h1, h2⟩
      refine ⟨by simpa using hs2, ?_, ?_⟩
      · rw [List.getElem_set_of_ne (by simp; omega)]
        exact (by congr 1; simp : S[(S.set (a₀ + 3 * i) x).length - 2]'(by simp; omega) = S[S.length - 2]'(by omega)).trans h1
      · rw [List.getElem_set_of_ne (by simp; omega)]
        exact (by congr 1; simp : S[(S.set (a₀ + 3 * i) x).length - 1]'(by simp; omega) = S[S.length - 1]'(by omega)).trans h2
  -- Helper: 3-chord count comparison at S[a₀ + 3 * i]
  have h3_ge : ∀ i (hi1 : 1 ≤ i) (hi2 : i < t₀),
      (if G.Adj (S[a₀ + 3 * i - 3]'(by omega)) x then 1 else 0) +
      (if G.Adj x (S[a₀ + 3 * i + 3]'(by omega)) then 1 else 0) ≤
      (if G.Adj (S[a₀ + 3 * i - 3]'(by omega)) (S[a₀ + 3 * i]'(by omega)) then 1 else 0) +
      (if G.Adj (S[a₀ + 3 * i]'(by omega)) (S[a₀ + 3 * i + 3]'(by omega)) then 1 else 0) := by
    intro i hi1 hi2
    obtain ⟨hsp, hst, hen⟩ := hreplace i hi1 hi2
    have hscore := ScoreLe.num3_le G (hS.2.2.2 _ hsp hst hen) List.length_set
    have hbal := num3Chords_set G S (k := a₀ + 3 * i) (by omega) x
    rw [dite_eq_left (by omega : 3 ≤ a₀ + 3 * i),
        dite_eq_left (by omega : a₀ + 3 * i + 3 < S.length),
        dite_eq_left (by omega : 3 ≤ a₀ + 3 * i),
        dite_eq_left (by omega : a₀ + 3 * i + 3 < S.length)] at hbal
    omega
  -- First, S[a₀ + 3] CANNOT be adjacent to S[a₀ + 6] (else twist_insert_longer with m = 1!)
  have hnot_36 : ¬ G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 6]'(by omega)) := by
    intro h36
    obtain ⟨T, hTsp, hTlen, hTst, hTen⟩ := twist_insert_longer G hS.1 hx (a := a₀) (m := 1)
      (by omega) (by omega)
      (hadj_x 0 (by omega) (by omega))
      (hadj_x 1 (by omega) (by omega))
      (hadj_x 2 (by omega) (by omega))
      (hadj_x 4 (by omega) (by omega))
      (fun j hj1 hj2 => by omega)
      (by simpa using h36)
    have := (hS.2.2.2 T hTsp (hTst u₁ u₂ hS.2.1) (hTen v₁ v₂ hS.2.2.1)).length_le
    omega
  -- Therefore t₀ ≥ 3 (if t₀ = 2, x ~ S[a₀] and x ~ S[a₀ + 6], forcing S[a₀+3] ~ S[a₀+6]!)
  have ht₀_ge3 : 3 ≤ t₀ := by
    by_contra ht2
    have ht_eq : t₀ = 2 := by omega
    have h := h3_ge 1 (by omega) (by omega)
    have hx0 : G.Adj (S[a₀ + 3 * 1 - 3]'(by omega)) x := by
      have : a₀ + 3 * 1 - 3 = a₀ + 0 := by omega
      simpa [this] using (hadj_x 0 (by omega) (by omega)).symm
    have hx6 : G.Adj x (S[a₀ + 3 * 1 + 3]'(by omega)) := by
      have : a₀ + 3 * 1 + 3 = a₀ + 6 := by omega
      simpa [this] using hadj_x 6 (by omega) (by omega)
    simp only [hx0, hx6, ↓reduceIte] at h
    have hnot : ¬ G.Adj (S[a₀ + 3 * 1]'(by omega)) (S[a₀ + 3 * 1 + 3]'(by omega)) := by
      simpa using hnot_36
    simp only [hnot, ↓reduceIte] at h
    split_ifs at h <;> omega
  -- For i = 1: x ~ S[a₀] and x ≁ S[a₀ + 6], so S[a₀ + 3] ~ S[a₀] (exact 1 3-chord!)
  have h3_03 : G.Adj (S[a₀]'(by omega)) (S[a₀ + 3]'(by omega)) := by
    have h := h3_ge 1 (by omega) (by omega)
    have hx0 : G.Adj (S[a₀ + 3 * 1 - 3]'(by omega)) x := by
      have : a₀ + 3 * 1 - 3 = a₀ + 0 := by omega
      simpa [this] using (hadj_x 0 (by omega) (by omega)).symm
    have hnot : ¬ G.Adj (S[a₀ + 3 * 1]'(by omega)) (S[a₀ + 3 * 1 + 3]'(by omega)) := by
      simpa using hnot_36
    simp only [hx0, hnot, ↓reduceIte] at h
    have h03 : G.Adj (S[a₀ + 3 * 1 - 3]'(by omega)) (S[a₀ + 3 * 1]'(by omega)) := by
      by_contra hc
      simp only [hc, ↓reduceIte] at h
      split_ifs at h <;> omega
    have heq : a₀ + 3 * 1 - 3 = a₀ := by omega
    simpa [heq] using h03
  -- Comparing 4-chords at i = 1: since num3Chords(S.set (a₀+3) x) = num3Chords S and x ~ S[a₀+7],
  -- S[a₀ + 3] must have a 4-chord: either (1 ≤ a₀ ∧ S[a₀-1] ~ S[a₀+3]) or S[a₀+3] ~ S[a₀+7]!
  have h4_at_1 : (∃ ha : 1 ≤ a₀, G.Adj (S[a₀ - 1]'(by omega)) (S[a₀ + 3]'(by omega))) ∨
      G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 7]'(by omega)) := by
    obtain ⟨hsp, hst, hen⟩ := hreplace 1 (by omega) (by omega)
    simp only [Nat.mul_one] at hsp hst hen
    have hbal3 := num3Chords_set G S (k := a₀ + 3) (by omega) x
    rw [dite_eq_left (by omega : 3 ≤ a₀ + 3),
        dite_eq_left (by omega : a₀ + 3 + 3 < S.length),
        dite_eq_left (by omega : 3 ≤ a₀ + 3),
        dite_eq_left (by omega : a₀ + 3 + 3 < S.length)] at hbal3
    have hx0 : G.Adj (S[a₀ + 3 - 3]'(by omega)) x := by
      have : a₀ + 3 - 3 = a₀ + 0 := by omega
      simpa [this] using (hadj_x 0 (by omega) (by omega)).symm
    have hx6 : ¬ G.Adj x (S[a₀ + 3 + 3]'(by omega)) := by
      have hEq : S[a₀ + 3 + 3]'(by omega) = S[a₀ + 6]'(by omega) := by congr 1
      rw [hEq, hadj_iff 6 (by omega)]
      intro hc; exact hc ⟨by omega, by omega, by omega⟩
    have h03' : G.Adj (S[a₀ + 3 - 3]'(by omega)) (S[a₀ + 3]'(by omega)) := by
      have : a₀ + 3 - 3 = a₀ := by omega
      simpa [this] using h3_03
    have h36' : ¬ G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 3 + 3]'(by omega)) := by
      simpa using hnot_36
    simp only [hx0, hx6, h03', h36', ↓reduceIte] at hbal3
    have hnum3_eq : num3Chords G (S.set (a₀ + 3) x) = num3Chords G S := by omega
    have hnum4_le := ScoreLe.num4_le G (hS.2.2.2 _ hsp hst hen) List.length_set hnum3_eq
    have hbal4 := num4Chords_set G S (k := a₀ + 3) (by omega) x
    rw [dite_eq_left (by omega : a₀ + 3 + 4 < S.length),
        dite_eq_left (by omega : a₀ + 3 + 4 < S.length)] at hbal4
    have hx7 : G.Adj x (S[a₀ + 3 + 4]'(by omega)) := by
      have : a₀ + 3 + 4 = a₀ + 7 := by omega
      simpa [this] using hadj_x 7 (by omega) (by omega)
    simp only [hx7, ↓reduceIte] at hbal4
    by_cases hright : G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 7]'(by omega))
    · exact Or.inr hright
    · left
      have hright' : ¬ G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 3 + 4]'(by omega)) := by
        simpa using hright
      simp only [hright', ↓reduceIte] at hbal4
      by_cases h4le : 4 ≤ a₀ + 3
      · refine ⟨by omega, ?_⟩
        rw [dite_eq_left h4le, dite_eq_left h4le] at hbal4
        by_contra hleft
        have hleft' : ¬ G.Adj (S[a₀ + 3 - 4]'(by omega)) (S[a₀ + 3]'(by omega)) := by
          have : a₀ + 3 - 4 = a₀ - 1 := by omega
          simpa [this] using hleft
        simp only [hleft', ↓reduceIte] at hbal4
        split_ifs at hbal4 <;> omega
      · rw [dite_eq_right h4le, dite_eq_right h4le] at hbal4
        omega
  -- Rule out former case: 1 ≤ a₀ ∧ S[a₀ - 1] ~ S[a₀ + 3]
  have h4_37 : G.Adj (S[a₀ + 3]'(by omega)) (S[a₀ + 7]'(by omega)) := by
    rcases h4_at_1 with ⟨ha1, hleft4⟩ | hright4
    · exfalso
      -- Longer square-path: S.take (a₀ + 1) ++ [S[a₀+3], S[a₀+1], S[a₀+2], x] ++ S.drop (a₀ + 4)
      let P₁ := S.take (a₀ + 1)
      let Mid := [S[a₀ + 3]'(by omega), S[a₀ + 1]'(by omega), S[a₀ + 2]'(by omega), x]
      let P₂ := S.drop (a₀ + 4)
      let T := P₁ ++ (Mid ++ P₂)
      have hP₁_len : P₁.length = a₀ + 1 := by simp [P₁]; omega
      have hP₁_sp : SquarePath G P₁ := by
        have := hS.1.seg 0 (a₀ + 1); simpa [seg, P₁] using this
      have hP₂_sp : SquarePath G P₂ := by
        have := hS.1.seg (a₀ + 4) (S.length - (a₀ + 4))
        have hEq : seg S (a₀ + 4) (S.length - (a₀ + 4)) = P₂ := by simp [seg, P₂]
        rwa [hEq] at this
      have hMid_sp : SquarePath G Mid := by
        have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
        have hne31 : S[a₀ + 3]'(by omega) ≠ S[a₀ + 1]'(by omega) := fun h => by
          have := hnd (a₁ := ⟨a₀ + 3, by omega⟩) (a₂ := ⟨a₀ + 1, by omega⟩) h; simp at this
        have hne32 : S[a₀ + 3]'(by omega) ≠ S[a₀ + 2]'(by omega) := fun h => by
          have := hnd (a₁ := ⟨a₀ + 3, by omega⟩) (a₂ := ⟨a₀ + 2, by omega⟩) h; simp at this
        have hne12 : S[a₀ + 1]'(by omega) ≠ S[a₀ + 2]'(by omega) := fun h => by
          have := hnd (a₁ := ⟨a₀ + 1, by omega⟩) (a₂ := ⟨a₀ + 2, by omega⟩) h; simp at this
        have hne3x : S[a₀ + 3]'(by omega) ≠ x := fun h => hx (h ▸ List.getElem_mem _)
        have hne1x : S[a₀ + 1]'(by omega) ≠ x := fun h => hx (h ▸ List.getElem_mem _)
        have hne2x : S[a₀ + 2]'(by omega) ≠ x := fun h => hx (h ▸ List.getElem_mem _)
        refine ⟨by simp [Mid, hne31, hne32, hne12, hne3x, hne1x, hne2x], ?_, ?_⟩
        · intro i hi
          have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [Mid] at hi; omega
          rcases hi' with rfl | rfl | rfl
          · simpa [Mid] using hS.1.adj_of_dist_le_two (i := a₀ + 3) (j := a₀ + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
          · simpa [Mid] using hS.1.adj_dist1 (i := a₀ + 1) (by omega)
          · simpa [Mid] using (hadj_x 2 (by omega) (by omega)).symm
        · intro i hi
          have hi' : i = 0 ∨ i = 1 := by simp [Mid] at hi; omega
          rcases hi' with rfl | rfl
          · simpa [Mid] using hS.1.adj_of_dist_le_two (i := a₀ + 3) (j := a₀ + 2)
              (by omega) (by omega) (by omega) (by omega) (by omega)
          · simpa [Mid] using (hadj_x 1 (by omega) (by omega)).symm
      have hMidP₂ : SquarePath G (Mid ++ P₂) := by
        apply SquarePath.append hMid_sp hP₂_sp
        · intro v hv1 hv2
          obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem hv2
          simp only [P₂, List.length_drop, List.getElem_drop] at hi2 heq2
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          simp only [Mid, List.mem_cons, List.not_mem_nil, or_false] at hv1
          rcases hv1 with rfl | rfl | rfl | rfl
          · have := hnd (a₁ := ⟨a₀ + 3, by omega⟩) (a₂ := ⟨a₀ + 4 + i2, by omega⟩) heq2.symm; simp at this; omega
          · have := hnd (a₁ := ⟨a₀ + 1, by omega⟩) (a₂ := ⟨a₀ + 4 + i2, by omega⟩) heq2.symm; simp at this; omega
          · have := hnd (a₁ := ⟨a₀ + 2, by omega⟩) (a₂ := ⟨a₀ + 4 + i2, by omega⟩) heq2.symm; simp at this; omega
          · exact hx (heq2 ▸ List.getElem_mem _)
        · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]
          exact hadj_x 4 (by omega) (by omega)
        · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]
          exact hS.1.adj_dist2 (i := a₀ + 2) (by omega)
        · intro _ _; simp only [Mid, P₂, List.getElem_drop]
          have : a₀ + 4 + 1 = a₀ + 5 := by omega
          simpa [this] using hadj_x 5 (by omega) (by omega)
      have hT_sp : SquarePath G T := by
        apply SquarePath.append hP₁_sp hMidP₂
        · intro v hv1 hv2
          obtain ⟨i1, hi1, heq1⟩ := List.getElem_of_mem hv1
          simp only [P₁, List.length_take, List.getElem_take] at hi1 heq1
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          simp only [List.mem_append, Mid, List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with (rfl | rfl | rfl | rfl) | hvP₂
          · have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a₀ + 3, by omega⟩) heq1; simp at this; omega
          · have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a₀ + 1, by omega⟩) heq1; simp at this; omega
          · have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a₀ + 2, by omega⟩) heq1; simp at this; omega
          · exact hx (heq1 ▸ List.getElem_mem _)
          · obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem hvP₂
            simp only [P₂, List.length_drop, List.getElem_drop] at hi2 heq2
            have := hnd (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a₀ + 4 + i2, by omega⟩) (heq1.trans heq2.symm)
            simp at this; omega
        · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
          simpa using h3_03
        · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
          have : a₀ + 1 - 2 = a₀ - 1 := by omega
          simpa [this] using hleft4
        · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
          simpa using hS.1.adj_dist1 (i := a₀) (by omega)
      have hT_len : T.length = S.length + 1 := by
        simp only [T, Mid, P₂, List.length_append, List.length_cons, List.length_nil,
          List.length_drop, hP₁_len]
        omega
      have hT_start : StartsAt T u₁ u₂ := by
        rcases hS.2.1 with ⟨hs2, h0, h1⟩
        refine ⟨by omega, ?_, ?_⟩
        · simp only [T]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h0
        · simp only [T]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h1
      have hT_end : EndsAt T v₁ v₂ := by
        rcases hS.2.2.1 with ⟨hs2, h1, h2⟩
        have hMid_len : Mid.length = 4 := rfl
        refine ⟨by omega, ?_, ?_⟩
        · simp only [T]
          rw [List.getElem_append_right (by rw [hT_len, hP₁_len]; omega),
              List.getElem_append_right (by rw [hT_len, hP₁_len, hMid_len]; omega)]
          simp only [P₂, List.getElem_drop]
          have hidx : a₀ + 4 + (T.length - 2 - P₁.length - Mid.length) = S.length - 2 := by
            rw [hT_len, hP₁_len, hMid_len]; omega
          exact (by congr 1 : S[a₀ + 4 + (T.length - 2 - P₁.length - Mid.length)]'(by omega) =
            S[S.length - 2]'(by omega)).trans h1
        · simp only [T]
          rw [List.getElem_append_right (by rw [hT_len, hP₁_len]; omega),
              List.getElem_append_right (by rw [hT_len, hP₁_len, hMid_len]; omega)]
          simp only [P₂, List.getElem_drop]
          have hidx : a₀ + 4 + (T.length - 1 - P₁.length - Mid.length) = S.length - 1 := by
            rw [hT_len, hP₁_len, hMid_len]; omega
          exact (by congr 1 : S[a₀ + 4 + (T.length - 1 - P₁.length - Mid.length)]'(by omega) =
            S[S.length - 1]'(by omega)).trans h2
      have := (hS.2.2.2 T hT_sp hT_start hT_end).length_le
      omega
    · exact hright4
  -- Now find smallest t with 2 ≤ t < t₀ such that S[a₀ + 3 * t] has a 3-chord in Q!
  have hex_3c : ∃ t, 2 ≤ t ∧ t < t₀ ∧
      ∃ (_h : t < t₀),
      (G.Adj (S[a₀ + 3 * t - 3]'(by omega)) (S[a₀ + 3 * t]'(by omega)) ∨
       G.Adj (S[a₀ + 3 * t]'(by omega)) (S[a₀ + 3 * t + 3]'(by omega))) := by
    refine ⟨t₀ - 1, by omega, by omega, by omega, ?_⟩
    have h := h3_ge (t₀ - 1) (by omega) (by omega)
    have hxr : G.Adj x (S[a₀ + 3 * (t₀ - 1) + 3]'(by omega)) := by
      have : a₀ + 3 * (t₀ - 1) + 3 = a₀ + 3 * t₀ := by omega
      simpa [this] using hadj_x (3 * t₀) (by omega) (by omega)
    simp only [hxr, ↓reduceIte] at h
    by_contra hnone; push Not at hnone
    simp only [hnone.1, hnone.2, ↓reduceIte] at h
    split_ifs at h <;> omega
  obtain ⟨t₁, ⟨ht₁_ge2, ht₁_lt, _, ht₁_chord⟩, ht₁_min⟩ :
      ∃ t₁, (2 ≤ t₁ ∧ t₁ < t₀ ∧ ∃ (_h : t₁ < t₀),
          G.Adj (S[a₀ + 3 * t₁ - 3]'(by omega)) (S[a₀ + 3 * t₁]'(by omega)) ∨
          G.Adj (S[a₀ + 3 * t₁]'(by omega)) (S[a₀ + 3 * t₁ + 3]'(by omega))) ∧
        (∀ j, ∀ (_hj1 : 2 ≤ j), ∀ (_hj2 : j < t₁), ∀ (_hj0 : j < t₀),
          ¬ G.Adj (S[a₀ + 3 * j - 3]'(by omega)) (S[a₀ + 3 * j]'(by omega)) ∧
          ¬ G.Adj (S[a₀ + 3 * j]'(by omega)) (S[a₀ + 3 * j + 3]'(by omega))) := by
    have hspec := Nat.find_spec hex_3c
    refine ⟨Nat.find hex_3c, hspec, fun j hj1 hj2 hj0 => ?_⟩
    by_contra hc
    have hdisj : G.Adj (S[a₀ + 3 * j - 3]'(by omega)) (S[a₀ + 3 * j]'(by omega)) ∨
        G.Adj (S[a₀ + 3 * j]'(by omega)) (S[a₀ + 3 * j + 3]'(by omega)) := by
      by_cases h1 : G.Adj (S[a₀ + 3 * j - 3]'(by omega)) (S[a₀ + 3 * j]'(by omega))
      · exact Or.inl h1
      · right; by_contra h2; exact hc ⟨h1, h2⟩
    exact Nat.find_min hex_3c hj2 ⟨hj1, hj0, hj0, hdisj⟩
  -- For every j with 1 ≤ j < t₁, S[a₀ + 3 * j] ~ S[a₀ + 3 * j + 4]!
  have h4_all : ∀ j, ∀ (_hj1 : 1 ≤ j), ∀ (_hj2 : j < t₁),
      G.Adj (S[a₀ + 3 * j]'(by omega)) (S[a₀ + 3 * j + 4]'(by omega)) := by
    intro j hj1 hj2
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; simpa using h4_37
    · have hj_ge2 : 2 ≤ j := by omega
      obtain ⟨hnoL, hnoR⟩ := ht₁_min j hj_ge2 hj2 (by omega)
      obtain ⟨hsp, hst, hen⟩ := hreplace j hj1 (by omega)
      have hbal3 := num3Chords_set G S (k := a₀ + 3 * j) (by omega) x
      rw [dite_eq_left (by omega : 3 ≤ a₀ + 3 * j),
          dite_eq_left (by omega : a₀ + 3 * j + 3 < S.length),
          dite_eq_left (by omega : 3 ≤ a₀ + 3 * j),
          dite_eq_left (by omega : a₀ + 3 * j + 3 < S.length)] at hbal3
      have hxL : ¬ G.Adj (S[a₀ + 3 * j - 3]'(by omega)) x := by
        intro hc
        have h1 : a₀ + 3 * j - 3 = a₀ + (3 * j - 3) := by omega
        have hc' : G.Adj x (S[a₀ + (3 * j - 3)]'(by omega)) := by simpa [h1] using hc.symm
        rw [hadj_iff (3 * j - 3) (by omega)] at hc'
        exact hc' ⟨by omega, by omega, by omega⟩
      have hxR : ¬ G.Adj x (S[a₀ + 3 * j + 3]'(by omega)) := by
        intro hc
        have h1 : a₀ + 3 * j + 3 = a₀ + (3 * j + 3) := by omega
        have hc' : G.Adj x (S[a₀ + (3 * j + 3)]'(by omega)) := by simpa [h1] using hc
        rw [hadj_iff (3 * j + 3) (by omega)] at hc'
        exact hc' ⟨by omega, by omega, by omega⟩
      simp only [hnoL, hnoR, hxL, hxR, ↓reduceIte] at hbal3
      have hnum3_eq : num3Chords G (S.set (a₀ + 3 * j) x) = num3Chords G S := by omega
      have hnum4_le := ScoreLe.num4_le G (hS.2.2.2 _ hsp hst hen) List.length_set hnum3_eq
      have hbal4 := num4Chords_set G S (k := a₀ + 3 * j) (by omega) x
      rw [dite_eq_left (by omega : 4 ≤ a₀ + 3 * j),
          dite_eq_left (by omega : a₀ + 3 * j + 4 < S.length),
          dite_eq_left (by omega : 4 ≤ a₀ + 3 * j),
          dite_eq_left (by omega : a₀ + 3 * j + 4 < S.length)] at hbal4
      have hx4L : G.Adj (S[a₀ + 3 * j - 4]'(by omega)) x := by
        have h1 : a₀ + 3 * j - 4 = a₀ + (3 * j - 4) := by omega
        simpa [h1] using (hadj_x (3 * j - 4) (by omega) (by omega)).symm
      have hx4R : G.Adj x (S[a₀ + 3 * j + 4]'(by omega)) := by
        have h1 : a₀ + 3 * j + 4 = a₀ + (3 * j + 4) := by omega
        simpa [h1] using hadj_x (3 * j + 4) (by omega) (by omega)
      simp only [hx4L, hx4R, ↓reduceIte] at hbal4
      by_contra hc
      simp only [hc, ↓reduceIte] at hbal4
      split_ifs at hbal4 <;> omega
  -- Apply twist_insert_longer!
  -- If left 3-chord at t₁: use m = t₁ - 1; if right 3-chord at t₁: use m = t₁!
  rcases ht₁_chord with hL3 | hR3
  · obtain ⟨T, hTsp, hTlen, hTst, hTen⟩ := twist_insert_longer G hS.1 hx (a := a₀) (m := t₁ - 1)
      (by omega) (by omega)
      (hadj_x 0 (by omega) (by omega))
      (hadj_x 1 (by omega) (by omega))
      (hadj_x 2 (by omega) (by omega))
      (hadj_x 4 (by omega) (by omega))
      (fun j hj1 hj2 => h4_all j hj1 (by omega))
      (by
        have hEq1 : S[a₀ + 3 * (t₁ - 1)]'(by omega) = S[a₀ + 3 * t₁ - 3]'(by omega) := by congr 1; omega
        have hEq2 : S[a₀ + 3 * (t₁ - 1) + 3]'(by omega) = S[a₀ + 3 * t₁]'(by omega) := by congr 1; omega
        rw [hEq1, hEq2]; exact hL3)
    have := (hS.2.2.2 T hTsp (hTst u₁ u₂ hS.2.1) (hTen v₁ v₂ hS.2.2.1)).length_le
    omega
  · obtain ⟨T, hTsp, hTlen, hTst, hTen⟩ := twist_insert_longer G hS.1 hx (a := a₀) (m := t₁)
      (by omega) (by omega)
      (hadj_x 0 (by omega) (by omega))
      (hadj_x 1 (by omega) (by omega))
      (hadj_x 2 (by omega) (by omega))
      (hadj_x 4 (by omega) (by omega))
      (fun j hj1 hj2 => h4_all j hj1 hj2)
      hR3
    have := (hS.2.2.2 T hTsp (hTst u₁ u₂ hS.2.1) (hTen v₁ v₂ hS.2.2.1)).length_le
    omega

/-- **Fan–Kierstead Lemma 2 (left end):** Equality `3 * d(x, Q) = 2 * |Q| + 3` forces
`x` to be joined to the first two vertices of `Q` and NOT to the vertex immediately before `Q`. -/
theorem lemma2_left {u₁ u₂ v₁ v₂ : V} {S : List V} (hS : IsOptimalBetween G u₁ u₂ v₁ v₂ S)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length)
    (heq : 3 * degList G x (seg S a q) = 2 * q + 3) :
    (∃ hq : 2 ≤ q, G.Adj x (S[a]'(by omega)) ∧ G.Adj x (S[a + 1]'(by omega))) ∧
    (∀ ha : 1 ≤ a, ¬ G.Adj x (S[a - 1]'(by omega))) := by
  have hq3 : 3 ≤ q := by
    have hle := degList_le_length G x (seg S a q)
    rw [seg_length haq] at hle; omega
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have hsplit : degList G x (seg S a q) =
        degList G x (seg S a 2) + degList G x (seg S (a + 2) (q - 2)) := by
      have : 2 + (q - 2) = q := by omega
      conv_lhs => rw [← this]
      exact degList_seg_add G x hS.1.1 a 2 (q - 2)
    have hrem := lemma1 G hS hx (a := a + 2) (q := q - 2) (by omega)
    have h2 : degList G x (seg S a 2) = 2 := by
      have hle := degList_le_length G x (seg S a 2)
      rw [seg_length (by omega)] at hle; omega
    have hne_a : S[a]'(by omega) ≠ S[a + 1]'(by omega) := fun heq' => by
      have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
      have := hnd (a₁ := ⟨a, by omega⟩) (a₂ := ⟨a + 1, by omega⟩) heq'
      simp at this
    rw [seg_two (by omega), degList_cons G x _ (by simp [hne_a]), degList_singleton] at h2
    split_ifs at h2 with h1 h2' <;> try omega
    exact ⟨h1, h2'⟩
  · intro ha hadj
    have hsplit : degList G x (seg S (a - 1) (q + 1)) =
        degList G x (seg S (a - 1) 1) + degList G x (seg S a q) := by
      have h1 : 1 + q = q + 1 := by omega
      have h2 : a - 1 + 1 = a := by omega
      conv_lhs => rw [← h1]
      simpa [h2] using degList_seg_add G x hS.1.1 (a - 1) 1 q
    rw [seg_one (by omega), degList_singleton, ite_eq_left hadj] at hsplit
    have hbd := lemma1 G hS hx (a := a - 1) (q := q + 1) (by omega)
    omega

/-- **Fan–Kierstead Lemma 2 (right end):** By reversing `S`, equality `3 * d(x, Q) = 2 * |Q| + 3`
forces `x` to be joined to the last two vertices of `Q` and NOT to the vertex after `Q`. -/
theorem lemma2_right {u₁ u₂ v₁ v₂ : V} {S : List V} (hS : IsOptimalBetween G u₁ u₂ v₁ v₂ S)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length)
    (heq : 3 * degList G x (seg S a q) = 2 * q + 3) :
    (∃ hq : 2 ≤ q, G.Adj x (S[a + q - 2]'(by omega)) ∧ G.Adj x (S[a + q - 1]'(by omega))) ∧
    (∀ hlt : a + q < S.length, ¬ G.Adj x (S[a + q]'(by omega))) := by
  have hrev := hS.reverse
  have hx_rev : x ∉ S.reverse := by simpa using hx
  have hseg_rev : (seg S a q).reverse = seg S.reverse (S.length - (a + q)) q := by
    apply List.ext_getElem
    · rw [List.length_reverse, seg_length haq, seg_length (by rw [List.length_reverse]; omega)]
    · intro i h1 h2
      rw [List.getElem_reverse, seg_getElem, seg_getElem, List.getElem_reverse]
      rw [List.length_reverse, seg_length haq] at h1
      have hlen : (seg S a q).length = q := seg_length haq
      congr 1; omega
  have heq_rev : 3 * degList G x (seg S.reverse (S.length - (a + q)) q) = 2 * q + 3 := by
    rw [← hseg_rev, degList_reverse]; exact heq
  obtain ⟨⟨hq2, h0, h1⟩, hprev⟩ :=
    lemma2_left G hrev hx_rev (a := S.length - (a + q)) (q := q) (by rw [List.length_reverse]; omega) heq_rev
  refine ⟨⟨hq2, ?_, ?_⟩, ?_⟩
  · rw [List.getElem_reverse] at h1
    have : S.length - 1 - (S.length - (a + q) + 1) = a + q - 2 := by omega
    simpa [this] using h1
  · rw [List.getElem_reverse] at h0
    have : S.length - 1 - (S.length - (a + q)) = a + q - 1 := by omega
    simpa [this] using h0
  · intro hlt
    have := hprev (by omega)
    rw [List.getElem_reverse] at this
    have hidx : S.length - 1 - (S.length - (a + q) - 1) = a + q := by omega
    have hEq : S[S.length - 1 - (S.length - (a + q) - 1)]'(by omega) = S[a + q]'(by omega) := by
      congr 1
    rwa [hEq] at this

end Lemma12

/-! ### Graph Extensions for Lemmas 3, 4, 6 -/

section GraphExtensions
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Extend `G` by `k` new vertices `Fin k` forming a clique `K_k`, each joined to all vertices
in `A ⊆ V`. -/
def extGraph (k : ℕ) (A : Finset V) : SimpleGraph (V ⊕ Fin k) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr _ => x ∈ A
    | Sum.inr _, Sum.inl y => y ∈ A
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [G.adj_comm, ne_comm]⟩
  loopless := ⟨fun u h => by
    cases u <;> simp_all⟩

instance extGraph_decidableRel (k : ℕ) (A : Finset V) :
    DecidableRel (extGraph G k A).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [extGraph] <;> infer_instance

omit [DecidableEq V] in
/-- Helper: pull a list whose elements are all `Sum.inl` back to `List V`. -/
lemma list_inl_of_forall {k : ℕ} (L : List (V ⊕ Fin k))
    (h : ∀ w ∈ L, ∃ v : V, w = Sum.inl v) : ∃ P : List V, P.map Sum.inl = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    obtain ⟨v, rfl⟩ := h w (by simp)
    obtain ⟨P, hP⟩ := ih (fun u hu => h u (by simp [hu]))
    exact ⟨v :: P, by simp [hP]⟩

/-- Helper: extending an optimal square-path `S` (`|S| ≥ 3`) on both ends by 2 clique vertices
joined to all of `A ⊇ S.toFinset` produces an `IsOptimalBetween` square-path in `extGraph G 4 A`. -/
lemma extGraph_4_optimal {S : List V} (hS : IsOptimal G S) (hs3 : 3 ≤ S.length)
    {A : Finset V} (hSA : S.toFinset ⊆ A) :
    IsOptimalBetween (extGraph G 4 A) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
      ([Sum.inr 0, Sum.inr 1] ++ S.map Sum.inl ++ [Sum.inr 2, Sum.inr 3]) := by
  let G' := extGraph G 4 A
  let L₀ : List (V ⊕ Fin 4) := [Sum.inr 0, Sum.inr 1]
  let R₀ : List (V ⊕ Fin 4) := [Sum.inr 2, Sum.inr 3]
  let S' : List (V ⊕ Fin 4) := L₀ ++ S.map Sum.inl ++ R₀
  change IsOptimalBetween G' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) S'
  have hS'_len : S'.length = S.length + 4 := by simp [S', L₀, R₀]
  have hmemS_A : ∀ {v : V}, v ∈ S → v ∈ A := fun hv => hSA (List.mem_toFinset.mpr hv)
  have hS'_sp : SquarePath G' S' := by
    have hL : SquarePath G' L₀ := SquarePath.pair (G := G') (by simp [G', extGraph])
    have hR : SquarePath G' R₀ := SquarePath.pair (G := G') (by simp [G', extGraph])
    have hM : SquarePath G' (S.map Sum.inl) := by
      refine ⟨hS.1.1.map Sum.inl_injective, ?_, ?_⟩
      · intro i hi; rw [List.length_map] at hi; simpa [G', extGraph] using hS.1.2.1 i hi
      · intro i hi; rw [List.length_map] at hi; simpa [G', extGraph] using hS.1.2.2 i hi
    have hLM : SquarePath G' (L₀ ++ S.map Sum.inl) := by
      apply SquarePath.append hL hM
      · intro w hw1 hw2
        simp only [L₀, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hw1 hw2
        rcases hw2 with ⟨_, _, rfl⟩; rcases hw1 with h | h <;> simp at h
      · intro _ _; simp only [L₀, G', extGraph, List.getElem_map]; exact hmemS_A (List.getElem_mem _)
      · intro _ _; simp only [L₀, G', extGraph, List.getElem_map]; exact hmemS_A (List.getElem_mem _)
      · intro _ _; simp only [L₀, G', extGraph, List.getElem_map]; exact hmemS_A (List.getElem_mem _)
    apply SquarePath.append hLM hR
    · intro w hw1 hw2
      simp only [List.mem_append, L₀, R₀, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hw1 hw2
      rcases hw1 with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hw2 with h | h <;> simp at h
    · intro _ _
      rw [List.getElem_append_right (by simp [L₀]; omega)]
      simp only [L₀, R₀, G', extGraph, List.getElem_map]
      exact hmemS_A (List.getElem_mem _)
    · intro _ _
      rw [List.getElem_append_right (by simp [L₀]; omega)]
      simp only [L₀, R₀, G', extGraph, List.getElem_map]
      exact hmemS_A (List.getElem_mem _)
    · intro _ _
      rw [List.getElem_append_right (by simp [L₀]; omega)]
      simp only [L₀, R₀, G', extGraph, List.getElem_map]
      exact hmemS_A (List.getElem_mem _)
  refine ⟨hS'_sp, ⟨by omega, by simp [S', L₀], by simp [S', L₀]⟩, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_⟩
    · simp only [S']; rw [List.getElem_append_right (by simp [L₀, R₀])]
      simp only [List.length_append, List.length_map, L₀, R₀, List.length_cons, List.length_nil]
      simp
    · simp only [S']; rw [List.getElem_append_right (by simp [L₀, R₀])]
      simp only [List.length_append, List.length_map, L₀, R₀, List.length_cons, List.length_nil]
      simp
  · intro T hT hTst hTen
    have hTlen4 : 4 ≤ T.length := by
      rcases hTst with ⟨ht2, hs0, hs1⟩
      rcases hTen with ⟨_, he1, he2⟩
      by_contra hlt4
      have hcases : T.length = 2 ∨ T.length = 3 := by omega
      rcases hcases with h2 | h3
      · have : T[0]'(by omega) = T[T.length - 2]'(by omega) := by congr 1; omega
        rw [hs0, he1] at this; simp at this
      · have : T[1]'(by omega) = T[T.length - 2]'(by omega) := by congr 1; omega
        rw [hs1, he1] at this; simp at this
    let T₀ := seg T 2 (T.length - 4)
    have hT₀_len : T₀.length = T.length - 4 := seg_length (by omega)
    have hT_eq : T = L₀ ++ T₀ ++ R₀ := by
      rcases hTst with ⟨_, hs0, hs1⟩
      rcases hTen with ⟨_, he1, he2⟩
      apply List.ext_getElem
      · simp [L₀, R₀, hT₀_len]; omega
      · intro i h1 h2
        by_cases hi2 : i < 2
        · rw [List.getElem_append_left (by simp [L₀]; omega),
              List.getElem_append_left (by simp [L₀]; omega)]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp [L₀, hs0, hs1]
        · by_cases hi_mid : i < T.length - 2
          · rw [List.getElem_append_left (by simp [L₀, hT₀_len]; omega),
                List.getElem_append_right (by simp [L₀]; omega)]
            simp only [T₀, seg_getElem, L₀, List.length_cons, List.length_nil]
            congr 1; omega
          · rw [List.getElem_append_right (by simp [L₀, hT₀_len]; omega)]
            have hcases : i = T.length - 2 ∨ i = T.length - 1 := by omega
            rcases hcases with rfl | rfl
            · have hidx : T.length - 2 - (L₀.length + T₀.length) = 0 := by simp [L₀, hT₀_len]; omega
              simp only [List.length_append, hidx, R₀, List.getElem_cons_zero]
              exact he1
            · have hidx : T.length - 1 - (L₀.length + T₀.length) = 1 := by simp [L₀, hT₀_len]; omega
              simp only [List.length_append, hidx, R₀, List.getElem_cons_succ, List.getElem_cons_zero]
              exact he2
    have hT₀_inl : ∀ w ∈ T₀, ∃ v : V, w = Sum.inl v := by
      intro w hw
      cases w with
      | inl v => exact ⟨v, rfl⟩
      | inr j =>
        exfalso
        have hnd := hT_eq ▸ hT.1
        rw [List.nodup_append] at hnd
        have hndL := List.nodup_append.mp hnd.1
        rcases j with ⟨_ | _ | _ | _ | _, hj⟩
        · exact hndL.2.2 _ (by simp [L₀]) _ hw rfl
        · exact hndL.2.2 _ (by simp [L₀]) _ hw rfl
        · exact hnd.2.2 _ (List.mem_append_right _ hw) _ (by simp [R₀]) rfl
        · exact hnd.2.2 _ (List.mem_append_right _ hw) _ (by simp [R₀]) rfl
        · omega
    obtain ⟨P, hP_map⟩ := list_inl_of_forall T₀ hT₀_inl
    have hP_len : P.length = T.length - 4 := by
      have := congrArg List.length hP_map; simp [hT₀_len] at this; exact this
    have hP_sp : SquarePath G P := by
      have hT₀_sp : SquarePath G' T₀ := hT.seg 2 (T.length - 4)
      rw [← hP_map] at hT₀_sp
      refine ⟨List.Nodup.of_map Sum.inl hT₀_sp.1, ?_, ?_⟩
      · intro i hi
        have h1 := hT₀_sp.2.1 i (by simpa using hi)
        simp only [List.getElem_map, G', extGraph] at h1; exact h1
      · intro i hi
        have h2 := hT₀_sp.2.2 i (by simpa using hi)
        simp only [List.getElem_map, G', extGraph] at h2; exact h2
    have hT_eq' : T = L₀ ++ P.map Sum.inl ++ R₀ := hP_map ▸ hT_eq
    have hscore := hS.2 P hP_sp
    have hchord_bound : ∀ (d : ℕ) (_hd : 1 ≤ d) (Q : List V),
        ((Finset.range (L₀ ++ Q.map Sum.inl ++ R₀).length).filter (fun i =>
          if h : i + d < (L₀ ++ Q.map Sum.inl ++ R₀).length then
            G'.Adj (L₀ ++ Q.map Sum.inl ++ R₀)[i] (L₀ ++ Q.map Sum.inl ++ R₀)[i + d]
          else False)).card ≤
        ((Finset.range Q.length).filter (fun i =>
          if h : i + d < Q.length then G.Adj Q[i] Q[i + d] else False)).card +
        ((Finset.range (Q.length + 4)).filter (fun i =>
          i + d < Q.length + 4 ∧ ¬ (2 ≤ i ∧ i + d < Q.length + 2))).card := by
      intro d hd Q
      let W := L₀ ++ Q.map Sum.inl ++ R₀
      have hWlen : W.length = Q.length + 4 := by simp [W, L₀, R₀]
      let F := (Finset.range W.length).filter (fun i =>
        if h : i + d < W.length then G'.Adj W[i] W[i + d] else False)
      let F₁ := F.filter (fun i => 2 ≤ i ∧ i + d < Q.length + 2)
      let F₂ := F.filter (fun i => ¬ (2 ≤ i ∧ i + d < Q.length + 2))
      have hsplit : F.card = F₁.card + F₂.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hF₁ : F₁.card ≤ ((Finset.range Q.length).filter (fun i =>
          if h : i + d < Q.length then G.Adj Q[i] Q[i + d] else False)).card := by
        have hinj : F₁.card = (F₁.image (fun i => i - 2)).card :=
          (Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq => by
            have h1 := (Finset.mem_filter.mp hi₁).2.1
            have h2 := (Finset.mem_filter.mp hi₂).2.1
            omega)).symm
        rw [hinj]
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_image, F₁, F, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with ⟨i, ⟨⟨_, hadj⟩, hge2, hlt2⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [dite_eq_left (by omega)]
        rw [dite_eq_left (by omega)] at hadj
        simp only [W] at hadj
        rw [List.getElem_append_left (by simp [L₀]; omega),
            List.getElem_append_right (by simp [L₀]; omega),
            List.getElem_append_left (by simp [L₀]; omega),
            List.getElem_append_right (by simp [L₀]; omega)] at hadj
        simp only [L₀, List.length_cons, List.length_nil, List.getElem_map] at hadj
        have hidx : i + d - 2 = i - 2 + d := by omega
        simpa [G', extGraph, hidx] using hadj
      have hF₂ : F₂.card ≤ ((Finset.range (Q.length + 4)).filter (fun i =>
          i + d < Q.length + 4 ∧ ¬ (2 ≤ i ∧ i + d < Q.length + 2))).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [F₂, F, Finset.mem_filter, Finset.mem_range, hWlen] at hi ⊢
        refine ⟨hi.1.1, ?_, hi.2⟩
        by_contra hc; rw [dite_eq_right (by omega)] at hi; exact hi.1.2
      change F.card ≤ _
      omega
    have hchord_S_eq : ∀ (d : ℕ) (_hd : 1 ≤ d),
        ((Finset.range S'.length).filter (fun i =>
          if h : i + d < S'.length then G'.Adj S'[i] S'[i + d] else False)).card =
        ((Finset.range S.length).filter (fun i =>
          if h : i + d < S.length then G.Adj S[i] S[i + d] else False)).card +
        ((Finset.range (S.length + 4)).filter (fun i =>
          i + d < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + d < S.length + 2))).card := by
      intro d hd
      let F := (Finset.range S'.length).filter (fun i =>
        if h : i + d < S'.length then G'.Adj S'[i] S'[i + d] else False)
      let F₁ := F.filter (fun i => 2 ≤ i ∧ i + d < S.length + 2)
      let F₂ := F.filter (fun i => ¬ (2 ≤ i ∧ i + d < S.length + 2))
      have hsplit : F.card = F₁.card + F₂.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hF₁ : F₁.card = ((Finset.range S.length).filter (fun i =>
          if h : i + d < S.length then G.Adj S[i] S[i + d] else False)).card := by
        apply Finset.card_bij (fun i _ => i - 2)
        · intro i hi
          simp only [F₁, F, Finset.mem_filter, Finset.mem_range] at hi ⊢
          rcases hi with ⟨⟨_, hadj⟩, hge2, hlt2⟩
          refine ⟨by omega, ?_⟩
          rw [dite_eq_left (by omega)]
          rw [dite_eq_left (by omega)] at hadj
          simp only [S'] at hadj
          rw [List.getElem_append_left (by simp [L₀]; omega),
              List.getElem_append_right (by simp [L₀]; exact hge2),
              List.getElem_append_left (by simp [L₀]; omega),
              List.getElem_append_right (by simp [L₀]; omega)] at hadj
          simp only [L₀, List.length_cons, List.length_nil, List.getElem_map] at hadj
          have hidx : i + d - 2 = i - 2 + d := by omega
          simpa [G', extGraph, hidx] using hadj
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hltS : j + d < S.length := by by_contra hc; rw [dite_eq_right hc] at hj; exact hj.2
          rw [dite_eq_left hltS] at hj
          refine ⟨j + 2, ?_, by omega⟩
          simp only [F₁, F, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
          rw [dite_eq_left (by omega)]
          simp only [S']
          rw [List.getElem_append_left (by simp [L₀]; omega),
              List.getElem_append_right (by simp [L₀]),
              List.getElem_append_left (by simp [L₀]; omega),
              List.getElem_append_right (by simp [L₀]; omega)]
          simp only [L₀, List.length_cons, List.length_nil, List.getElem_map]
          have h1 : j + 2 - 2 = j := by omega
          have h2 : j + 2 + d - 2 = j + d := by omega
          simpa [G', extGraph, h1, h2] using hj.2
      have hF₂ : F₂ = (Finset.range (S.length + 4)).filter (fun i =>
          i + d < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + d < S.length + 2)) := by
        ext i
        simp only [F₂, F, Finset.mem_filter, Finset.mem_range, hS'_len]
        constructor
        · rintro ⟨⟨hlt, hadj⟩, hnot⟩
          refine ⟨hlt, ?_, hnot⟩; by_contra hc; rw [dite_eq_right (by omega)] at hadj; exact hadj
        · rintro ⟨hlt, hlt2, hnot⟩
          refine ⟨⟨hlt, ?_⟩, hnot⟩
          rw [dite_eq_left (by omega)]
          have hne : S'[i]'(by omega) ≠ S'[i + d]'(by omega) := fun heq => by
            have := (List.nodup_iff_injective_getElem.mp hS'_sp.1)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + d, by omega⟩) heq
            simp at this; omega
          have hmemA : ∀ v, Sum.inl v ∈ S' → v ∈ A := by
            intro v hv
            simp only [S', L₀, R₀, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, List.mem_map] at hv
            rcases hv with ((h | h) | ⟨u, hu, heq⟩) | (h | h)
            · simp at h
            · simp at h
            · exact hmemS_A (Sum.inl.inj heq ▸ hu)
            · simp at h
            · simp at h
          by_cases hi2 : i < 2
          · have hSi : ∃ a, S'[i]'(by omega) = Sum.inr a := by
              simp only [S']; rw [List.getElem_append_left (by simp [L₀]; omega),
                List.getElem_append_left (by simp [L₀]; omega)]
              have : i = 0 ∨ i = 1 := by omega
              rcases this with rfl | rfl <;> simp [L₀]
            rcases hSi with ⟨a, ha⟩
            rw [ha] at hne ⊢
            cases hSj : S'[i + d]'(by omega) with
            | inl v => simp only [G', extGraph]; exact hmemA v (hSj ▸ List.getElem_mem _)
            | inr b => simp only [G', extGraph]; intro heq; exact hne (by rw [hSj, heq])
          · have hSj : ∃ b, S'[i + d]'(by omega) = Sum.inr b := by
              simp only [S']; rw [List.getElem_append_right (by simp [L₀]; omega)]
              have hcases : i + d - (L₀.length + S.length) = 0 ∨
                  i + d - (L₀.length + S.length) = 1 := by simp [L₀]; omega
              rcases hcases with h | h
              · exact ⟨2, by simp only [List.length_append, List.length_map, h, R₀, List.getElem_cons_zero]⟩
              · exact ⟨3, by simp only [List.length_append, List.length_map, h, R₀, List.getElem_cons_succ, List.getElem_cons_zero]⟩
            rcases hSj with ⟨b, hb⟩
            rw [hb] at hne ⊢
            cases hSi : S'[i]'(by omega) with
            | inl v => simp only [G', extGraph]; exact hmemA v (hSi ▸ List.getElem_mem _)
            | inr a => simp only [G', extGraph]; intro heq; exact hne (by rw [hSi, heq])
      rw [hsplit, hF₁, hF₂]
    unfold ScoreLe at hscore ⊢
    rcases hscore with hlen | ⟨hlen, h3 | ⟨h3, h4⟩⟩
    · left; omega
    · right; refine ⟨by omega, Or.inl ?_⟩
      have hT3 : num3Chords G' T ≤ num3Chords G P +
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card := by
        rw [hT_eq']
        have hrem : ((Finset.range (P.length + 4)).filter (fun i =>
            i + 3 < P.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < P.length + 2))).card =
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card := by rw [hlen]
        exact (hchord_bound 3 (by omega) P).trans_eq (by rw [hrem]; rfl)
      have hS3 : num3Chords G' S' = num3Chords G S +
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card :=
        hchord_S_eq 3 (by omega)
      omega
    · right; refine ⟨by omega, ?_⟩
      have hT3 : num3Chords G' T ≤ num3Chords G P +
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card := by
        rw [hT_eq']
        have hrem : ((Finset.range (P.length + 4)).filter (fun i =>
            i + 3 < P.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < P.length + 2))).card =
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card := by rw [hlen]
        exact (hchord_bound 3 (by omega) P).trans_eq (by rw [hrem]; rfl)
      have hS3 : num3Chords G' S' = num3Chords G S +
          ((Finset.range (S.length + 4)).filter (fun i =>
            i + 3 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 3 < S.length + 2))).card :=
        hchord_S_eq 3 (by omega)
      by_cases hT3_lt : num3Chords G' T < num3Chords G' S'
      · exact Or.inl hT3_lt
      · right; refine ⟨by omega, ?_⟩
        have hT4 : num4Chords G' T ≤ num4Chords G P +
            ((Finset.range (S.length + 4)).filter (fun i =>
              i + 4 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 4 < S.length + 2))).card := by
          rw [hT_eq']
          have hrem : ((Finset.range (P.length + 4)).filter (fun i =>
              i + 4 < P.length + 4 ∧ ¬ (2 ≤ i ∧ i + 4 < P.length + 2))).card =
            ((Finset.range (S.length + 4)).filter (fun i =>
              i + 4 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 4 < S.length + 2))).card := by rw [hlen]
          exact (hchord_bound 4 (by omega) P).trans_eq (by rw [hrem]; rfl)
        have hS4 : num4Chords G' S' = num4Chords G S +
            ((Finset.range (S.length + 4)).filter (fun i =>
              i + 4 < S.length + 4 ∧ ¬ (2 ≤ i ∧ i + 4 < S.length + 2))).card :=
          hchord_S_eq 4 (by omega)
        omega

/-- **Fan–Kierstead Lemma 3:** If `S` is an optimal square-path starting at ordered edge `u₁ u₂`
and `x ∉ S`, then `3 * d(x, S) ≤ 2 * |S| + 1`. -/
theorem lemma3 {u₁ u₂ : V} {S : List V} (hS : IsOptimalFrom G u₁ u₂ S)
    {x : V} (hx : x ∉ S) : 3 * degList G x S ≤ 2 * S.length + 1 := by
  have hs2 : 2 ≤ S.length := hS.2.1.1
  by_cases hs_eq2 : S.length = 2
  · -- If S = [u₁, u₂], then x cannot see both u₁ and u₂ (else [u₁, u₂, x] is longer!)
    have hle1 : degList G x S ≤ 1 := by
      by_contra hge2
      have hdeg2 : degList G x S = 2 := by
        have := degList_le_length G x S; omega
      have hseg2 : S = [S[0]'(by omega), S[1]'(by omega)] := by
        have := seg_two (S := S) (a := 0) (by omega)
        rw [show seg S 0 2 = S by rw [← hs_eq2]; exact seg_zero_full] at this
        exact this
      have h01 : G.Adj x (S[0]'(by omega)) ∧ G.Adj x (S[1]'(by omega)) := by
        have hne01 : S[0]'(by omega) ≠ S[1]'(by omega) := fun h => by
          have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
          have := hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h; simp at this
        rw [hseg2, degList_cons G x _ (by simp [hne01]), degList_singleton] at hdeg2
        split_ifs at hdeg2 with ha hb <;> try omega
        exact ⟨ha, hb⟩
      have hT : SquarePath G (S ++ [x]) := SquarePath.concat hS.1 hx
        (fun _ => by
          have hEq : S[S.length - 1]'(by omega) = S[1]'(by omega) := by congr 1; omega
          rw [hEq]; exact h01.2.symm)
        (fun _ => by
          have hEq : S[S.length - 2]'(by omega) = S[0]'(by omega) := by congr 1; omega
          rw [hEq]; exact h01.1.symm)
      have hTst : StartsAt (S ++ [x]) u₁ u₂ := by
        rcases hS.2.1 with ⟨_, h0, h1⟩
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact h0
        · rw [List.getElem_append_left (by omega)]; exact h1
      have := (hS.2.2 (S ++ [x]) hT hTst).length_le
      simp at this
    omega
  -- Now S.length ≥ 3! Form G' = extGraph G 2 (S.toFinset ∪ {x}) and S' = S.map inl ++ [inr 0, inr 1].
  have hs3 : 3 ≤ S.length := by omega
  let A : Finset V := S.toFinset ∪ {x}
  let G' := extGraph G 2 A
  let R₂ : List (V ⊕ Fin 2) := [Sum.inr 0, Sum.inr 1]
  let S' : List (V ⊕ Fin 2) := S.map Sum.inl ++ R₂
  have hS'_len : S'.length = S.length + 2 := by simp [S', R₂]
  have hS'_sp : SquarePath G' S' := by
    have hmap : SquarePath G' (S.map Sum.inl) := by
      refine ⟨hS.1.1.map Sum.inl_injective, ?_, ?_⟩
      · intro i hi; rw [List.length_map] at hi; simpa [G', extGraph] using hS.1.2.1 i hi
      · intro i hi; rw [List.length_map] at hi; simpa [G', extGraph] using hS.1.2.2 i hi
    have hend : SquarePath G' R₂ :=
      SquarePath.pair (G := G') (by simp [G', extGraph])
    apply SquarePath.append hmap hend
    · intro v hv1 hv2
      simp only [R₂, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with ⟨_, _, rfl⟩
      rcases hv2 with h | h <;> exact absurd h (by simp)
    · intro _ _; simp [R₂, G', extGraph, A]
    · intro _ _; simp [R₂, G', extGraph, A]
    · intro _ _; simp [R₂, G', extGraph, A]
  have hS'_opt : IsOptimalBetween G' (Sum.inl u₁) (Sum.inl u₂) (Sum.inr 0) (Sum.inr 1) S' := by
    refine ⟨hS'_sp, ?_, ?_, ?_⟩
    · rcases hS.2.1 with ⟨_, h0, h1⟩
      refine ⟨by omega, ?_, ?_⟩
      · simp only [S']; rw [List.getElem_append_left (by simp; omega)]; simp [h0]
      · simp only [S']; rw [List.getElem_append_left (by simp; omega)]; simp [h1]
    · refine ⟨by omega, ?_, ?_⟩
      · simp only [S']; rw [List.getElem_append_right (by simp [R₂])]
        simp only [List.length_append, List.length_map, R₂, List.length_cons, List.length_nil]
        simp
      · simp only [S']; rw [List.getElem_append_right (by simp [R₂])]
        simp only [List.length_append, List.length_map, R₂, List.length_cons, List.length_nil]
        simp
    · intro T hT hTst hTen
      -- T ends at [inr 0, inr 1], so T.take (T.length - 2) contains ONLY Sum.inl vertices!
      have hTlen : 2 ≤ T.length := hTst.1
      let T₀ := T.take (T.length - 2)
      have hT_eq : T = T₀ ++ R₂ := by
        rcases hTen with ⟨_, he1, he2⟩
        apply List.ext_getElem
        · simp [T₀, R₂]; omega
        · intro i h1 h2
          by_cases hi : i < T.length - 2
          · rw [List.getElem_append_left (by simp [T₀]; omega)]; simp [T₀]
          · rw [List.getElem_append_right (by simp [T₀]; omega)]
            have hcases : i = T.length - 2 ∨ i = T.length - 1 := by omega
            rcases hcases with rfl | rfl
            · have hidx : T.length - 2 - T₀.length = 0 := by simp [T₀]
              simp only [hidx, R₂, List.getElem_cons_zero]; exact he1
            · have hidx : T.length - 1 - T₀.length = 1 := by simp [T₀]; omega
              simp only [hidx, R₂, List.getElem_cons_succ, List.getElem_cons_zero]; exact he2
      have hT₀_inl : ∀ w ∈ T₀, ∃ v : V, w = Sum.inl v := by
        intro w hw
        cases w with
        | inl v => exact ⟨v, rfl⟩
        | inr j =>
          exfalso
          have hnd := List.nodup_append.mp (hT_eq ▸ hT.1)
          rcases j with ⟨_ | _ | _, hj⟩
          · exact hnd.2.2 _ hw _ (by simp [R₂]) rfl
          · exact hnd.2.2 _ hw _ (by simp [R₂]) rfl
          · omega
      -- Pull T₀ back to a list P : List V
      obtain ⟨P, hP_map⟩ := list_inl_of_forall T₀ hT₀_inl
      have hP_len : P.length = T.length - 2 := by
        have := congrArg List.length hP_map
        simp [T₀] at this; omega
      have hP_sp : SquarePath G P := by
        have hT₀_sp : SquarePath G' T₀ := by
          have := hT.seg 0 (T.length - 2); simpa [seg, T₀] using this
        rw [← hP_map] at hT₀_sp
        refine ⟨List.Nodup.of_map Sum.inl hT₀_sp.1, ?_, ?_⟩
        · intro i hi
          have h1 := hT₀_sp.2.1 i (by simpa using hi)
          simp only [List.getElem_map, G', extGraph] at h1; exact h1
        · intro i hi
          have h2 := hT₀_sp.2.2 i (by simpa using hi)
          simp only [List.getElem_map, G', extGraph] at h2; exact h2
      have hT_eq' : T = P.map Sum.inl ++ R₂ := hP_map ▸ hT_eq
      -- If P.length < 2, T.length < 4 ≤ S'.length
      by_cases hP2 : P.length < 2
      · left; omega
      have hP_st : StartsAt P u₁ u₂ := by
        rcases hTst with ⟨_, h0, h1⟩
        refine ⟨by omega, ?_, ?_⟩
        · have h0' : (P.map Sum.inl ++ R₂)[0]'(by simp [R₂]) = Sum.inl u₁ := by
            have hEq : T[0]'(by omega) = (P.map Sum.inl ++ R₂)[0]'(by simp [R₂]) := by
              congr 1
            exact hEq.symm.trans h0
          rw [List.getElem_append_left (by simp; omega), List.getElem_map] at h0'
          exact Sum.inl.inj h0'
        · have h1' : (P.map Sum.inl ++ R₂)[1]'(by simp [R₂]) = Sum.inl u₂ := by
            have hEq : T[1]'(by omega) = (P.map Sum.inl ++ R₂)[1]'(by simp [R₂]) := by
              congr 1
            exact hEq.symm.trans h1
          rw [List.getElem_append_left (by simp; omega), List.getElem_map] at h1'
          exact Sum.inl.inj h1'
      have hscore := hS.2.2 P hP_sp hP_st
      -- Compare chords: for any Q and d ≥ 1,
      -- numDChords G' (Q.map inl ++ R₂) ≤ numDChords G Q + 2, with equality for S'!
      have hchords_le : ∀ (d : ℕ) (Q : List V),
          ((Finset.range (Q.map Sum.inl ++ R₂).length).filter (fun i =>
            if h : i + d < (Q.map Sum.inl ++ R₂).length then
              G'.Adj (Q.map Sum.inl ++ R₂)[i] (Q.map Sum.inl ++ R₂)[i + d]
            else False)).card ≤
          ((Finset.range Q.length).filter (fun i =>
            if h : i + d < Q.length then G.Adj Q[i] Q[i + d] else False)).card + 2 := by
        intro d Q
        let L : List (V ⊕ Fin 2) := Q.map Sum.inl ++ R₂
        have hLlen : L.length = Q.length + 2 := by simp [L, R₂]
        let F := (Finset.range L.length).filter (fun i =>
          if h : i + d < L.length then G'.Adj L[i] L[i + d] else False)
        let F₁ := F.filter (fun i => i + d < Q.length)
        let F₂ := F.filter (fun i => ¬ i + d < Q.length)
        have hcard_split : F.card = F₁.card + F₂.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hF₁ : F₁.card ≤ ((Finset.range Q.length).filter (fun i =>
            if h : i + d < Q.length then G.Adj Q[i] Q[i + d] else False)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [F₁, F, Finset.mem_filter, Finset.mem_range] at hi ⊢
          rcases hi with ⟨⟨hlt, hadj⟩, hltQ⟩
          refine ⟨by omega, ?_⟩
          rw [dite_eq_left hltQ]
          rw [dite_eq_left (by omega)] at hadj
          simp only [L] at hadj
          rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)] at hadj
          simpa [G', extGraph] using hadj
        have hF₂ : F₂.card ≤ 2 := by
          have hsub : F₂ ⊆ {Q.length - d, Q.length + 1 - d} := by
            intro i hi
            simp only [F₂, F, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton] at hi ⊢
            have hlt : i + d < Q.length + 2 := by
              by_contra hc; rw [dite_eq_right (by omega)] at hi; exact hi.1.2
            omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        change F.card ≤ _
        omega
      have hchords_S_eq : ∀ (d : ℕ) (_hd1 : 2 ≤ d) (_hd : d ≤ S.length),
          ((Finset.range S'.length).filter (fun i =>
            if h : i + d < S'.length then G'.Adj S'[i] S'[i + d] else False)).card =
          ((Finset.range S.length).filter (fun i =>
            if h : i + d < S.length then G.Adj S[i] S[i + d] else False)).card + 2 := by
        intro d hd1 hd
        let F := (Finset.range S'.length).filter (fun i =>
          if h : i + d < S'.length then G'.Adj S'[i] S'[i + d] else False)
        let F₁ := F.filter (fun i => i + d < S.length)
        let F₂ := F.filter (fun i => ¬ i + d < S.length)
        have hcard_split : F.card = F₁.card + F₂.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hF₁ : F₁ = (Finset.range S.length).filter (fun i =>
            if h : i + d < S.length then G.Adj S[i] S[i + d] else False) := by
          ext i
          simp only [F₁, F, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hadj⟩, hltS⟩
            refine ⟨by omega, ?_⟩
            rw [dite_eq_left hltS]; rw [dite_eq_left (by omega)] at hadj
            simp only [S'] at hadj
            rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)] at hadj
            simpa [G', extGraph] using hadj
          · rintro ⟨hlt, hadj⟩
            have hltS : i + d < S.length := by by_contra hc; rw [dite_eq_right hc] at hadj; exact hadj
            rw [dite_eq_left hltS] at hadj
            refine ⟨⟨by omega, ?_⟩, hltS⟩
            rw [dite_eq_left (by omega)]
            simp only [S']
            rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
            simpa [G', extGraph] using hadj
        have hF₂ : F₂ = {S.length - d, S.length + 1 - d} := by
          ext i
          simp only [F₂, F, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hadj⟩, hge⟩
            have hlt : i + d < S.length + 2 := by
              by_contra hc; rw [dite_eq_right (by omega)] at hadj; exact hadj
            omega
          · rintro (rfl | rfl)
            · refine ⟨⟨by omega, ?_⟩, by omega⟩
              rw [dite_eq_left (by omega)]
              simp only [S']
              rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
              have hidx : S.length - d + d - S.length = 0 := by omega
              simp [R₂, hidx, G', extGraph, A]
            · refine ⟨⟨by omega, ?_⟩, by omega⟩
              rw [dite_eq_left (by omega)]
              simp only [S']
              rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
              have hidx : S.length + 1 - d + d - S.length = 1 := by omega
              simp [R₂, hidx, G', extGraph, A]
        have hne_d : S.length - d ≠ S.length + 1 - d := by omega
        change F.card = _
        rw [hcard_split, hF₁, hF₂, Finset.card_pair hne_d]
      unfold ScoreLe at hscore ⊢
      rcases hscore with hlen | ⟨hlen, h3 | ⟨h3, h4⟩⟩
      · left; omega
      · right; refine ⟨by omega, Or.inl ?_⟩
        have hT3 : num3Chords G' T ≤ num3Chords G P + 2 := by
          rw [hT_eq']; exact hchords_le 3 P
        have hS3 : num3Chords G' S' = num3Chords G S + 2 := hchords_S_eq 3 (by omega) hs3
        omega
      · right; refine ⟨by omega, ?_⟩
        have hT3 : num3Chords G' T ≤ num3Chords G P + 2 := by
          rw [hT_eq']; exact hchords_le 3 P
        have hS3 : num3Chords G' S' = num3Chords G S + 2 := hchords_S_eq 3 (by omega) hs3
        by_cases hT3_lt : num3Chords G' T < num3Chords G' S'
        · exact Or.inl hT3_lt
        · right; refine ⟨by omega, ?_⟩
          by_cases hs4 : 4 ≤ S.length
          · have hT4 : num4Chords G' T ≤ num4Chords G P + 2 := by
              rw [hT_eq']; exact hchords_le 4 P
            have hS4 : num4Chords G' S' = num4Chords G S + 2 := hchords_S_eq 4 (by omega) hs4
            omega
          · have hs_eq3 : S.length = 3 := by omega
            have hT4_le1 : num4Chords G' T ≤ 1 := by
              unfold num4Chords
              have hsub : (Finset.range T.length).filter (fun i =>
                  if h : i + 4 < T.length then G'.Adj T[i] T[i + 4] else False) ⊆ {0} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi ⊢
                have : i + 4 < T.length := by by_contra hc; rw [dite_eq_right hc] at hi; exact hi.2
                omega
              exact (Finset.card_le_card hsub).trans (by simp)
            have hS4_ge1 : 1 ≤ num4Chords G' S' := by
              unfold num4Chords
              have h0 : 0 ∈ (Finset.range S'.length).filter (fun i =>
                  if h : i + 4 < S'.length then G'.Adj S'[i] S'[i + 4] else False) := by
                simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_⟩
                rw [dite_eq_left (by omega)]
                simp only [S']
                rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                have hidx : 0 + 4 - S.length = 1 := by omega
                simp [R₂, hidx, G', extGraph, A]
              exact Finset.card_pos.mpr ⟨0, h0⟩
            omega
  -- Now apply Lemma 1 to S' and x' = Sum.inl x!
  have hx'_not : Sum.inl x ∉ S' := by
    simp only [S', R₂, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro (⟨v, hv, heq⟩ | h | h)
    · exact hx (Sum.inl.inj heq ▸ hv)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  have h1 := lemma1 G' hS'_opt hx'_not (a := 0) (q := S'.length) (by omega)
  rw [seg_zero_full] at h1
  -- Compute degList G' (Sum.inl x) S' = degList G x S + 2!
  have hdeg_S' : degList G' (Sum.inl x) S' = degList G x S + 2 := by
    simp only [S']
    rw [degList_append G' (Sum.inl x) (by
      intro w hw1 hw2
      simp only [R₂, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with ⟨_, _, rfl⟩
      rcases hw2 with h | h <;> exact absurd h (by simp))]
    have hmap_deg : degList G' (Sum.inl x) (S.map Sum.inl) = degList G x S := by
      unfold degList degSet
      rw [List.toFinset_map]
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      rfl
    have hend_deg : degList G' (Sum.inl x) R₂ = 2 := by
      simp only [R₂]
      rw [degList_cons G' (Sum.inl x) _ (by simp), degList_singleton]
      simp [G', extGraph, A]
    rw [hmap_deg, hend_deg]
  omega

/-- **Fan–Kierstead Lemma 4:** If `S` is an optimal square-path of `G` and `x ∉ S`,
then `3 * d(x, S) + 1 ≤ 2 * |S|` (for `|S| ≥ 1`). -/
theorem lemma4 {S : List V} (hS : IsOptimal G S) {x : V} (hx : x ∉ S) (hs1 : 1 ≤ S.length) :
    3 * degList G x S + 1 ≤ 2 * S.length := by
  by_cases hs_lt3 : S.length < 3
  · have hcases : S.length = 1 ∨ S.length = 2 := by omega
    rcases hcases with hs1' | hs2'
    · -- S = [u₁]: x cannot be adjacent to u₁ (else [u₁, x] is longer!)
      have h0 : degList G x S = 0 := by
        have hS1 : S = [S[0]'(by omega)] := by
          have := seg_one (S := S) (a := 0) (by omega)
          rwa [show seg S 0 1 = S by rw [← hs1']; exact seg_zero_full] at this
        rw [hS1, degList_singleton]
        split_ifs with hadj
        · exfalso
          have := (hS.2 [S[0]'(by omega), x] (SquarePath.pair hadj.symm)).length_le
          simp at this; omega
        · rfl
      omega
    · -- S = [u₁, u₂]: x cannot be adjacent to both u₁ and u₂ (else [u₁, u₂, x] is longer!)
      have hle1 : degList G x S ≤ 1 := by
        by_contra hge2
        have hdeg2 : degList G x S = 2 := by
          have := degList_le_length G x S; omega
        have hS2 : S = [S[0]'(by omega), S[1]'(by omega)] := by
          have := seg_two (S := S) (a := 0) (by omega)
          rwa [show seg S 0 2 = S by rw [← hs2']; exact seg_zero_full] at this
        have h01 : G.Adj x (S[0]'(by omega)) ∧ G.Adj x (S[1]'(by omega)) := by
          have hne01 : S[0]'(by omega) ≠ S[1]'(by omega) := fun h => by
            have hnd := List.nodup_iff_injective_getElem.mp hS.1.1
            have := hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h; simp at this
          rw [hS2, degList_cons G x _ (by simp [hne01]), degList_singleton] at hdeg2
          split_ifs at hdeg2 with ha hb <;> try omega
          exact ⟨ha, hb⟩
        have hT := SquarePath.concat hS.1 hx
          (fun _ => by
            have hEq : S[S.length - 1]'(by omega) = S[1]'(by omega) := by congr 1; omega
            rw [hEq]; exact h01.2.symm)
          (fun _ => by
            have hEq : S[S.length - 2]'(by omega) = S[0]'(by omega) := by congr 1; omega
            rw [hEq]; exact h01.1.symm)
        have := (hS.2 (S ++ [x]) hT).length_le
        simp at this
      omega
  -- Now S.length ≥ 3! Form G' = extGraph G 4 (S.toFinset ∪ {x}) and
  -- S' = [inr 0, inr 1] ++ S.map inl ++ [inr 2, inr 3].
  have hs3 : 3 ≤ S.length := by omega
  let A : Finset V := S.toFinset ∪ {x}
  let G' := extGraph G 4 A
  let L₀ : List (V ⊕ Fin 4) := [Sum.inr 0, Sum.inr 1]
  let R₀ : List (V ⊕ Fin 4) := [Sum.inr 2, Sum.inr 3]
  let S' : List (V ⊕ Fin 4) := L₀ ++ S.map Sum.inl ++ R₀
  have hS'_len : S'.length = S.length + 4 := by simp [S', L₀, R₀]
  have hS'_opt : IsOptimalBetween G' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) S' :=
    extGraph_4_optimal G hS hs3 Finset.subset_union_left
  -- Apply Lemma 1 to S' and x' = Sum.inl x!
  have hx'_not : Sum.inl x ∉ S' := by
    simp only [S', L₀, R₀, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro (((h | h) | ⟨v, hv, heq⟩) | (h | h))
    · simp at h
    · simp at h
    · exact hx (Sum.inl.inj heq ▸ hv)
    · simp at h
    · simp at h
  have h1 := lemma1 G' hS'_opt hx'_not (a := 0) (q := S'.length) (by omega)
  rw [seg_zero_full] at h1
  have hdeg_S' : degList G' (Sum.inl x) S' = degList G x S + 4 := by
    simp only [S']
    rw [degList_append G' (Sum.inl x) (by
      intro w hw1 hw2
      simp only [List.mem_append, L₀, R₀, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hw2 with h | h <;> simp at h)]
    rw [degList_append G' (Sum.inl x) (by
      intro w hw1 hw2
      simp only [L₀, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw2 with ⟨_, _, rfl⟩; rcases hw1 with h | h <;> simp at h)]
    have hL : degList G' (Sum.inl x) L₀ = 2 := by
      simp only [L₀]; rw [degList_cons G' (Sum.inl x) _ (by simp), degList_singleton]; simp [G', extGraph, A]
    have hR : degList G' (Sum.inl x) R₀ = 2 := by
      simp only [R₀]; rw [degList_cons G' (Sum.inl x) _ (by simp), degList_singleton]; simp [G', extGraph, A]
    have hM : degList G' (Sum.inl x) (S.map Sum.inl) = degList G x S := by
      unfold degList degSet; rw [List.toFinset_map, Finset.filter_image,
        Finset.card_image_of_injective _ Sum.inl_injective]; rfl
    omega
  omega

/-! ### Lemmas 5 and 6 (Triangle Bounds) -/

/-- **Fan–Kierstead Lemma 5:** If `S` is optimal between fixed end-edges, `T = {x₁, x₂, x₃}` is
a triangle in `G - S`, and `Q = seg S a q` has `q ≠ 3`, then `d(T, Q) ≤ 2 * q + 2`. -/
theorem lemma5 {u₁ u₂ v₁ v₂ : V} {S : List V} (hS : IsOptimalBetween G u₁ u₂ v₁ v₂ S)
    {x₁ x₂ x₃ : V} (hx₁ : x₁ ∉ S) (hx₂ : x₂ ∉ S) (hx₃ : x₃ ∉ S)
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h13 : G.Adj x₁ x₃)
    {a q : ℕ} (haq : a + q ≤ S.length) (hq3 : q ≠ 3) :
    degTri G x₁ x₂ x₃ (seg S a q).toFinset ≤ 2 * q + 2 := by
  have hd1 := lemma1 G hS hx₁ haq
  have hd2 := lemma1 G hS hx₂ haq
  have hd3 := lemma1 G hS hx₃ haq
  change degList G x₁ (seg S a q) + degList G x₂ (seg S a q) + degList G x₃ (seg S a q) ≤ 2 * q + 2
  by_contra hgt
  -- First, q must be a positive multiple of 3 (otherwise ⌊(2q+3)/3⌋ * 3 ≤ 2q + 2!)
  have hq_div : q = 3 * (q / 3) + q % 3 := (Nat.div_add_mod q 3).symm
  have hq_lt3 : q % 3 < 3 := Nat.mod_lt q (by omega)
  have hq_mod : q % 3 = 0 := by omega
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; simp [seg, degList_nil] at hgt
  let k := q / 3
  have hq_eq : q = 3 * k := by omega
  have hk2 : 2 ≤ k := by omega
  have heq1 : degList G x₁ (seg S a q) = 2 * k + 1 := by omega
  have heq2 : degList G x₂ (seg S a q) = 2 * k + 1 := by omega
  have heq3 : degList G x₃ (seg S a q) = 2 * k + 1 := by omega
  -- Helper: each x_i has 3 * deg = 2q + 3, so Lemma 2 gives edges to first 2 & last 2 of Q!
  have hL1 := (lemma2_left G hS hx₁ haq (by omega)).1.2
  have hL2 := (lemma2_left G hS hx₂ haq (by omega)).1.2
  have hL3 := (lemma2_left G hS hx₃ haq (by omega)).1.2
  have hR1 := (lemma2_right G hS hx₁ haq (by omega)).1.2
  have hR2 := (lemma2_right G hS hx₂ haq (by omega)).1.2
  have hR3 := (lemma2_right G hS hx₃ haq (by omega)).1.2
  -- Helper: any replacement of S[a+i .. a+j-1] with a valid square-path W ⊆ {x₁,x₂,x₃} ∪ ...
  -- First show k ≥ 3: if k = 2 (q = 6), replace S[a+2..a+3] (len 2) with [x₁, x₂, x₃] (len 3)!
  have hT_sp : SquarePath G [x₁, x₂, x₃] := by
    refine ⟨by simp [h12.ne, h13.ne, h23.ne], ?_, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · simpa using h12
      · simpa using h23
    · intro i hi; have : i = 0 := by simp at hi; omega
      subst this; simpa using h13
  -- Helper: check splicing [y₁, y₂, y₃] (a permutation of T) between S.take (a + p) and S.drop (a + r)
  have hsplice : ∀ (p r : ℕ) (y₁ y₂ y₃ : V),
      ∀ (_hp2 : 2 ≤ p) (_hpr : p ≤ r) (_hr2 : r + 2 ≤ q),
      ({y₁, y₂, y₃} : Finset V) = {x₁, x₂, x₃} →
      y₁ ≠ y₂ → y₂ ≠ y₃ → y₁ ≠ y₃ →
      G.Adj y₁ y₂ → G.Adj y₂ y₃ → G.Adj y₁ y₃ →
      G.Adj (S[a + p - 2]'(by omega)) y₁ →
      G.Adj (S[a + p - 1]'(by omega)) y₁ →
      G.Adj (S[a + p - 1]'(by omega)) y₂ →
      G.Adj y₂ (S[a + r]'(by omega)) →
      G.Adj y₃ (S[a + r]'(by omega)) →
      G.Adj y₃ (S[a + r + 1]'(by omega)) →
      r - p ≥ 3 := by
    intro p r y₁ y₂ y₃ hp2 hpr hr2 hset hne12 hne23 hne13 ha12 ha23 ha13
      hl1 hl2 hl3 hr1 hr2' hr3
    by_contra hlt3
    have hy_not : ∀ y ∈ [y₁, y₂, y₃], y ∉ S := by
      intro y hy
      have : y ∈ ({x₁, x₂, x₃} : Finset V) := by rw [← hset]; simpa using hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> assumption
    let P₁ := S.take (a + p)
    let Mid := [y₁, y₂, y₃]
    let P₂ := S.drop (a + r)
    let W := P₁ ++ (Mid ++ P₂)
    have hP₁_len : P₁.length = a + p := by simp [P₁]; omega
    have hP₁_sp : SquarePath G P₁ := by have := hS.1.seg 0 (a + p); simpa [seg, P₁] using this
    have hP₂_sp : SquarePath G P₂ := by
      have := hS.1.seg (a + r) (S.length - (a + r))
      rwa [show seg S (a + r) (S.length - (a + r)) = P₂ by
        simp [seg, P₂, List.take_of_length_le]] at this
    have hMid_sp : SquarePath G Mid := by
      refine ⟨by simp [Mid, hne12, hne13, hne23], ?_, ?_⟩
      · intro i hi; have : i = 0 ∨ i = 1 := by simp [Mid] at hi; omega
        rcases this with rfl | rfl
        · simpa [Mid] using ha12
        · simpa [Mid] using ha23
      · intro i hi; have : i = 0 := by simp [Mid] at hi; omega
        subst this; simpa [Mid] using ha13
    have hMidP₂ : SquarePath G (Mid ++ P₂) := by
      apply SquarePath.append hMid_sp hP₂_sp
      · intro v hv1 hv2; exact hy_not v hv1 (List.mem_of_mem_drop hv2)
      · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]; exact hr2'
      · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]; exact hr1
      · intro _ _; simp only [Mid, P₂, List.getElem_drop]; simpa [Nat.add_assoc] using hr3
    have hW_sp : SquarePath G W := by
      apply SquarePath.append hP₁_sp hMidP₂
      · intro v hv1 hv2
        simp only [List.mem_append] at hv2
        rcases hv2 with hvM | hvP₂
        · exact hy_not v hvM (List.mem_of_mem_take hv1)
        · obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hv1
          obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hvP₂
          simp only [P₁, List.length_take, List.getElem_take] at hi1 h1
          simp only [P₂, List.length_drop, List.getElem_drop] at hi2 h2
          have := (List.nodup_iff_injective_getElem.mp hS.1.1)
            (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a + r + i2, by omega⟩) (h1.trans h2.symm)
          simp at this; omega
      · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]; exact hl2
      · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]; exact hl1
      · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]; exact hl3
    have hW_len : W.length = S.length + 3 - (r - p) := by
      simp only [W, Mid, P₂, List.length_append, List.length_cons, List.length_nil,
        List.length_drop, hP₁_len]
      omega
    have hW_st : StartsAt W u₁ u₂ := by
      rcases hS.2.1 with ⟨hs2, h0, h1⟩
      refine ⟨by omega, ?_, ?_⟩
      · simp only [W]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h0
      · simp only [W]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h1
    have hW_en : EndsAt W v₁ v₂ := by
      rcases hS.2.2.1 with ⟨hs2, h1, h2⟩
      have hMid_len : Mid.length = 3 := rfl
      refine ⟨by omega, ?_, ?_⟩
      · simp only [W]
        rw [List.getElem_append_right (by rw [hW_len, hP₁_len]; omega),
            List.getElem_append_right (by rw [hW_len, hP₁_len, hMid_len]; omega)]
        simp only [P₂, List.getElem_drop]
        have hidx : a + r + (W.length - 2 - P₁.length - Mid.length) = S.length - 2 := by
          rw [hW_len, hP₁_len, hMid_len]; omega
        exact (by congr 1 : S[a + r + (W.length - 2 - P₁.length - Mid.length)]'(by omega) =
          S[S.length - 2]'(by omega)).trans h1
      · simp only [W]
        rw [List.getElem_append_right (by rw [hW_len, hP₁_len]; omega),
            List.getElem_append_right (by rw [hW_len, hP₁_len, hMid_len]; omega)]
        simp only [P₂, List.getElem_drop]
        have hidx : a + r + (W.length - 1 - P₁.length - Mid.length) = S.length - 1 := by
          rw [hW_len, hP₁_len, hMid_len]; omega
        exact (by congr 1 : S[a + r + (W.length - 1 - P₁.length - Mid.length)]'(by omega) =
          S[S.length - 1]'(by omega)).trans h2
    have := (hS.2.2.2 W hW_sp hW_st hW_en).length_le
    omega
  -- Check k ≥ 3 using hsplice at p = 2, r = q - 2!
  have hk3 : 3 ≤ k := by
    have hge := hsplice 2 (q - 2) x₁ x₂ x₃ (by omega) (by omega) (by omega) rfl
      h12.ne h23.ne h13.ne h12 h23 h13
      (by simpa using hL1.1.symm) (by simpa using hL1.2.symm) (by simpa using hL2.2.symm)
      (by have hEq : S[a + (q - 2)]'(by omega) = S[a + q - 2]'(by omega) := by congr 1; omega
          rw [hEq]; exact hR2.1)
      (by have hEq : S[a + (q - 2)]'(by omega) = S[a + q - 2]'(by omega) := by congr 1; omega
          rw [hEq]; exact hR3.1)
      (by have hEq : S[a + (q - 2) + 1]'(by omega) = S[a + q - 1]'(by omega) := by congr 1; omega
          rw [hEq]; exact hR3.2)
    omega
  -- (2.1): For every x ∈ {x₁, x₂, x₃} and j with 2 ≤ j ≤ k, x ~ S[a + 3*j - 2]!
  -- (Note 0-indexed: 1-indexed a_{3j-1} is 0-indexed S[a + 3*j - 2], so a_5 = S[a+4], a_8 = S[a+7]!)
  have h21 : ∀ y, y ∉ S → degList G y (seg S a q) = 2 * k + 1 →
      ∀ j, ∀ (_hj1 : 2 ≤ j), ∀ (_hj2 : j ≤ k), G.Adj y (S[a + 3 * j - 2]'(by omega)) := by
    intro y hy hdy j hj1 hj2
    have hsp1 := degList_seg_add G y hS.1.1 a (3 * j - 2) (q - (3 * j - 2))
    rw [show 3 * j - 2 + (q - (3 * j - 2)) = q by omega] at hsp1
    have hsp2 := degList_seg_add G y hS.1.1 (a + (3 * j - 2)) 1 (q - (3 * j - 1))
    rw [show 1 + (q - (3 * j - 1)) = q - (3 * j - 2) by omega] at hsp2
    have hb1 := lemma1 G hS hy (a := a) (q := 3 * j - 2) (by omega)
    have hb2 := lemma1 G hS hy (a := a + (3 * j - 2) + 1) (q := q - (3 * j - 1)) (by omega)
    rw [seg_one (by omega), degList_singleton] at hsp2
    by_contra hc
    have hc' : ¬ G.Adj y (S[a + (3 * j - 2)]'(by omega)) := by
      have hEq : S[a + (3 * j - 2)]'(by omega) = S[a + 3 * j - 2]'(by omega) := by congr 1; omega
      rwa [hEq]
    rw [ite_eq_right hc'] at hsp2
    omega
  -- (2.2): For every y ∈ {x₁, x₂, x₃} and j with 1 ≤ j ≤ k - 1:
  -- y sees at least one of S[a + 3*j - 1], S[a + 3*j]! (1-indexed a_{3j}, a_{3j+1} -> 0-indexed a+3j-1, a+3j!)
  have h22 : ∀ y, y ∉ S → degList G y (seg S a q) = 2 * k + 1 →
      ∀ j, ∀ (_hj1 : 1 ≤ j), ∀ (_hj2 : j < k),
      G.Adj y (S[a + 3 * j - 1]'(by omega)) ∨ G.Adj y (S[a + 3 * j]'(by omega)) := by
    intro y hy hdy j hj1 hj2
    have hsp1 := degList_seg_add G y hS.1.1 a (3 * j - 1) (q - (3 * j - 1))
    rw [show 3 * j - 1 + (q - (3 * j - 1)) = q by omega] at hsp1
    have hsp2 := degList_seg_add G y hS.1.1 (a + (3 * j - 1)) 2 (q - (3 * j + 1))
    rw [show 2 + (q - (3 * j + 1)) = q - (3 * j - 1) by omega] at hsp2
    have hb1 := lemma1 G hS hy (a := a) (q := 3 * j - 1) (by omega)
    have hb2 := lemma1 G hS hy (a := a + (3 * j - 1) + 2) (q := q - (3 * j + 1)) (by omega)
    have hne_j : S[a + (3 * j - 1)]'(by omega) ≠ S[a + (3 * j - 1) + 1]'(by omega) := fun h => by
      have := (List.nodup_iff_injective_getElem.mp hS.1.1)
        (a₁ := ⟨a + (3 * j - 1), by omega⟩) (a₂ := ⟨a + (3 * j - 1) + 1, by omega⟩) h
      simp at this
    rw [seg_two (by omega), degList_cons G y _ (by simp [hne_j]), degList_singleton] at hsp2
    by_contra hc; push Not at hc
    have hc1 : ¬ G.Adj y (S[a + (3 * j - 1)]'(by omega)) := by
      have hEq : S[a + (3 * j - 1)]'(by omega) = S[a + 3 * j - 1]'(by omega) := by congr 1; omega
      rw [hEq]; exact hc.1
    have hc2 : ¬ G.Adj y (S[a + (3 * j - 1) + 1]'(by omega)) := by
      have hEq : S[a + (3 * j - 1) + 1]'(by omega) = S[a + 3 * j]'(by omega) := by congr 1; omega
      rw [hEq]; exact hc.2
    rw [ite_eq_right hc1, ite_eq_right hc2] at hsp2
    omega
  -- By (2.1) at j = 2 (index a+4 = a₅) and j = 3 (index a+7 = a₈):
  have ha4_1 : G.Adj x₁ (S[a + 4]'(by omega)) := h21 x₁ hx₁ heq1 2 (by omega) (by omega)
  have ha4_2 : G.Adj x₂ (S[a + 4]'(by omega)) := h21 x₂ hx₂ heq2 2 (by omega) (by omega)
  have ha4_3 : G.Adj x₃ (S[a + 4]'(by omega)) := h21 x₃ hx₃ heq3 2 (by omega) (by omega)
  have ha7_1 : G.Adj x₁ (S[a + 7]'(by omega)) := h21 x₁ hx₁ heq1 3 (by omega) (by omega)
  have ha7_2 : G.Adj x₂ (S[a + 7]'(by omega)) := h21 x₂ hx₂ heq2 3 (by omega) (by omega)
  have ha7_3 : G.Adj x₃ (S[a + 7]'(by omega)) := h21 x₃ hx₃ heq3 3 (by omega) (by omega)
  -- Step 1: d(T, S[a+5]) = 0 (a₆ in 1-indexed)
  -- If S[a+5] ~ y₃, splice [y₁, y₂, y₃] at p = 2, r = 4 (r - p = 2 < 3)!
  have ha5_0 : ¬ G.Adj x₁ (S[a + 5]'(by omega)) ∧ ¬ G.Adj x₂ (S[a + 5]'(by omega)) ∧
      ¬ G.Adj x₃ (S[a + 5]'(by omega)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := hsplice 2 4 x₂ x₃ x₁ (by omega) (by omega) (by omega)
        (by ext v; simp; tauto) h23.ne h13.ne' h12.ne' h23 h13.symm h12.symm
        (by simpa using hL2.1.symm) (by simpa using hL2.2.symm) (by simpa using hL3.2.symm)
        ha4_3 ha4_1 h
      omega
    · intro h
      have := hsplice 2 4 x₃ x₁ x₂ (by omega) (by omega) (by omega)
        (by ext v; simp; tauto) h13.ne' h12.ne h23.ne' h13.symm h12 h23.symm
        (by simpa using hL3.1.symm) (by simpa using hL3.2.symm) (by simpa using hL1.2.symm)
        ha4_1 ha4_2 h
      omega
    · intro h
      have := hsplice 2 4 x₁ x₂ x₃ (by omega) (by omega) (by omega)
        rfl h12.ne h23.ne h13.ne h12 h23 h13
        (by simpa using hL1.1.symm) (by simpa using hL1.2.symm) (by simpa using hL2.2.symm)
        ha4_2 ha4_3 h
      omega
  -- By (2.2) at j = 2 (indices a+5, a+6 = a₆, a₇): ALL of T see S[a+6] (a₇)!
  have ha6_1 : G.Adj x₁ (S[a + 6]'(by omega)) := (h22 x₁ hx₁ heq1 2 (by omega) (by omega)).resolve_left ha5_0.1
  have ha6_2 : G.Adj x₂ (S[a + 6]'(by omega)) := (h22 x₂ hx₂ heq2 2 (by omega) (by omega)).resolve_left ha5_0.2.1
  have ha6_3 : G.Adj x₃ (S[a + 6]'(by omega)) := (h22 x₃ hx₃ heq3 2 (by omega) (by omega)).resolve_left ha5_0.2.2
  -- Step 2: d(T, S[a+3]) = 0 (a₄ in 1-indexed)
  -- If S[a+3] ~ y₁, splice [y₁, y₂, y₃] at p = 5, r = 6 (r - p = 1 < 3)!
  have ha3_0 : ¬ G.Adj x₁ (S[a + 3]'(by omega)) ∧ ¬ G.Adj x₂ (S[a + 3]'(by omega)) ∧
      ¬ G.Adj x₃ (S[a + 3]'(by omega)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := hsplice 5 6 x₁ x₂ x₃ (by omega) (by omega) (by omega)
        rfl h12.ne h23.ne h13.ne h12 h23 h13
        (by simpa using h.symm) (by simpa using ha4_1.symm) (by simpa using ha4_2.symm)
        ha6_2 ha6_3 ha7_3
      omega
    · intro h
      have := hsplice 5 6 x₂ x₃ x₁ (by omega) (by omega) (by omega)
        (by ext v; simp; tauto) h23.ne h13.ne' h12.ne' h23 h13.symm h12.symm
        (by simpa using h.symm) (by simpa using ha4_2.symm) (by simpa using ha4_3.symm)
        ha6_3 ha6_1 ha7_1
      omega
    · intro h
      have := hsplice 5 6 x₃ x₁ x₂ (by omega) (by omega) (by omega)
        (by ext v; simp; tauto) h13.ne' h12.ne h23.ne' h13.symm h12 h23.symm
        (by simpa using h.symm) (by simpa using ha4_3.symm) (by simpa using ha4_1.symm)
        ha6_1 ha6_2 ha7_2
      omega
  -- By (2.2) at j = 1 (indices a+2, a+3 = a₃, a₄): ALL of T see S[a+2] (a₃)!
  have ha2_1 : G.Adj x₁ (S[a + 2]'(by omega)) := (h22 x₁ hx₁ heq1 1 (by omega) (by omega)).resolve_right ha3_0.1
  -- Step 3 (final contradiction): replace [S[a+3], S[a+4], S[a+5]] (len 3) by
  -- [x₁, S[a+4], x₂, x₃] (len 4) -> S.take (a+3) ++ [x₁, S[a+4], x₂, x₃] ++ S.drop (a+6)!
  let P₁ := S.take (a + 3)
  let Mid := [x₁, S[a + 4]'(by omega), x₂, x₃]
  let P₂ := S.drop (a + 6)
  let W := P₁ ++ (Mid ++ P₂)
  have hP₁_len : P₁.length = a + 3 := by simp [P₁]; omega
  have hP₁_sp : SquarePath G P₁ := by have := hS.1.seg 0 (a + 3); simpa [seg, P₁] using this
  have hP₂_sp : SquarePath G P₂ := by
    have := hS.1.seg (a + 6) (S.length - (a + 6))
    rwa [show seg S (a + 6) (S.length - (a + 6)) = P₂ by
      simp [seg, P₂, List.take_of_length_le]] at this
  have hMid_sp : SquarePath G Mid := by
    have hne1a : x₁ ≠ S[a + 4]'(by omega) := fun h => hx₁ (h ▸ List.getElem_mem _)
    have hne2a : x₂ ≠ S[a + 4]'(by omega) := fun h => hx₂ (h ▸ List.getElem_mem _)
    have hne3a : x₃ ≠ S[a + 4]'(by omega) := fun h => hx₃ (h ▸ List.getElem_mem _)
    refine ⟨by simp [Mid, hne1a, hne2a.symm, hne3a.symm, h12.ne, h13.ne, h23.ne], ?_, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [Mid] at hi; omega
      rcases this with rfl | rfl | rfl
      · simpa [Mid] using ha4_1
      · simpa [Mid] using ha4_2.symm
      · simpa [Mid] using h23
    · intro i hi; have : i = 0 ∨ i = 1 := by simp [Mid] at hi; omega
      rcases this with rfl | rfl
      · simpa [Mid] using h12
      · simpa [Mid] using ha4_3.symm
  have hMidP₂ : SquarePath G (Mid ++ P₂) := by
    apply SquarePath.append hMid_sp hP₂_sp
    · intro v hv1 hv2
      simp only [Mid, List.mem_cons, List.not_mem_nil, or_false] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact hx₁ (List.mem_of_mem_drop hv2)
      · obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hv2
        simp only [P₂, List.length_drop, List.getElem_drop] at hi2 h2
        have := (List.nodup_iff_injective_getElem.mp hS.1.1)
          (a₁ := ⟨a + 4, by omega⟩) (a₂ := ⟨a + 6 + i2, by omega⟩) h2.symm
        simp at this; omega
      · exact hx₂ (List.mem_of_mem_drop hv2)
      · exact hx₃ (List.mem_of_mem_drop hv2)
    · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]; exact ha6_3
    · intro _ _; simp only [Mid, P₂, List.getElem_drop, Nat.add_zero]; exact ha6_2
    · intro _ _; simp only [Mid, P₂, List.getElem_drop]
      have hEq : S[a + 6 + 1]'(by omega) = S[a + 7]'(by omega) := by congr 1
      rw [hEq]; exact ha7_3
  have hW_sp : SquarePath G W := by
    apply SquarePath.append hP₁_sp hMidP₂
    · intro v hv1 hv2
      simp only [List.mem_append, Mid, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with (rfl | rfl | rfl | rfl) | hvP₂
      · exact hx₁ (List.mem_of_mem_take hv1)
      · obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hv1
        simp only [P₁, List.length_take, List.getElem_take] at hi1 h1
        have := (List.nodup_iff_injective_getElem.mp hS.1.1)
          (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a + 4, by omega⟩) h1
        simp at this; omega
      · exact hx₂ (List.mem_of_mem_take hv1)
      · exact hx₃ (List.mem_of_mem_take hv1)
      · obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hv1
        obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hvP₂
        simp only [P₁, List.length_take, List.getElem_take] at hi1 h1
        simp only [P₂, List.length_drop, List.getElem_drop] at hi2 h2
        have := (List.nodup_iff_injective_getElem.mp hS.1.1)
          (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨a + 6 + i2, by omega⟩) (h1.trans h2.symm)
        simp at this; omega
    · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
      exact ha2_1.symm
    · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
      exact hL1.2.symm
    · intro _ _; simp only [P₁, hP₁_len, List.getElem_take, Mid, List.cons_append]
      exact hS.1.adj_dist2 (i := a + 2) (by omega)
  have hW_len : W.length = S.length + 1 := by
    simp only [W, Mid, P₂, List.length_append, List.length_cons, List.length_nil,
      List.length_drop, hP₁_len]; omega
  have hW_st : StartsAt W u₁ u₂ := by
    rcases hS.2.1 with ⟨hs2, h0, h1⟩
    refine ⟨by omega, ?_, ?_⟩
    · simp only [W]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h0
    · simp only [W]; rw [List.getElem_append_left (by omega)]; simpa [P₁] using h1
  have hW_en : EndsAt W v₁ v₂ := by
    rcases hS.2.2.1 with ⟨hs2, h1, h2⟩
    have hMid_len : Mid.length = 4 := rfl
    refine ⟨by omega, ?_, ?_⟩
    · simp only [W]
      rw [List.getElem_append_right (by rw [hW_len, hP₁_len]; omega),
          List.getElem_append_right (by rw [hW_len, hP₁_len, hMid_len]; omega)]
      simp only [P₂, List.getElem_drop]
      have hidx : a + 6 + (W.length - 2 - P₁.length - Mid.length) = S.length - 2 := by
        rw [hW_len, hP₁_len, hMid_len]; omega
      exact (by congr 1 : S[a + 6 + (W.length - 2 - P₁.length - Mid.length)]'(by omega) =
        S[S.length - 2]'(by omega)).trans h1
    · simp only [W]
      rw [List.getElem_append_right (by rw [hW_len, hP₁_len]; omega),
          List.getElem_append_right (by rw [hW_len, hP₁_len, hMid_len]; omega)]
      simp only [P₂, List.getElem_drop]
      have hidx : a + 6 + (W.length - 1 - P₁.length - Mid.length) = S.length - 1 := by
        rw [hW_len, hP₁_len, hMid_len]; omega
      exact (by congr 1 : S[a + 6 + (W.length - 1 - P₁.length - Mid.length)]'(by omega) =
        S[S.length - 1]'(by omega)).trans h2
  have := (hS.2.2.2 W hW_sp hW_st hW_en).length_le
  omega

/-- **Fan–Kierstead Lemma 6:** If `S` is an optimal square-path of `G` and `{x₁, x₂, x₃}` is a
triangle in `G - S`, then `d(T, S) + 2 ≤ 2 * |S|`. -/
theorem lemma6 {S : List V} (hS : IsOptimal G S)
    {x₁ x₂ x₃ : V} (hx₁ : x₁ ∉ S) (hx₂ : x₂ ∉ S) (hx₃ : x₃ ∉ S)
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h13 : G.Adj x₁ x₃) :
    degTri G x₁ x₂ x₃ S.toFinset + 2 ≤ 2 * S.length := by
  -- Note: since {x₁, x₂, x₃} is a triangle, [x₁, x₂, x₃] is a square-path of length 3,
  -- so by optimality of S, S.length ≥ 3!
  have hs3 : 3 ≤ S.length := by
    have hT_sp : SquarePath G [x₁, x₂, x₃] := by
      refine ⟨by simp [h12.ne, h13.ne, h23.ne], ?_, ?_⟩
      · intro i hi; have : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases this with rfl | rfl <;> [simpa using h12; simpa using h23]
      · intro i hi; have : i = 0 := by simp at hi; omega
        subst this; simpa using h13
    have := (hS.2 [x₁, x₂, x₃] hT_sp).length_le
    simpa using this
  -- Form G' = extGraph G 4 (S.toFinset ∪ {x₁, x₂, x₃}) and S' = [inr 0, inr 1] ++ S.map inl ++ [inr 2, inr 3]
  let A : Finset V := S.toFinset ∪ {x₁, x₂, x₃}
  let G' := extGraph G 4 A
  let L₀ : List (V ⊕ Fin 4) := [Sum.inr 0, Sum.inr 1]
  let R₀ : List (V ⊕ Fin 4) := [Sum.inr 2, Sum.inr 3]
  let S' : List (V ⊕ Fin 4) := L₀ ++ S.map Sum.inl ++ R₀
  have hS'_len : S'.length = S.length + 4 := by simp [S', L₀, R₀]
  -- Reuse extGraph_4_optimal!
  have hS'_opt : IsOptimalBetween G' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) S' :=
    extGraph_4_optimal G hS hs3 Finset.subset_union_left
  have hnot_S' : ∀ y, y ∉ S → Sum.inl y ∉ S' := by
    intro y hy
    simp only [S', L₀, R₀, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro (((h | h) | ⟨v, hv, heq⟩) | (h | h))
    · simp at h
    · simp at h
    · exact hy (Sum.inl.inj heq ▸ hv)
    · simp at h
    · simp at h
  have h5 := lemma5 G' hS'_opt (hnot_S' x₁ hx₁) (hnot_S' x₂ hx₂) (hnot_S' x₃ hx₃)
    h12 h23 h13 (a := 0) (q := S'.length) (by omega) (by omega)
  rw [seg_zero_full] at h5
  have hdeg_y : ∀ y, y ∈ ({x₁, x₂, x₃} : Finset V) →
      degList G' (Sum.inl y) S' = degList G y S + 4 := by
    intro y hy
    have hyA : y ∈ A := Finset.mem_union_right _ hy
    simp only [S']
    rw [degList_append G' (Sum.inl y) (by
      intro w hw1 hw2
      simp only [List.mem_append, L₀, R₀, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hw2 with h | h <;> simp at h)]
    rw [degList_append G' (Sum.inl y) (by
      intro w hw1 hw2
      simp only [L₀, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw2 with ⟨_, _, rfl⟩; rcases hw1 with h | h <;> simp at h)]
    have hL : degList G' (Sum.inl y) L₀ = 2 := by
      simp only [L₀]; rw [degList_cons G' (Sum.inl y) _ (by simp), degList_singleton]; simp [G', extGraph, hyA]
    have hR : degList G' (Sum.inl y) R₀ = 2 := by
      simp only [R₀]; rw [degList_cons G' (Sum.inl y) _ (by simp), degList_singleton]; simp [G', extGraph, hyA]
    have hM : degList G' (Sum.inl y) (S.map Sum.inl) = degList G y S := by
      unfold degList degSet; rw [List.toFinset_map, Finset.filter_image,
        Finset.card_image_of_injective _ Sum.inl_injective]; rfl
    omega
  change degList G' (Sum.inl x₁) S' + degList G' (Sum.inl x₂) S' + degList G' (Sum.inl x₃) S' ≤
    2 * S'.length + 2 at h5
  rw [hdeg_y x₁ (by simp), hdeg_y x₂ (by simp), hdeg_y x₃ (by simp), hS'_len] at h5
  change degList G x₁ S + degList G x₂ S + degList G x₃ S + 2 ≤ 2 * S.length
  omega

/-- Convenient corollary: Lemma 1 holds for any `IsOptimal` path `S` (as long as `S.length ≥ 2`). -/
theorem lemma1_optimal {S : List V} (hS : IsOptimal G S) (hs2 : 2 ≤ S.length)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length) :
    3 * degList G x (seg S a q) ≤ 2 * q + 3 :=
  lemma1 G ⟨hS.1, ⟨hs2, rfl, rfl⟩, ⟨hs2, rfl, rfl⟩, fun T hT _ _ => hS.2 T hT⟩ hx haq

/-- Convenient corollary: Lemma 2 (left) holds for any `IsOptimal` path `S`. -/
theorem lemma2_left_optimal {S : List V} (hS : IsOptimal G S) (hs2 : 2 ≤ S.length)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length)
    (heq : 3 * degList G x (seg S a q) = 2 * q + 3) :
    (∃ hq : 2 ≤ q, G.Adj x (S[a]'(by omega)) ∧ G.Adj x (S[a + 1]'(by omega))) ∧
    (∀ ha : 1 ≤ a, ¬ G.Adj x (S[a - 1]'(by omega))) :=
  lemma2_left G ⟨hS.1, ⟨hs2, rfl, rfl⟩, ⟨hs2, rfl, rfl⟩, fun T hT _ _ => hS.2 T hT⟩ hx haq heq

/-- Convenient corollary: Lemma 2 (right) holds for any `IsOptimal` path `S`. -/
theorem lemma2_right_optimal {S : List V} (hS : IsOptimal G S) (hs2 : 2 ≤ S.length)
    {x : V} (hx : x ∉ S) {a q : ℕ} (haq : a + q ≤ S.length)
    (heq : 3 * degList G x (seg S a q) = 2 * q + 3) :
    (∃ _hq : 2 ≤ q, G.Adj x (S[a + q - 2]'(by omega)) ∧ G.Adj x (S[a + q - 1]'(by omega))) ∧
    (∀ hlt : a + q < S.length, ¬ G.Adj x (S[a + q]'(by omega))) :=
  lemma2_right G ⟨hS.1, ⟨hs2, rfl, rfl⟩, ⟨hs2, rfl, rfl⟩, fun T hT _ _ => hS.2 T hT⟩ hx haq heq

end GraphExtensions

end AignerBrandt
