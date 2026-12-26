module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Core Definitions for Fan–Kierstead (1996) and Aigner–Brandt (1993)

Defines `Packs`, `SquarePath`, `CubePath`, 3-chord and 4-chord counts, optimal square-paths,
and degree helpers on `Finset` and `List`.
-/

@[expose] public section

open SimpleGraph

namespace BollobasEldridgeCatlinConjecture

variable {V : Type*}

/-- Two graphs `G₁`, `G₂` on the same finite vertex set **pack** if some permutation of the
vertices makes their edge sets disjoint. -/
def Packs (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)

end BollobasEldridgeCatlinConjecture

namespace AignerBrandt

variable {V : Type*}

/-- A square-path in `G`: a duplicate-free list where vertices at distance 1 or 2 are adjacent. -/
def SquarePath (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧
  (∀ i (h : i + 1 < S.length), G.Adj S[i] S[i + 1]) ∧
  (∀ i (h : i + 2 < S.length), G.Adj S[i] S[i + 2])

/-- A cube-path in `G`: a square-path where vertices at distance 3 are also adjacent. -/
def CubePath (G : SimpleGraph V) (P : List V) : Prop :=
  SquarePath G P ∧ (∀ i (h : i + 3 < P.length), G.Adj P[i] P[i + 3])

/-- `S` starts at the ordered edge `(a, b)`. -/
def StartsAt (S : List V) (a b : V) : Prop :=
  ∃ h : 2 ≤ S.length, S[0] = a ∧ S[1] = b

/-- `S` ends at the ordered edge `(c, d)`. -/
def EndsAt (S : List V) (c d : V) : Prop :=
  ∃ h : 2 ≤ S.length, S[S.length - 2] = c ∧ S[S.length - 1] = d

/-- Segment `S[a .. a+q-1]` of a list `S`. -/
def seg (S : List V) (a q : ℕ) : List V :=
  (S.drop a).take q

lemma seg_length {S : List V} {a q : ℕ} (h : a + q ≤ S.length) :
    (seg S a q).length = q := by
  simp only [seg, List.length_take, List.length_drop]
  omega

lemma seg_getElem {S : List V} {a q i : ℕ} (hi : i < (seg S a q).length) :
    (seg S a q)[i] = S[a + i]'(by
      simp only [seg, List.length_take, List.length_drop] at hi
      omega) := by
  simp only [seg, List.getElem_take, List.getElem_drop]

lemma seg_nodup {S : List V} (hnd : S.Nodup) (a q : ℕ) : (seg S a q).Nodup :=
  (hnd.drop).take

lemma seg_subset {S : List V} {a q : ℕ} : ∀ v ∈ seg S a q, v ∈ S := fun _ hv =>
  List.mem_of_mem_drop (List.mem_of_mem_take hv)

lemma seg_append {S : List V} (a q₁ q₂ : ℕ) :
    seg S a (q₁ + q₂) = seg S a q₁ ++ seg S (a + q₁) q₂ := by
  simp only [seg, List.take_add, List.drop_drop]

lemma seg_zero_full {S : List V} : seg S 0 S.length = S := by
  simp [seg]

lemma seg_one {S : List V} {a : ℕ} (h : a < S.length) : seg S a 1 = [S[a]] := by
  apply List.ext_getElem
  · simp [seg]; omega
  · intro i h1 h2
    have hi : i = 0 := by simp [seg] at h1; omega
    subst hi
    simp [seg]

lemma seg_two {S : List V} {a : ℕ} (h : a + 1 < S.length) :
    seg S a 2 = [S[a], S[a + 1]] := by
  apply List.ext_getElem
  · simp [seg]; omega
  · intro i h1 h2
    simp only [seg, List.length_take, List.length_drop] at h1
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [seg]

lemma SquarePath.nil (G : SimpleGraph V) : SquarePath G [] :=
  ⟨List.nodup_nil, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

lemma SquarePath.singleton (G : SimpleGraph V) (v : V) : SquarePath G [v] :=
  ⟨List.nodup_singleton v, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

lemma SquarePath.pair {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : SquarePath G [u, v] := by
  refine ⟨by simp [h.ne], ?_, fun _ h2 => absurd h2 (by simp)⟩
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simpa using h

lemma SquarePath.adj_dist1 {G : SimpleGraph V} {S : List V} (hS : SquarePath G S)
    {i : ℕ} (h : i + 1 < S.length) : G.Adj S[i] S[i + 1] :=
  hS.2.1 i h

lemma SquarePath.adj_dist2 {G : SimpleGraph V} {S : List V} (hS : SquarePath G S)
    {i : ℕ} (h : i + 2 < S.length) : G.Adj S[i] S[i + 2] :=
  hS.2.2 i h

lemma SquarePath.adj_of_dist_le_two {G : SimpleGraph V} {S : List V} (hS : SquarePath G S)
    {i j : ℕ} (hi : i < S.length) (hj : j < S.length) (hne : i ≠ j)
    (h1 : i ≤ j + 2) (h2 : j ≤ i + 2) : G.Adj S[i] S[j] := by
  by_cases hij : i < j
  · have hcases : j = i + 1 ∨ j = i + 2 := by omega
    rcases hcases with rfl | rfl
    · exact hS.2.1 i hj
    · exact hS.2.2 i hj
  · have hji : j < i := by omega
    have hcases : i = j + 1 ∨ i = j + 2 := by omega
    rcases hcases with rfl | rfl
    · exact (hS.2.1 j hi).symm
    · exact (hS.2.2 j hi).symm

lemma CubePath.adj_of_dist_le_three {G : SimpleGraph V} {P : List V} (hP : CubePath G P)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) (hne : i ≠ j)
    (h1 : i ≤ j + 3) (h2 : j ≤ i + 3) : G.Adj P[i] P[j] := by
  by_cases hij : i < j
  · have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hP.1.2.1 i hj
    · exact hP.1.2.2 i hj
    · exact hP.2 i hj
  · have hji : j < i := by omega
    have hcases : i = j + 1 ∨ i = j + 2 ∨ i = j + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (hP.1.2.1 j hi).symm
    · exact (hP.1.2.2 j hi).symm
    · exact (hP.2 j hi).symm

lemma SquarePath.reverse {G : SimpleGraph V} {S : List V} (hS : SquarePath G S) :
    SquarePath G S.reverse := by
  refine ⟨List.nodup_reverse.mpr hS.1, ?_, ?_⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : S.length - 1 - (i + 1) + 1 = S.length - 1 - i := by omega
    have h1 := hS.2.1 (S.length - 1 - (i + 1)) (by omega)
    exact (G.adj_comm _ _).mp (by simpa [hidx] using h1)
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : S.length - 1 - (i + 2) + 2 = S.length - 1 - i := by omega
    have h2 := hS.2.2 (S.length - 1 - (i + 2)) (by omega)
    exact (G.adj_comm _ _).mp (by simpa [hidx] using h2)

lemma CubePath.reverse {G : SimpleGraph V} {P : List V} (hP : CubePath G P) :
    CubePath G P.reverse := by
  refine ⟨hP.1.reverse, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hidx : P.length - 1 - (i + 3) + 3 = P.length - 1 - i := by omega
  have h3 := hP.2 (P.length - 1 - (i + 3)) (by omega)
  exact (G.adj_comm _ _).mp (by simpa [hidx] using h3)

lemma SquarePath.seg {G : SimpleGraph V} {S : List V} (hS : SquarePath G S) (a q : ℕ) :
    SquarePath G (AignerBrandt.seg S a q) := by
  refine ⟨seg_nodup hS.1 a q, ?_, ?_⟩
  · intro i hi
    rw [seg_getElem, seg_getElem]
    have hlen : a + i + 1 < S.length := by
      simp only [AignerBrandt.seg, List.length_take, List.length_drop] at hi; omega
    have h1 := hS.2.1 (a + i) hlen
    have : a + (i + 1) = a + i + 1 := by omega
    simpa [this] using h1
  · intro i hi
    rw [seg_getElem, seg_getElem]
    have hlen : a + i + 2 < S.length := by
      simp only [AignerBrandt.seg, List.length_take, List.length_drop] at hi; omega
    have h2 := hS.2.2 (a + i) hlen
    have : a + (i + 2) = a + i + 2 := by omega
    simpa [this] using h2

lemma SquarePath.append {G : SimpleGraph V} {A B : List V}
    (hA : SquarePath G A) (hB : SquarePath G B) (hdisj : A.Disjoint B)
    (h1 : ∀ (ha : 1 ≤ A.length) (hb : 1 ≤ B.length), G.Adj A[A.length - 1] B[0])
    (h2a : ∀ (ha : 2 ≤ A.length) (hb : 1 ≤ B.length), G.Adj A[A.length - 2] B[0])
    (h2b : ∀ (ha : 1 ≤ A.length) (hb : 2 ≤ B.length), G.Adj A[A.length - 1] B[1]) :
    SquarePath G (A ++ B) := by
  refine ⟨List.nodup_append.mpr ⟨hA.1, hB.1, fun a ha b hb heq => hdisj ha (heq ▸ hb)⟩, ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi
    by_cases hia : i + 1 < A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hia]
      exact hA.2.1 i hia
    · by_cases hi_eq : i + 1 = A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        convert h1 (by omega) (by omega) using 1 <;> congr 1 <;> omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hstep : i + 1 - A.length = (i - A.length) + 1 := by omega
        simpa [hstep] using hB.2.1 (i - A.length) (by omega)
  · intro i hi
    rw [List.length_append] at hi
    by_cases hia : i + 2 < A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hia]
      exact hA.2.2 i hia
    · by_cases hi_eq1 : i + 2 = A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        convert h2a (by omega) (by omega) using 1 <;> congr 1 <;> omega
      · by_cases hi_eq2 : i + 1 = A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          convert h2b (by omega) (by omega) using 1 <;> congr 1 <;> omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hstep : i + 2 - A.length = (i - A.length) + 2 := by omega
          simpa [hstep] using hB.2.2 (i - A.length) (by omega)

lemma SquarePath.cons {G : SimpleGraph V} {x : V} {B : List V}
    (hB : SquarePath G B) (hx : x ∉ B)
    (h1 : ∀ (hb : 1 ≤ B.length), G.Adj x B[0])
    (h2 : ∀ (hb : 2 ≤ B.length), G.Adj x B[1]) :
    SquarePath G (x :: B) := by
  have := SquarePath.append (SquarePath.singleton G x) hB
    (by intro v hv; simp at hv; subst hv; exact hx)
    (fun _ hb => by simpa using h1 hb)
    (fun ha _ => absurd ha (by simp))
    (fun _ hb => by simpa using h2 hb)
  simpa using this

lemma SquarePath.concat {G : SimpleGraph V} {A : List V} {x : V}
    (hA : SquarePath G A) (hx : x ∉ A)
    (h1 : ∀ (ha : 1 ≤ A.length), G.Adj A[A.length - 1] x)
    (h2 : ∀ (ha : 2 ≤ A.length), G.Adj A[A.length - 2] x) :
    SquarePath G (A ++ [x]) := by
  exact SquarePath.append hA (SquarePath.singleton G x)
    (by intro v hvA hvx; simp at hvx; subst hvx; exact hx hvA)
    (fun ha _ => by simpa using h1 ha)
    (fun ha _ => by simpa using h2 ha)
    (fun _ hb => absurd hb (by simp))

lemma SquarePath.set {G : SimpleGraph V} {S : List V} (hS : SquarePath G S)
    {k : ℕ} (hk : k < S.length) {x : V} (hx : x ∉ S)
    (hm2 : ∀ (h : 2 ≤ k), G.Adj S[k - 2] x)
    (hm1 : ∀ (h : 1 ≤ k), G.Adj S[k - 1] x)
    (hp1 : ∀ (h : k + 1 < S.length), G.Adj x S[k + 1])
    (hp2 : ∀ (h : k + 2 < S.length), G.Adj x S[k + 2]) :
    SquarePath G (S.set k x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < S.length := by simpa using i.isLt
    have hj : j.val < S.length := by simpa using j.isLt
    simp only [List.getElem_set] at hij
    by_cases hik : k = i.val <;> by_cases hjk : k = j.val
    · ext; omega
    · simp only [hik, ↓reduceIte] at hij
      rw [ite_eq_right (by omega)] at hij
      exact absurd (hij ▸ List.getElem_mem hj) hx
    · simp only [hjk, ↓reduceIte] at hij
      rw [ite_eq_right (by omega)] at hij
      exact absurd (hij.symm ▸ List.getElem_mem hi) hx
    · rw [ite_eq_right hik, ite_eq_right hjk] at hij
      have hnd := (List.nodup_iff_injective_getElem.mp hS.1)
      have hfin := hnd (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hij
      exact Fin.ext (Fin.mk.inj hfin)
  · intro i hi
    rw [List.length_set] at hi
    simp only [List.getElem_set]
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact hp1 hi
    · by_cases hki1 : k = i + 1
      · subst hki1; rw [ite_eq_right (by omega), ite_eq_left rfl]
        have := hm1 (by omega : 1 ≤ i + 1); simpa using this
      · rw [ite_eq_right hki, ite_eq_right hki1]; exact hS.2.1 i hi
  · intro i hi
    rw [List.length_set] at hi
    simp only [List.getElem_set]
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact hp2 hi
    · by_cases hki2 : k = i + 2
      · subst hki2; rw [ite_eq_right (by omega), ite_eq_left rfl]
        have := hm2 (by omega : 2 ≤ i + 2); simpa using this
      · rw [ite_eq_right hki, ite_eq_right hki2]; exact hS.2.2 i hi

lemma StartsAt.reverse {S : List V} {a b : V} (h : StartsAt S a b) :
    EndsAt S.reverse b a := by
  rcases h with ⟨hlen, h0, h1⟩
  refine ⟨by simpa using hlen, ?_, ?_⟩
  · rw [List.getElem_reverse]
    simp only [List.length_reverse]
    have hidx : S.length - 1 - (S.length - 2) = 1 := by omega
    simpa [hidx] using h1
  · rw [List.getElem_reverse]
    simp only [List.length_reverse]
    have hidx : S.length - 1 - (S.length - 1) = 0 := by omega
    simpa [hidx] using h0

lemma EndsAt.reverse {S : List V} {c d : V} (h : EndsAt S c d) :
    StartsAt S.reverse d c := by
  rcases h with ⟨hlen, h1, h2⟩
  refine ⟨by simpa using hlen, ?_, ?_⟩
  · rw [List.getElem_reverse]
    simpa using h2
  · rw [List.getElem_reverse]
    have : S.length - 1 - 1 = S.length - 2 := by omega
    simpa [this] using h1

lemma SquarePath.map_induce {G : SimpleGraph V} {A : Set V} {P : List A}
    (hP : SquarePath (G.induce A) P) : SquarePath G (P.map Subtype.val) := by
  refine ⟨hP.1.map Subtype.val_injective, ?_, ?_⟩
  · intro i hi
    rw [List.length_map] at hi
    simpa using hP.2.1 i hi
  · intro i hi
    rw [List.length_map] at hi
    simpa using hP.2.2 i hi

lemma CubePath.of_clique {G : SimpleGraph V} {P : List V} (hnd : P.Nodup)
    (hcl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) : CubePath G P := by
  refine ⟨⟨hnd, ?_, ?_⟩, ?_⟩
  · intro i hi
    apply hcl _ (List.getElem_mem _) _ (List.getElem_mem _)
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i+1, hi⟩) heq
    simp at this
  · intro i hi
    apply hcl _ (List.getElem_mem _) _ (List.getElem_mem _)
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i+2, hi⟩) heq
    simp at this
  · intro i hi
    apply hcl _ (List.getElem_mem _) _ (List.getElem_mem _)
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i+3, hi⟩) heq
    simp at this

/-! ### 3-chords, 4-chords, and Optimality -/

section Chords
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of 3-chords in a list `S`. -/
def num3Chords (S : List V) : ℕ :=
  ((Finset.range S.length).filter (fun i =>
    if h : i + 3 < S.length then G.Adj S[i] S[i + 3] else False)).card

/-- Number of 4-chords in a list `S`. -/
def num4Chords (S : List V) : ℕ :=
  ((Finset.range S.length).filter (fun i =>
    if h : i + 4 < S.length then G.Adj S[i] S[i + 4] else False)).card

lemma num3Chords_le_length (S : List V) : num3Chords G S ≤ S.length := by
  unfold num3Chords
  calc _ ≤ (Finset.range S.length).card := Finset.card_filter_le _ _
    _ = S.length := Finset.card_range _

lemma num4Chords_le_length (S : List V) : num4Chords G S ≤ S.length := by
  unfold num4Chords
  calc _ ≤ (Finset.range S.length).card := Finset.card_filter_le _ _
    _ = S.length := Finset.card_range _

lemma num3Chords_reverse (S : List V) : num3Chords G S.reverse = num3Chords G S := by
  unfold num3Chords
  apply Finset.card_bij (fun i _ => S.length - 4 - i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi ⊢
    rcases hi with ⟨_, h⟩
    split_ifs at h with h3
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left (by omega)]
    rw [List.getElem_reverse, List.getElem_reverse] at h
    have hidx1 : S.length - 1 - (i + 3) = S.length - 4 - i := by omega
    have hidx2 : S.length - 1 - i = S.length - 4 - i + 3 := by omega
    exact (G.adj_comm _ _).mp (by simpa [hidx1, hidx2] using h)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi₁ hi₂
    have h1 : i₁ + 3 < S.length := by by_contra hc; simp [hc] at hi₁
    have h2 : i₂ + 3 < S.length := by by_contra hc; simp [hc] at hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨_, h⟩
    split_ifs at h with h3
    refine ⟨S.length - 4 - j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse]
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left (by omega), List.getElem_reverse, List.getElem_reverse]
    have hidx1 : S.length - 1 - (S.length - 4 - j) = j + 3 := by omega
    have hidx2 : S.length - 1 - (S.length - 4 - j + 3) = j := by omega
    exact (G.adj_comm _ _).mp (by simpa [hidx1, hidx2] using h)

lemma num4Chords_reverse (S : List V) : num4Chords G S.reverse = num4Chords G S := by
  unfold num4Chords
  apply Finset.card_bij (fun i _ => S.length - 5 - i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi ⊢
    rcases hi with ⟨_, h⟩
    split_ifs at h with h4
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left (by omega)]
    rw [List.getElem_reverse, List.getElem_reverse] at h
    have hidx1 : S.length - 1 - (i + 4) = S.length - 5 - i := by omega
    have hidx2 : S.length - 1 - i = S.length - 5 - i + 4 := by omega
    exact (G.adj_comm _ _).mp (by simpa [hidx1, hidx2] using h)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi₁ hi₂
    have h1 : i₁ + 4 < S.length := by by_contra hc; simp [hc] at hi₁
    have h2 : i₂ + 4 < S.length := by by_contra hc; simp [hc] at hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨_, h⟩
    split_ifs at h with h4
    refine ⟨S.length - 5 - j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse]
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left (by omega), List.getElem_reverse, List.getElem_reverse]
    have hidx1 : S.length - 1 - (S.length - 5 - j) = j + 4 := by omega
    have hidx2 : S.length - 1 - (S.length - 5 - j + 4) = j := by omega
    exact (G.adj_comm _ _).mp (by simpa [hidx1, hidx2] using h)

/-- General point-update balance for `d`-chords when replacing `S[k]` by `x`. -/
lemma numKChords_set_balance (d : ℕ) (hd : 1 ≤ d) (S : List V) {k : ℕ} (hk : k < S.length)
    (x : V) :
    ((Finset.range (S.set k x).length).filter (fun i =>
      if h : i + d < (S.set k x).length then G.Adj (S.set k x)[i] (S.set k x)[i + d]
      else False)).card +
    (if h : d ≤ k then if G.Adj S[k - d] S[k] then 1 else 0 else 0) +
    (if h : k + d < S.length then if G.Adj S[k] S[k + d] then 1 else 0 else 0) =
    ((Finset.range S.length).filter (fun i =>
      if h : i + d < S.length then G.Adj S[i] S[i + d] else False)).card +
    (if h : d ≤ k then if G.Adj S[k - d] x then 1 else 0 else 0) +
    (if h : k + d < S.length then if G.Adj x S[k + d] then 1 else 0 else 0) := by
  let fNew : ℕ → ℕ := fun i =>
    if h : i + d < S.length then
      if G.Adj ((S.set k x)[i]'(by rw [List.length_set]; omega))
               ((S.set k x)[i + d]'(by rw [List.length_set]; omega)) then 1 else 0
    else 0
  let fOld : ℕ → ℕ := fun i =>
    if h : i + d < S.length then if G.Adj S[i] S[i + d] then 1 else 0 else 0
  have hL : ((Finset.range (S.set k x).length).filter (fun i =>
      if h : i + d < (S.set k x).length then G.Adj (S.set k x)[i] (S.set k x)[i + d]
      else False)).card = ∑ i ∈ Finset.range S.length, fNew i := by
    rw [Finset.card_filter]
    apply Finset.sum_congr (by rw [List.length_set])
    intro i _
    dsimp [fNew]
    by_cases h1 : i + d < S.length
    · have h1' : i + d < (S.set k x).length := by rw [List.length_set]; exact h1
      simp only [h1, h1', ↓reduceDIte]
    · have h1' : ¬ i + d < (S.set k x).length := by rw [List.length_set]; exact h1
      simp only [h1, h1', ↓reduceDIte, ↓reduceIte]
  have hR : ((Finset.range S.length).filter (fun i =>
      if h : i + d < S.length then G.Adj S[i] S[i + d] else False)).card =
      ∑ i ∈ Finset.range S.length, fOld i := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [fOld]
    by_cases h1 : i + d < S.length <;> simp only [h1, ↓reduceDIte, ↓reduceIte]
  rw [hL, hR]
  have hf_ne : ∀ i, k ≠ i → k ≠ i + d → fNew i = fOld i := by
    intro i hne1 hne2
    dsimp [fNew, fOld]
    by_cases h1 : i + d < S.length
    · simp only [h1, ↓reduceDIte, List.getElem_set_of_ne hne1, List.getElem_set_of_ne hne2]
    · simp only [h1, ↓reduceDIte]
  have hf_k_new : fNew k =
      if h : k + d < S.length then if G.Adj x S[k + d] then 1 else 0 else 0 := by
    dsimp [fNew]
    by_cases h1 : k + d < S.length
    · simp only [h1, ↓reduceDIte, List.getElem_set_self,
        List.getElem_set_of_ne (by omega : k ≠ k + d)]
    · simp only [h1, ↓reduceDIte]
  have hf_k_old : fOld k =
      if h : k + d < S.length then if G.Adj S[k] S[k + d] then 1 else 0 else 0 := rfl
  have hk_mem : k ∈ Finset.range S.length := Finset.mem_range.mpr hk
  by_cases hdk : d ≤ k
  · have hkd_mem : k - d ∈ (Finset.range S.length).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hsplit : ∀ (f : ℕ → ℕ),
        ∑ i ∈ Finset.range S.length, f i =
        (∑ i ∈ ((Finset.range S.length).erase k).erase (k - d), f i) + f (k - d) + f k := fun f => by
      rw [← Finset.sum_erase_add _ _ hk_mem, ← Finset.sum_erase_add _ _ hkd_mem]
    rw [hsplit fNew, hsplit fOld]
    have hrest : ∑ i ∈ ((Finset.range S.length).erase k).erase (k - d), fNew i =
        ∑ i ∈ ((Finset.range S.length).erase k).erase (k - d), fOld i :=
      Finset.sum_congr rfl (fun i hi => by
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        exact hf_ne i (by omega) (by omega))
    have h_kd_new : fNew (k - d) = if G.Adj S[k - d] x then 1 else 0 := by
      dsimp [fNew]
      have h1 : k - d + d < S.length := by omega
      have h2 : k - d + d = k := by omega
      simp only [h1, ↓reduceDIte, List.getElem_set_of_ne (by omega : k ≠ k - d)]
      simp only [h2, List.getElem_set_self]
    have h_kd_old : fOld (k - d) = if G.Adj S[k - d] S[k] then 1 else 0 := by
      dsimp [fOld]
      have h2 : k - d + d = k := by omega
      simp only [h2, hk, ↓reduceDIte]
    rw [hrest, h_kd_new, h_kd_old, hf_k_new, hf_k_old]
    simp only [hdk, ↓reduceDIte]
    omega
  · have hsplit : ∀ (f : ℕ → ℕ),
        ∑ i ∈ Finset.range S.length, f i =
        (∑ i ∈ (Finset.range S.length).erase k, f i) + f k := fun f =>
      (Finset.sum_erase_add _ _ hk_mem).symm
    rw [hsplit fNew, hsplit fOld]
    have hrest : ∑ i ∈ (Finset.range S.length).erase k, fNew i =
        ∑ i ∈ (Finset.range S.length).erase k, fOld i :=
      Finset.sum_congr rfl (fun i hi => by
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        exact hf_ne i (by omega) (by omega))
    rw [hrest, hf_k_new, hf_k_old]
    simp only [hdk, ↓reduceDIte]
    omega

lemma num3Chords_set (S : List V) {k : ℕ} (hk : k < S.length) (x : V) :
    num3Chords G (S.set k x) +
    (if h : 3 ≤ k then if G.Adj S[k - 3] S[k] then 1 else 0 else 0) +
    (if h : k + 3 < S.length then if G.Adj S[k] S[k + 3] then 1 else 0 else 0) =
    num3Chords G S +
    (if h : 3 ≤ k then if G.Adj S[k - 3] x then 1 else 0 else 0) +
    (if h : k + 3 < S.length then if G.Adj x S[k + 3] then 1 else 0 else 0) :=
  numKChords_set_balance G 3 (by omega) S hk x

lemma num4Chords_set (S : List V) {k : ℕ} (hk : k < S.length) (x : V) :
    num4Chords G (S.set k x) +
    (if h : 4 ≤ k then if G.Adj S[k - 4] S[k] then 1 else 0 else 0) +
    (if h : k + 4 < S.length then if G.Adj S[k] S[k + 4] then 1 else 0 else 0) =
    num4Chords G S +
    (if h : 4 ≤ k then if G.Adj S[k - 4] x then 1 else 0 else 0) +
    (if h : k + 4 < S.length then if G.Adj x S[k + 4] then 1 else 0 else 0) :=
  numKChords_set_balance G 4 (by omega) S hk x

/-- Lexicographic comparison `(length, num3Chords, num4Chords)`. -/
def ScoreLe (T S : List V) : Prop :=
  T.length < S.length ∨
  (T.length = S.length ∧ (num3Chords G T < num3Chords G S ∨
    (num3Chords G T = num3Chords G S ∧ num4Chords G T ≤ num4Chords G S)))

lemma ScoreLe.length_le {T S : List V} (h : ScoreLe G T S) : T.length ≤ S.length := by
  rcases h with h | ⟨h, _⟩ <;> omega

lemma ScoreLe.num3_le {T S : List V} (h : ScoreLe G T S) (hlen : T.length = S.length) :
    num3Chords G T ≤ num3Chords G S := by
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩ <;> omega

lemma ScoreLe.num4_le {T S : List V} (h : ScoreLe G T S) (hlen : T.length = S.length)
    (h3 : num3Chords G T = num3Chords G S) : num4Chords G T ≤ num4Chords G S := by
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> omega

lemma ScoreLe.reverse_iff (T S : List V) :
    ScoreLe G T.reverse S.reverse ↔ ScoreLe G T S := by
  simp [ScoreLe, num3Chords_reverse, num4Chords_reverse]

/-- An optimal square-path of `G`. -/
def IsOptimal (S : List V) : Prop :=
  SquarePath G S ∧ ∀ T, SquarePath G T → ScoreLe G T S

/-- An optimal square-path of `G` starting at ordered edge `a b`. -/
def IsOptimalFrom (a b : V) (S : List V) : Prop :=
  SquarePath G S ∧ StartsAt S a b ∧ ∀ T, SquarePath G T → StartsAt T a b → ScoreLe G T S

/-- An optimal square-path of `G` starting at `a b` and ending at `c d`. -/
def IsOptimalBetween (a b c d : V) (S : List V) : Prop :=
  SquarePath G S ∧ StartsAt S a b ∧ EndsAt S c d ∧
  ∀ T, SquarePath G T → StartsAt T a b → EndsAt T c d → ScoreLe G T S

lemma IsOptimal.reverse {S : List V} (hS : IsOptimal G S) : IsOptimal G S.reverse := by
  refine ⟨hS.1.reverse, fun T hT => ?_⟩
  have := hS.2 T.reverse hT.reverse
  rwa [← ScoreLe.reverse_iff G T.reverse S, List.reverse_reverse] at this

lemma IsOptimalBetween.reverse {a b c d : V} {S : List V}
    (hS : IsOptimalBetween G a b c d S) : IsOptimalBetween G d c b a S.reverse := by
  refine ⟨hS.1.reverse, hS.2.2.1.reverse, hS.2.1.reverse, fun T hT hs he => ?_⟩
  have h1 := hS.2.2.2 T.reverse hT.reverse he.reverse hs.reverse
  rwa [← ScoreLe.reverse_iff G T.reverse S, List.reverse_reverse] at h1

lemma exists_optimal_of_pred [Fintype V] [DecidableEq V] (P : List V → Prop)
    (hP : ∃ S, SquarePath G S ∧ P S) :
    ∃ S, SquarePath G S ∧ P S ∧ ∀ T, SquarePath G T → P T → ScoreLe G T S := by
  let n := Fintype.card V
  let M := n + 1
  let score : List V → ℕ := fun L =>
    L.length * M * M + num3Chords G L * M + num4Chords G L
  have hbound : ∀ L, SquarePath G L → score L ≤ n * M * M + n * M + n := by
    intro L hL
    have hlen : L.length ≤ n := hL.1.length_le_card
    have h3 : num3Chords G L ≤ n := (num3Chords_le_length G L).trans hlen
    have h4 : num4Chords G L ≤ n := (num4Chords_le_length G L).trans hlen
    dsimp [score]
    have h1 : L.length * M * M ≤ n * M * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_right M hlen)
    have h2 : num3Chords G L * M ≤ n * M := Nat.mul_le_mul_right M h3
    omega
  classical
  let K := n * M * M + n * M + n + 1
  let vals := (Finset.range K).filter (fun s => ∃ L, SquarePath G L ∧ P L ∧ score L = s)
  have hne : vals.Nonempty := by
    rcases hP with ⟨S₀, hS₀, hPS₀⟩
    refine ⟨score S₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, S₀, hS₀, hPS₀, rfl⟩⟩
    have := hbound S₀ hS₀; omega
  obtain ⟨smax, hsmax_mem, hsmax_ge⟩ := vals.exists_max_image id hne
  rcases (Finset.mem_filter.mp hsmax_mem).2 with ⟨S, hS, hPS, hSsc⟩
  refine ⟨S, hS, hPS, fun T hT hPT => ?_⟩
  have hTmem : score T ∈ vals :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound T hT; omega), T, hT, hPT, rfl⟩
  have hle : score T ≤ score S := hSsc ▸ hsmax_ge (score T) hTmem
  have hT3 : num3Chords G T < M := Nat.lt_succ_of_le ((num3Chords_le_length G T).trans hT.1.length_le_card)
  have hT4 : num4Chords G T < M := Nat.lt_succ_of_le ((num4Chords_le_length G T).trans hT.1.length_le_card)
  have hS3 : num3Chords G S < M := Nat.lt_succ_of_le ((num3Chords_le_length G S).trans hS.1.length_le_card)
  have hS4 : num4Chords G S < M := Nat.lt_succ_of_le ((num4Chords_le_length G S).trans hS.1.length_le_card)
  dsimp [score] at hle
  unfold ScoreLe
  by_cases h1 : T.length < S.length
  · exact Or.inl h1
  · by_cases h1' : S.length < T.length
    · exfalso
      have hmul : (S.length + 1) * M * M ≤ T.length * M * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_right M h1')
      have hexp : (S.length + 1) * M * M = S.length * M * M + M * M := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hS_small : num3Chords G S * M + num4Chords G S < M * M := by
        have hstep : (num3Chords G S + 1) * M ≤ M * M := Nat.mul_le_mul_right M hS3
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      omega
    · have hlen_eq : T.length = S.length := by omega
      right; refine ⟨hlen_eq, ?_⟩
      rw [hlen_eq] at hle
      have hle2 : num3Chords G T * M + num4Chords G T ≤ num3Chords G S * M + num4Chords G S := by omega
      by_cases h2 : num3Chords G T < num3Chords G S
      · exact Or.inl h2
      · by_cases h2' : num3Chords G S < num3Chords G T
        · exfalso
          have hmul : (num3Chords G S + 1) * M ≤ num3Chords G T * M := Nat.mul_le_mul_right M h2'
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · have h3eq : num3Chords G T = num3Chords G S := by omega
          right; refine ⟨h3eq, ?_⟩
          rw [h3eq] at hle2; omega

lemma exists_optimal [Fintype V] [DecidableEq V] : ∃ S, IsOptimal G S := by
  obtain ⟨S, hS, _, hopt⟩ := exists_optimal_of_pred G (fun _ => True) ⟨[], SquarePath.nil G, trivial⟩
  exact ⟨S, hS, fun T hT => hopt T hT trivial⟩

lemma exists_optimalFrom [Fintype V] [DecidableEq V] {a b : V} (hab : G.Adj a b) :
    ∃ S, IsOptimalFrom G a b S := by
  obtain ⟨S, hS, hs, hopt⟩ := exists_optimal_of_pred G (fun L => StartsAt L a b)
    ⟨[a, b], SquarePath.pair hab, ⟨by simp, rfl, rfl⟩⟩
  exact ⟨S, hS, hs, hopt⟩

end Chords

/-! ### Degree Helpers on `Finset` and `List` -/

section Degrees
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Number of neighbors of `x` in `A`. -/
def degSet (x : V) (A : Finset V) : ℕ :=
  (A.filter (G.Adj x)).card

/-- Number of neighbors of `x` in a list `L` (counted as a `Finset`). -/
def degList (x : V) (L : List V) : ℕ :=
  degSet G x L.toFinset

/-- Sum of degrees of `x` and `y` into `A`. -/
def degEdge (x y : V) (A : Finset V) : ℕ :=
  degSet G x A + degSet G y A

/-- Sum of degrees of `x, y, z` into `A`. -/
def degTri (x y z : V) (A : Finset V) : ℕ :=
  degSet G x A + degSet G y A + degSet G z A

/-- Common neighbors of `x` and `y` in `A`. -/
def commonNbrs (x y : V) (A : Finset V) : Finset V :=
  A.filter (fun v => G.Adj x v ∧ G.Adj y v)

omit [DecidableEq V] in
lemma degSet_le_card (x : V) (A : Finset V) : degSet G x A ≤ A.card :=
  Finset.card_filter_le _ _

lemma degSet_le_card_sub_one {x : V} {A : Finset V} (hx : x ∈ A) :
    degSet G x A ≤ A.card - 1 := by
  unfold degSet
  have hsub : A.filter (G.Adj x) ⊆ A.erase x := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_erase] at hv ⊢
    exact ⟨hv.2.ne', hv.1⟩
  calc (A.filter (G.Adj x)).card ≤ (A.erase x).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem hx

omit [DecidableEq V] in
lemma degSet_empty (x : V) : degSet G x ∅ = 0 := by simp [degSet]

omit [DecidableEq V] in
lemma degSet_singleton (x y : V) :
    degSet G x {y} = if G.Adj x y then 1 else 0 := by
  unfold degSet
  by_cases h : G.Adj x y
  · rw [ite_eq_left h, Finset.filter_singleton, ite_eq_left h, Finset.card_singleton]
  · rw [ite_eq_right h, Finset.filter_singleton, ite_eq_right h, Finset.card_empty]

lemma degSet_union_disjoint (x : V) {A B : Finset V} (h : Disjoint A B) :
    degSet G x (A ∪ B) = degSet G x A + degSet G x B := by
  unfold degSet
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma degSet_sdiff (x : V) {A B : Finset V} (h : B ⊆ A) :
    degSet G x (A \ B) + degSet G x B = degSet G x A := by
  rw [← degSet_union_disjoint G x disjoint_sdiff_self_left, Finset.sdiff_union_of_subset h]

omit [DecidableEq V] in
lemma degSet_univ [Fintype V] (x : V) : degSet G x Finset.univ = G.degree x := by
  unfold degSet SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
  congr 1; ext v; simp

lemma degSet_compl_add [Fintype V] (x : V) (A : Finset V) :
    degSet G x A + degSet G x Aᶜ = G.degree x := by
  rw [← degSet_union_disjoint G x disjoint_compl_right, Finset.union_compl, degSet_univ]

lemma degEdge_union_disjoint (x y : V) {A B : Finset V} (h : Disjoint A B) :
    degEdge G x y (A ∪ B) = degEdge G x y A + degEdge G x y B := by
  unfold degEdge
  rw [degSet_union_disjoint G x h, degSet_union_disjoint G y h]
  omega

lemma degEdge_compl_add [Fintype V] (x y : V) (A : Finset V) :
    degEdge G x y A + degEdge G x y Aᶜ = G.degree x + G.degree y := by
  unfold degEdge
  have hx := degSet_compl_add G x A
  have hy := degSet_compl_add G y A
  omega

lemma degEdge_le_add_commonNbrs (x y : V) (A : Finset V) :
    degEdge G x y A ≤ A.card + (commonNbrs G x y A).card := by
  unfold degEdge degSet commonNbrs
  have h1 : A.filter (fun v => G.Adj x v ∧ G.Adj y v) = A.filter (G.Adj x) ∩ A.filter (G.Adj y) := by
    ext v; simp [and_assoc, and_left_comm]
  rw [h1, ← Finset.card_union_add_card_inter]
  have hsub : A.filter (G.Adj x) ∪ A.filter (G.Adj y) ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  omega

lemma degList_reverse (x : V) (L : List V) : degList G x L.reverse = degList G x L := by
  simp [degList]

lemma degList_append (x : V) {A B : List V} (h : A.Disjoint B) :
    degList G x (A ++ B) = degList G x A + degList G x B := by
  unfold degList
  rw [List.toFinset_append]
  apply degSet_union_disjoint
  rw [Finset.disjoint_left]
  intro v hvA hvB
  exact h (List.mem_toFinset.mp hvA) (List.mem_toFinset.mp hvB)

lemma degList_eq_card_range (x : V) {L : List V} (hnd : L.Nodup) :
    degList G x L = ((Finset.range L.length).filter (fun i =>
      if h : i < L.length then G.Adj x L[i] else False)).card := by
  unfold degList degSet
  symm
  apply Finset.card_bij (fun i hi => L[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hi ⊢
    rcases hi with ⟨hlt, hadj⟩
    rw [dite_eq_left hlt] at hadj
    exact ⟨List.getElem_mem hlt, hadj⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq
    exact congrArg Fin.val this
  · intro v hv
    simp only [Finset.mem_filter, List.mem_toFinset] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, by rw [dite_eq_left hi]; exact hv.2⟩

lemma degList_le_length (x : V) (L : List V) : degList G x L ≤ L.length := by
  unfold degList
  exact (degSet_le_card G x L.toFinset).trans (List.toFinset_card_le L)

lemma degList_seg_add (x : V) {S : List V} (hnd : S.Nodup) (a q₁ q₂ : ℕ) :
    degList G x (seg S a (q₁ + q₂)) = degList G x (seg S a q₁) + degList G x (seg S (a + q₁) q₂) := by
  rw [seg_append]
  apply degList_append
  have hnd' : (seg S a q₁ ++ seg S (a + q₁) q₂).Nodup := by
    rw [← seg_append]; exact seg_nodup hnd a (q₁ + q₂)
  intro v hv1 hv2
  exact (List.nodup_append.mp hnd').2.2 v hv1 v hv2 rfl

lemma degList_nil (x : V) : degList G x [] = 0 := by simp [degList, degSet]

lemma degList_singleton (x y : V) : degList G x [y] = if G.Adj x y then 1 else 0 := by
  simp [degList, degSet_singleton]

lemma degList_cons (x y : V) {L : List V} (hy : y ∉ L) :
    degList G x (y :: L) = (if G.Adj x y then 1 else 0) + degList G x L := by
  have := degList_append G x (A := [y]) (B := L) (by intro v hv; simp at hv; subst hv; exact hy)
  simpa [degList_singleton] using this

end Degrees

end AignerBrandt
