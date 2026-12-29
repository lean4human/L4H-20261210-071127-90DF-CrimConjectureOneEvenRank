import Mathlib
namespace Eval90

-- CRIM evaluator adapted from TrureTuring, Apache-2.0.
-- D5/S0/Certificates/Games/CrimGrundyRefutation.lean at 1161e97e2525bf5f234321685d4420c8c52f30a4, lines 46–158.

/-- Row lengths. -/
private abbrev crimPosition := List ℕ

/-- Remove any positive row, preserving the order of all remaining rows. -/
def crimRowMoves (p : crimPosition) : List crimPosition :=
  List.rec [] (fun n tail rest => (if n = 0 then [] else [tail]) ++ rest.map (n :: ·)) p

/-- Number of cells in column j, with columns numbered from zero. -/
def crimHeight (p : crimPosition) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun n _ rest j => (if j < n then 1 else 0) + rest j) p

/-- Conjugation lists the positive column heights in increasing column order. -/
def crimConjugate (p : crimPosition) : crimPosition :=
  ((List.range p.sum).map (crimHeight p)).filter (· != 0)

/-- Row deletion and column deletion by conjugating before and after a row deletion. -/
def crimMoves (p : crimPosition) : List crimPosition :=
  crimRowMoves p ++ (crimRowMoves (crimConjugate p)).map crimConjugate

theorem crimRowDecreases (p q : crimPosition) (h : q ∈ crimRowMoves p) : q.sum < p.sum := by
  induction p generalizing q with
  | nil => simp [crimRowMoves] at h
  | cons n p ih =>
    simp only [crimRowMoves, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨s, hs, rfl⟩
    · split_ifs at h with hn
      · simp at h
      · simp only [List.mem_singleton] at h
        subst q
        simp only [List.sum_cons]
        omega
    · simpa using Nat.add_lt_add_left (ih s hs) n

theorem crimSumIndicator (w n : ℕ) (h : n ≤ w) :
    ((List.range w).map (fun j => if j < n then 1 else 0)).sum = n := by
  induction w with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases hn : n ≤ w
    · rw [ih hn, ite_eq_right (by omega)]
      omega
    · have : n = w + 1 := by omega
      subst n
      have he : ((List.range w).map (fun j => if j < w + 1 then 1 else 0)) =
          (List.range w).map (fun _ => 1) := by
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp [show j < w + 1 by omega]
      rw [he]
      simp

theorem crimSumHeights (p : crimPosition) (w : ℕ) (h : ∀ n ∈ p, n ≤ w) :
    ((List.range w).map (crimHeight p)).sum = p.sum := by
  induction p with
  | nil => simp [crimHeight]
  | cons n p ih =>
    change ((List.range w).map (fun j => (if j < n then 1 else 0) + crimHeight p j)).sum =
      n + p.sum
    rw [List.sum_map_add, crimSumIndicator w n (h n (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

theorem crimSumNonzero (p : crimPosition) : (p.filter (· != 0)).sum = p.sum := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    by_cases hn : n = 0 <;> simp [hn, ih]

theorem crimConjugateSum (p : crimPosition) : (crimConjugate p).sum = p.sum := by
  rw [crimConjugate, crimSumNonzero]
  exact crimSumHeights p p.sum (fun n hn => List.single_le_sum (fun x _ => Nat.zero_le x) n hn)

theorem crimMoveDecreases (p q : crimPosition) (h : q ∈ crimMoves p) : q.sum < p.sum := by
  simp only [crimMoves, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨s, hs, rfl⟩
  · exact crimRowDecreases p q h
  · simpa [crimConjugateSum] using crimRowDecreases (crimConjugate p) s hs

theorem crimMissingNonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

/-- Least natural number absent from a finite set, using Mathlib finite minima. -/
def crimMex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (crimMissingNonempty s)

/-- Sprague–Grundy evaluation by well-founded recursion on the total cell count. -/
def crimGrundy : crimPosition → ℕ :=
  (measure List.sum).wf.fix fun p rec =>
    crimMex ((crimMoves p).attach.map
      (fun q => rec q.val (crimMoveDecreases p q.val q.property))).toFinset

private theorem mex_zero90 (s : Finset ℕ) : crimMex s = 0 ↔ 0 ∉ s := by
  constructor
  · intro e
    have h := Finset.min'_mem _ (crimMissingNonempty s)
    change crimMex s ∈ _ at h
    rw [e] at h
    exact (Finset.mem_sdiff.mp h).2
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Finset.min'_le
    simp [h]

theorem losing90 (p : List ℕ) :
    crimGrundy p = 0 ↔ ∀ q ∈ crimMoves p, crimGrundy q ≠ 0 := by
  unfold crimGrundy
  rw [WellFounded.fix_eq (measure List.sum).wf _ p, mex_zero90]
  simp

end Eval90
