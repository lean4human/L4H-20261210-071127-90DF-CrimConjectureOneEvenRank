import Mathlib.Data.List.Basic
import Mathlib.Tactic.Tauto
import Rank
namespace CR
noncomputable section

def crimIsPartition (p : List ℕ) : Prop :=
  p.Pairwise (fun a b => b ≤ a) ∧ ∀ a ∈ p, 0 < a

-- Coordinates are numbered from zero, with absent parts equal to zero.
def crimPart (p : List ℕ) (i : ℕ) : ℕ :=
  (p[i]?).getD 0

def crimConjugate (p : List ℕ) : List ℕ :=
  (List.range (crimPart p 0)).map
    (fun j => (p.filter (fun a => decide (j < a))).length)

def crimParitySelfConjugate (p : List ℕ) : Prop :=
  ∀ i : ℕ, crimPart p i % 2 = crimPart (crimConjugate p) i % 2

-- A row move deletes one part.
def crimRowMoves (p : List ℕ) : List (List ℕ) :=
  List.rec [] (fun a tail rest => tail :: rest.map (a :: ·)) p

def crimMoves (p : List ℕ) : List (List ℕ) :=
  crimRowMoves p ++ (crimRowMoves (crimConjugate p)).map crimConjugate

abbrev atRow := crimPart
abbrev trans := crimConjugate
abbrev Valid := crimIsPartition
theorem atCons (x : ℕ) (p : List ℕ) (i : ℕ) :
    atRow (x :: p) (i+1) = atRow p i := rfl
theorem headCons (x : ℕ) (p : List ℕ) : atRow (x :: p) 0 = x := rfl
theorem validCons {x : ℕ} {p : List ℕ} : Valid (x :: p) ↔
    (∀ y ∈ p, y ≤ x) ∧ Valid p ∧ 0 < x := by
  simp only [Valid,crimIsPartition,List.pairwise_cons,List.forall_mem_cons]
  tauto
theorem atBound {p : List ℕ} {x : ℕ} (h : ∀ y ∈ p, y ≤ x) (i : ℕ) :
    atRow p i ≤ x := by
  unfold atRow crimPart
  by_cases hi : i < p.length
  · simpa [hi] using h p[i] (List.getElem_mem hi)
  simp [List.getElem?_eq_none (by omega : p.length ≤ i)]
theorem anti {p : List ℕ} (h : Valid p) : ∀ ⦃i j : ℕ⦄, i ≤ j → atRow p j ≤ atRow p i := by
  induction p with
  | nil => intro i j _; simp [atRow,crimPart]
  | cons x p ih =>
    obtain ⟨b,v,_⟩ := validCons.mp h
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact atBound b j
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih v (Nat.le_of_succ_le_succ hij)
theorem cell {p : List ℕ} (h : Valid p) (i j : ℕ) :
    j < atRow p i ↔ i < atRow (trans p) j := by
  have count : ∀ q : List ℕ, Valid q →
      ∀ k, j < atRow q k ↔ k < (q.filter (fun a => decide (j < a))).length := by
    intro q
    induction q with
    | nil => simp [atRow,crimPart]
    | cons x q ih =>
      intro v k
      obtain ⟨b,vq,_⟩ := validCons.mp v
      by_cases hx : j < x
      · cases k with
        | zero => simp [headCons,hx]
        | succ k => simp [atCons,hx,ih vq k]
      have f : q.filter (fun a => decide (j < a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [show ¬j<a by have := b a ha; omega]
      have bd := anti v (Nat.zero_le k)
      rw [headCons] at bd
      simp [hx,f,show ¬j < atRow (x :: q) k by omega]
  by_cases hj : j < atRow p 0
  · rw [count p h i]
    have hj' : j < (List.range (crimPart p 0)).length := by simpa using hj
    unfold atRow trans crimConjugate
    change _ ↔ i < (((List.range (crimPart p 0)).map _)[j]?).getD 0
    rw [List.getElem?_eq_getElem (by simpa using hj'),List.getElem_map,List.getElem_range]
    rfl
  have bd := anti h (Nat.zero_le i)
  have he : (trans p)[j]? = none := by
    apply List.getElem?_eq_none
    simpa [trans,crimConjugate] using (show crimPart p 0 ≤ j from Nat.le_of_not_gt hj)
  have hz : atRow (trans p) j = 0 := by simp [atRow,crimPart,he]
  omega
end
end CR
