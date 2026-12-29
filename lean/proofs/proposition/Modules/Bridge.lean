import Evaluator
import Play
namespace Eval90
variable {p q : List ℕ}
theorem rowEq (h : CR.Valid p) : crimRowMoves p = CR.crimRowMoves p := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    have v := CR.validCons.mp h
    change (if n=0 then [] else [p]) ++ (crimRowMoves p).map (n :: ·) =
      p :: (CR.crimRowMoves p).map (n :: ·)
    rw [ih v.2.1,ite_eq_right (by have := v.2.2; omega : ¬ n=0)]
    rfl

theorem heightEq (p : List ℕ) (j : ℕ) :
    crimHeight p j = (p.filter (fun x => decide (j<x))).length := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    change (if j<n then 1 else 0) + crimHeight p j = _
    by_cases e : j<n <;> simp [e,ih,Nat.add_comm]

theorem transEq (h : CR.Valid p) : crimConjugate p = CR.trans p := by
  have bd : CR.atRow p 0 ≤ p.sum := by
    cases p with
    | nil => exact Nat.le_refl 0
    | cons n p => simp [CR.headCons]
  have low : ∀ j < CR.atRow p 0, 0 < crimHeight p j := by
    intro j l
    cases p with
    | nil => exact False.elim ((Nat.not_lt_zero j) l)
    | cons n p =>
      rw [CR.headCons] at l
      change 0 < (if j<n then 1 else 0) + crimHeight p j
      simp [l]
  have high : ∀ j, CR.atRow p 0 ≤ j → crimHeight p j = 0 := by
    intro j l
    rw [heightEq,List.length_eq_zero_iff]
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have b := CR.anti h (Nat.zero_le i)
    have e : p[i] ≤ j := by simpa [CR.atRow,CR.crimPart,hi] using b.trans l
    simp [Nat.not_lt.mpr e]
  unfold crimConjugate
  rw [show p.sum = CR.atRow p 0 + (p.sum-CR.atRow p 0) by omega,
      List.range_add,List.map_append,List.filter_append]
  have z : (((List.range (p.sum-CR.atRow p 0)).map (CR.atRow p 0 + ·)).map
      (crimHeight p)).filter (· != 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    simp [high _ (Nat.le_add_right _ _)]
  rw [z,List.append_nil,List.filter_eq_self.mpr]
  · simp only [CR.trans, CR.crimConjugate, CR.atRow, funext (heightEq p)]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  simp [Nat.ne_of_gt (low i (List.mem_range.mp hi))]

theorem movesEq (h : CR.Valid p) : crimMoves p = CR.crimMoves p := by
  unfold crimMoves CR.crimMoves
  rw [rowEq h, transEq h, rowEq (CR.transValid h)]
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨i,_,rfl⟩ := CR.rowsIff.mp hx
  exact transEq (CR.eraseValid (CR.transValid h) i)

theorem zeroCold {p : List ℕ} (h : CR.Valid p) (c : CR.Cold p) : crimGrundy p = 0 := by
  apply (losing90 p).mpr
  intro q m g
  rw [movesEq h] at m
  obtain ⟨v,l⟩ := CR.moveDown h m
  obtain ⟨r,mr,cr⟩ := CR.realise v (CR.response h c m)
  obtain ⟨w,k⟩ := CR.moveDown v mr
  rw [← movesEq v] at mr
  exact (losing90 q).mp g r mr (zeroCold w cr)
termination_by CR.Measure p
decreasing_by omega

theorem result : ∀ p : List ℕ,
    (p ≠ [] ∧ (∀ n ∈ p, 1 ≤ n) ∧ p.Pairwise (fun a b => b ≤ a)) →
    crimGrundy p = 0 → Even (match p with
      | [] => 0
      | a :: xs => Nat.dist (List.length (a :: xs)) a) := by
  intro p hp hz
  have h : CR.Valid p := ⟨hp.2.2,hp.2.1⟩
  have e : CR.atRow p 0%2 = p.length%2 := by
    by_contra he
    obtain ⟨q,m,c⟩ := CR.rankMove h he
    have v := (CR.moveDown h m).1
    rw [← movesEq h] at m
    exact (losing90 p).mp hz q m (zeroCold v c)
  cases p with
  | nil => exact False.elim (hp.1 rfl)
  | cons a xs =>
    rw [CR.headCons] at e
    simp only [Nat.even_iff,Nat.dist]
    omega
end Eval90
