import Rank
namespace CR
variable {a b : Side}
theorem counter (f : Fits a b) (h : Ice a b) {i : ℕ} (p : 0 < a i) :
    Shot (dropAt a i) (cut b i) := by
  have pos := (f i 0).mp p
  have eq := h.eq
  by_cases z : i=0
  · subst i
    cases h with
    | empty u v => omega
    | flat u v _ l _ =>
      apply shoot (f.row 0)
      simp [dropAt,cut,show 0 < b 0 by omega]
      omega
    | wrap u v _ ih =>
      right
      refine ⟨0, by simp [cut,pos]; omega, ?_⟩
      have d : cut (dropAt a 0) 0 = inner a := by
        funext k
        simp [cut,dropAt,inner]
        omega
      have c : dropAt (cut b 0) 0 = inner b := by
        funext k
        simp [cut,dropAt,inner]
        omega
      rwa [d,c]
  apply shoot (f.row i)
  simp [dropAt,cut,show 0 < i by omega,pos]
  omega
end CR
