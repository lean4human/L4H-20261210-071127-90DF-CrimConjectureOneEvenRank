import Diagram
import Reply
namespace CR
noncomputable section
def Measure (p : List ℕ) := p.length + (trans p).length
variable {p q : List ℕ}
theorem measureFlip (h : Valid p) : Measure (trans p) = Measure p := by
  unfold Measure
  rw [invol h,Nat.add_comm]
theorem sumBound (h : Valid p) : Measure p ≤ p.sum + 1 := by
  have aux : ∀ l : List ℕ, Valid l → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro v
      obtain ⟨_,vl,hx⟩ := validCons.mp v
      have := ih vl
      simp only [List.length_cons,List.sum_cons]
      omega
  unfold Measure
  rw [transLength]
  cases p with
  | nil => simp [atRow,crimPart]
  | cons x p =>
    have := aux p (validCons.mp h).2.1
    rw [headCons,List.sum_cons,List.length_cons]
    omega
theorem eraseBound (h : Valid p) {i : ℕ} (l : i < p.length) :
    Measure (p.eraseIdx i) < Measure p := by
  unfold Measure
  rw [transLength,transLength,eraseSide,List.length_eraseIdx_of_lt l]
  have := anti h (Nat.zero_le (0+1))
  unfold dropAt
  split <;> omega
theorem moveDown (h : Valid p) (m : q ∈ crimMoves p) :
    Valid q ∧ Measure q < Measure p := by
  rcases List.mem_append.mp m with r|c
  · obtain ⟨i,l,rfl⟩ := rowsIff.mp r
    exact ⟨eraseValid h i,eraseBound h l⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp c
  obtain ⟨i,l,rfl⟩ := rowsIff.mp hw
  have v := eraseValid (transValid h) i
  refine ⟨transValid v,?_⟩
  rw [measureFlip v,← measureFlip h]
  exact eraseBound (transValid h) l

def Cold (p : List ℕ) := Ice (atRow p) (atRow (trans p))
def Responds (p : List ℕ) := Shot (atRow p) (atRow (trans p))
theorem realise (h : Valid p) (r : Responds p) :
    ∃ q ∈ crimMoves p, Cold q := by
  rcases r with ⟨i,l,e⟩|⟨i,l,e⟩
  · refine ⟨p.eraseIdx i,List.mem_append.mpr (Or.inl (rowsIff.mpr
      ⟨i,(positive h i).mp l,rfl⟩)),?_⟩
    unfold Cold
    rwa [eraseSide,eraseOther h]
  refine ⟨trans ((trans p).eraseIdx i),List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨_,rowsIff.mpr ⟨i,(positive (transValid h) i).mp l,rfl⟩,rfl⟩)),?_⟩
  unfold Cold
  rwa [invol (eraseValid (transValid h) i),eraseOther (transValid h),invol h,eraseSide]
theorem response (h : Valid p) (e : Cold p)
    (m : q ∈ crimMoves p) : Responds q := by
  unfold Cold at e
  unfold Responds
  rcases List.mem_append.mp m with r|c
  · obtain ⟨i,l,rfl⟩ := rowsIff.mp r
    rw [eraseSide,eraseOther h]
    exact counter (diagram h) e ((positive h i).mpr l)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp c
  obtain ⟨i,l,rfl⟩ := rowsIff.mp hw
  rw [invol (eraseValid (transValid h) i),eraseOther (transValid h),invol h,eraseSide]
  exact (counter (diagram h).flip e.flip ((positive (transValid h) i).mpr l)).flip

theorem rankMove (h : Valid p) (e : atRow p 0%2 ≠ p.length%2) :
    ∃ q ∈ crimMoves p, Cold q := by
  apply realise h
  apply shoot (diagram h)
  have he := transLength (trans p)
  rw [invol h] at he
  rwa [← he]
end
end CR
