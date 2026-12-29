import Board
namespace CR
noncomputable section
variable {p q : List ℕ}
theorem positive (h : Valid p) (i : ℕ) : 0 < atRow p i ↔ i < p.length := by
  by_cases e : i < p.length
  · have v := h.2 _ (List.getElem_mem e)
    simp [atRow,crimPart,e,v]
  simp [atRow,crimPart,e]
theorem transLength (p : List ℕ) : (trans p).length = atRow p 0 := by
  simp [trans,crimConjugate,atRow]
theorem diagram (h : Valid p) : Fits (atRow p) (atRow (trans p)) := cell h
theorem transValid (h : Valid p) : Valid (trans p) := by
  have f := (diagram h).flip
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj l
    have := f.down (Nat.le_of_lt l)
    simpa [atRow,crimPart,hi,hj] using this
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have := (cell h 0 i).mp (by rwa [← transLength])
    simpa [atRow,crimPart,hi] using this
theorem boardExt (hp : Valid p) (hq : Valid q)
    (e : atRow p = atRow q) : p = q := by
  have leq : p.length = q.length := by
    have a := positive hp q.length
    have b := positive hq p.length
    rw [e] at a
    rw [← e] at b
    have := positive hp p.length
    have := positive hq q.length
    omega
  apply List.ext_getElem leq
  intro i hi hj
  simpa [atRow,crimPart,hi,hj] using congrFun e i
theorem Fits.unique {a b c : Side} (f : Fits a b) (g : Fits a c) : b = c := by
  funext i
  have := (f (b i) i).symm.trans (g (b i) i)
  have := (f (c i) i).symm.trans (g (c i) i)
  omega
theorem invol (h : Valid p) : trans (trans p) = p :=
  boardExt (transValid (transValid h)) h ((diagram (transValid h)).unique (diagram h).flip)
theorem eraseValid (h : Valid p) (i : ℕ) : Valid (p.eraseIdx i) := by
  have s := List.eraseIdx_sublist (l := p) (k := i)
  exact ⟨h.1.sublist s,fun x hx => h.2 x (s.subset hx)⟩
theorem eraseSide (p : List ℕ) (i : ℕ) :
    atRow (p.eraseIdx i) = dropAt (atRow p) i := by
  funext k
  induction p generalizing i k with
  | nil => simp [atRow,crimPart,dropAt]
  | cons x p ih =>
    cases i with
    | zero => simp [dropAt,atCons]
    | succ i =>
      cases k with
      | zero => simp [dropAt,headCons]
      | succ k =>
        simp only [List.eraseIdx_cons_succ,atCons,ih]
        simp [dropAt,atCons]
theorem eraseOther (h : Valid p) (i : ℕ) :
    atRow (trans (p.eraseIdx i)) = cut (atRow (trans p)) i := by
  have f := diagram (eraseValid h i)
  rw [eraseSide] at f
  exact f.unique ((diagram h).row i)
theorem rowsIff : q ∈ crimRowMoves p ↔ ∃ i, i < p.length ∧ q = p.eraseIdx i := by
  induction p generalizing q with
  | nil => simp [crimRowMoves]
  | cons x p ih =>
    change q ∈ p :: (crimRowMoves p).map (x :: ·) ↔ _
    simp only [List.mem_cons,List.mem_map,ih,List.length_cons]
    constructor
    · rintro (rfl|⟨u,⟨i,l,rfl⟩,rfl⟩)
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨i+1,by omega,rfl⟩
    · rintro ⟨_|i,l,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p.eraseIdx i,⟨i,by omega,rfl⟩,rfl⟩
end
end CR
