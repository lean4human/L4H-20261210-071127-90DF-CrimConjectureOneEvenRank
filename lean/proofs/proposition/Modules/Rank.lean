import Mathlib.Data.Nat.Basic
namespace CR
abbrev Side := ℕ → ℕ
def Fits (a b : Side) := ∀ i j, j < a i ↔ i < b j
def dropAt (a : Side) (i k : ℕ) := if k < i then a k else a (k+1)
def cut (a : Side) (j k : ℕ) := if j < a k then a k - 1 else a k
theorem Fits.flip {a b : Side} (h : Fits a b) : Fits b a := fun i j => (h j i).symm
theorem Fits.down {a b : Side} (h : Fits a b) {i j : ℕ} (l : i ≤ j) : a j ≤ a i := by
  apply Nat.le_of_not_gt
  intro c
  have := (h i (a i)).mpr (lt_of_le_of_lt l ((h j _).mp c))
  omega
theorem Fits.row {a b : Side} (h : Fits a b) (i : ℕ) :
    Fits (dropAt a i) (cut b i) := by
  intro k j
  have := h k j
  have := h (k+1) j
  unfold dropAt cut
  split_ifs <;> omega
theorem Fits.col {a b : Side} (h : Fits a b) (i : ℕ) :
    Fits (cut a i) (dropAt b i) := (h.flip.row i).flip

def inner (a : Side) (k : ℕ) := a (k+1) - 1
variable {a b : Side}
theorem Fits.innerF (f : Fits a b) : Fits (inner a) (inner b) := by
  intro i j
  have := f (i+1) (j+1)
  unfold inner
  omega

inductive Ice : Side → Side → Prop where
  | empty {a b : Side} : a 0 = 0 → b 0 = 0 → Ice a b
  | flat {a b : Side} : 2 ≤ a 0 → 2 ≤ b 0 → a 0%2=b 0%2 →
      a 0%2=a 1%2 → b 0%2=b 1%2 → Ice a b
  | wrap {a b : Side} : 2 ≤ a 0 → 2 ≤ b 0 → a 0%2=b 0%2 →
       Ice (inner a) (inner b) → Ice a b

theorem Ice.flip (x : Ice a b) : Ice b a := by
  induction x with
  | empty u v => exact .empty v u
  | flat u v e l r => exact .flat v u e.symm r l
  | wrap u v e _ ih => exact .wrap v u e.symm ih
theorem Ice.eq (x : Ice a b) : a 0%2=b 0%2 := by cases x <;> omega

def Shot (a b : Side) :=
  (∃ i, 0 < a i ∧ Ice (dropAt a i) (cut b i)) ∨
  (∃ i, 0 < b i ∧ Ice (cut a i) (dropAt b i))
theorem Shot.flip (x : Shot a b) : Shot b a := by
  rcases x with ⟨i,l,h⟩|⟨i,l,h⟩
  · exact Or.inr ⟨i,l,h.flip⟩
  exact Or.inl ⟨i,l,h.flip⟩

theorem outer (f : Fits a b) (x : 2 ≤ a 0) (y : 2 ≤ b 0)
    (e : a 0%2 ≠ b 0%2) (l : a 0%2 = a 1%2) (r : b 0%2 ≠ b 1%2) :
    Shot a b := by
  have := f 1 0
  have := f 0 1
  have := f 1 1
  have := f.flip.down (show 0 ≤ 1 by decide)
  by_cases t : b 1 = 1
  · have := f 0 0
    have := f 1 2
    have := f 0 2
    have := f 1 1
    have := f.flip.down (show 1 ≤ 2 by decide)
    right
    refine ⟨1,by omega,Ice.wrap ?_ ?_ ?_ (Ice.empty ?_ ?_)⟩ <;>
      simp [inner,dropAt,cut] <;> (try split_ifs) <;> omega
  left
  refine ⟨b 1,(f (b 1) 0).mpr (by omega),Ice.flat ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [dropAt,cut] <;> (try split_ifs) <;> omega

theorem middle (f : Fits a b) (x : 2 ≤ a 0) (y : 2 ≤ b 0)
    (e : a 0%2 ≠ b 0%2) (l : a 0%2 = a 1%2) (r : b 0%2 = b 1%2)
    (z : 2 ≤ a 2) : Shot a b := by
  have := f 2 1
  have := f 2 0
  left
  refine ⟨2,by omega,Ice.flat ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [dropAt,cut] <;> (try split_ifs) <;> omega
private theorem cutStep (x i : ℕ) :
    (if i+1 < x then x-1 else x)-1 = if i < x-1 then x-1-1 else x-1 := by
  split <;> split <;> omega

theorem liftRow (f : Fits a b) (e : a 0%2 ≠ b 0%2) (r : b 0%2 ≠ b 1%2)
    (i : ℕ) (p : 0 < inner a i) (h : Ice (dropAt (inner a) i) (cut (inner b) i)) :
    Shot a b := by
  unfold inner at p
  have := f (i+1) 0
  have := f.down (Nat.zero_le (i+1))
  have := f 1 1
  have := f.down (show 1 ≤ i+1 by omega)
  have := f.flip.down (Nat.zero_le 1)
  have d : inner (dropAt a (i+1)) = dropAt (inner a) i := by
    funext k
    simp [inner,dropAt]
    split <;> rfl
  have c : inner (cut b (i+1)) = cut (inner b) i := by
    funext k
    exact cutStep (b (k+1)) i
  left
  refine ⟨i+1, by omega, Ice.wrap ?_ ?_ ?_ (by rw [d,c]; exact h)⟩
  all_goals simp [dropAt,cut,show i+1 < b 0 by omega]; omega

theorem thin (f : Fits a b) (x : a 0 = 1) : Shot a b := by
  have := f 0 0
  have := f 0 1
  exact Or.inr ⟨0,by omega,Ice.empty (by simp [cut,x]) (by simp [dropAt]; omega)⟩

theorem shoot {a b : Side} (f : Fits a b) (e : a 0%2 ≠ b 0%2) : Shot a b := by
  have := f 0 0
  by_cases ax : a 0 = 1
  · exact thin f ax
  by_cases byy : b 0 = 1
  · exact (thin f.flip byy).flip
  have x : 2 ≤ a 0 := by omega
  have y : 2 ≤ b 0 := by omega
  by_cases l : a 0%2 = a 1%2
  · by_cases r : b 0%2 = b 1%2
    · by_cases z : 2 ≤ a 2
      · exact middle f x y e l r z
      have := f 2 1
      have := f 1 2
      have := f 0 1
      have := f 1 0
      have := f 1 1
      exact (middle f.flip y x e.symm r l (by omega)).flip
    exact outer f x y e l r
  by_cases r : b 0%2 = b 1%2
  · exact (outer f.flip y x e.symm r l).flip
  have := f 0 1
  have := f 1 0
  have := f.down (Nat.zero_le 1)
  have := f.flip.down (Nat.zero_le 1)
  have s := shoot f.innerF (by simp [inner]; omega)
  rcases s with ⟨i,p,h⟩|⟨i,p,h⟩
  · exact liftRow f e r i p h
  exact (liftRow f.flip e.symm l i p h.flip).flip
termination_by a 0
decreasing_by simp [inner]; omega
end CR
