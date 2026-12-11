import Mathlib

-- CRIM (note.tex, Section 1): a position is a partition, encoded as a list of
-- positive parts in nonincreasing order. A move deletes one row (a part) or one
-- column of the Young diagram and joins the remaining pieces.

-- Deletion of column `j` (1-indexed): every row of length at least `j` loses
-- one cell; rows that become empty are discarded.
def crimColDel (l : List ℕ) (j : ℕ) : List ℕ :=
  (l.map fun x => if j ≤ x then x - 1 else x).filter (fun x => x ≠ 0)

-- All followers: delete any row, or delete any column `1 ≤ j ≤ λ₁`.
def crimFollowers (l : List ℕ) : List (List ℕ) :=
  ((List.range l.length).map fun i => l.eraseIdx i) ++
  ((List.range' 1 (l.foldr max 0)).map fun j => crimColDel l j)

-- Normal-play losing positions; fuel `l.sum` (number of cells) suffices since
-- every move removes at least one cell.
def crimLosingAux : ℕ → List ℕ → Prop
  | 0, _ => True
  | n + 1, l => ∀ m ∈ crimFollowers l, ¬ crimLosingAux n m

def crimLosing (l : List ℕ) : Prop := crimLosingAux l.sum l

-- A partition: positive parts in nonincreasing order.
def IsPartitionList (l : List ℕ) : Prop :=
  l.Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ l, 0 < x

-- Corollary 2: a losing position with at most four rows (r ≤ 4) or at most
-- four columns (λ₁ ≤ 4) has even rank |r - λ₁|.
def wishpool_target_prop : Prop :=
  ∀ l : List ℕ, IsPartitionList l → (l.length ≤ 4 ∨ l.headI ≤ 4) →
    crimLosing l → Even (((l.length : ℤ) - (l.headI : ℤ)).natAbs)
