import Target

namespace CrimTranspose

open YoungDiagram

private def rowAt (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

private theorem rowAt_eq_zero_of_length_le {l : List ℕ} {i : ℕ} (h : l.length ≤ i) :
    rowAt l i = 0 := by simp [rowAt, List.getElem?_eq_none h]

private theorem rowAt_pos {l : List ℕ} (hl : IsPartitionList l) (i : ℕ) :
    0 < rowAt l i ↔ i < l.length := by
  by_cases hi : i < l.length
  · simpa [rowAt, List.getElem?_eq_getElem hi, hi] using hl.2 _ (List.getElem_mem hi)
  · simp [rowAt_eq_zero_of_length_le (by omega : l.length ≤ i), hi]

private theorem rowAt_head (l : List ℕ) : rowAt l 0 = l.headI := by cases l <;> rfl

private theorem width_eq_head {l : List ℕ} (h : IsPartitionList l) :
    l.foldr max 0 = l.headI := by
  cases l with
  | nil => rfl
  | cons a l =>
    have hbound := (List.pairwise_cons.mp h.1).1
    have hf : l.foldr max 0 ≤ a := by
      clear h
      induction l with
      | nil => exact Nat.zero_le _
      | cons b l ih =>
        rw [List.foldr_cons, max_le_iff]
        exact ⟨hbound _ (by simp), ih (fun x hx => hbound _ (by simp [hx]))⟩
    exact max_eq_left hf

private def diagram (l : List ℕ) (h : IsPartitionList l) : YoungDiagram :=
  .ofRowLens l (List.sortedGE_iff_pairwise.mpr h.1)

private theorem diagram_rows {l : List ℕ} (h : IsPartitionList l) :
    (diagram l h).rowLens = l :=
  YoungDiagram.rowLens_ofRowLens_eq_self h.2

private theorem diagram_of_rows (μ : YoungDiagram) :
    diagram μ.rowLens ⟨List.sortedGE_iff_pairwise.mp μ.rowLens_sorted, μ.pos_of_mem_rowLens⟩ = μ :=
  YoungDiagram.ofRowLens_to_rowLens_eq_self

private theorem mem_diagram {l : List ℕ} (h : IsPartitionList l) (i j : ℕ) :
    (i, j) ∈ diagram l h ↔ j < rowAt l i := by
  rw [diagram, YoungDiagram.mem_ofRowLens]
  by_cases hi : i < l.length
  · simp [rowAt, hi]
  · simp [rowAt_eq_zero_of_length_le (by omega : l.length ≤ i), hi]

private theorem diagram_rowLen {l : List ℕ} (h : IsPartitionList l) (i : ℕ) :
    (diagram l h).rowLen i = rowAt l i := by
  have hmem (j : ℕ) : j < (diagram l h).rowLen i ↔ j < rowAt l i :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans (mem_diagram h i j)
  have h₁ := hmem ((diagram l h).rowLen i)
  have h₂ := hmem (rowAt l i)
  omega

private def shrink (j x : ℕ) : ℕ := if j < x then x - 1 else x

private theorem shrink_mono (j : ℕ) : Monotone (shrink j) := by
  intro a b hab
  simp only [shrink]
  split <;> split <;> omega

private theorem shrink_zero (j : ℕ) : shrink j 0 = 0 := by simp [shrink]

private theorem col_eq (l : List ℕ) (j : ℕ) :
    crimColDel l (j + 1) = (l.map (shrink j)).filter (fun x => x ≠ 0) := rfl

private theorem erase_partition {l : List ℕ} (h : IsPartitionList l) (i : ℕ) :
    IsPartitionList (l.eraseIdx i) :=
  ⟨h.1.sublist (List.eraseIdx_sublist l i), fun x hx =>
    h.2 x ((List.eraseIdx_sublist l i).subset hx)⟩

private theorem col_partition {l : List ℕ} (h : IsPartitionList l) (j : ℕ) :
    IsPartitionList (crimColDel l (j + 1)) := by
  rw [col_eq]
  have hs : (l.map (shrink j)).Pairwise (fun x y => y ≤ x) :=
    h.1.map (shrink j) (fun _ _ hle => shrink_mono j hle)
  refine ⟨hs.sublist List.filter_sublist, ?_⟩
  intro x hx
  simpa [Nat.pos_iff_ne_zero] using (List.mem_filter.mp hx).2

private theorem rowAt_erase (l : List ℕ) (i k : ℕ) :
    rowAt (l.eraseIdx i) k = rowAt l (if k < i then k else k + 1) := by
  simp only [rowAt, List.getElem?_eraseIdx]
  split <;> rfl

private theorem rowAt_filter_zero {l : List ℕ} (h : l.Pairwise (fun x y => y ≤ x)) (i : ℕ) :
    rowAt (l.filter (fun x => x ≠ 0)) i = rowAt l i := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hmax, ht⟩ := List.pairwise_cons.mp h
    by_cases ha : a = 0
    · have hz (x : ℕ) (hx : x ∈ a :: l) : x = 0 := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · have := hmax x hx
          omega
      have hf : (a :: l).filter (fun x => x ≠ 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [hz x hx]
      rw [hf]
      by_cases hi : i < (a :: l).length
      · simp [rowAt, List.getElem?_eq_getElem hi, hz _ (List.getElem_mem hi)]
      · rw [rowAt_eq_zero_of_length_le (by omega : (a :: l).length ≤ i)]
        rfl
    · rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ 0)) (decide_eq_true ha)]
      cases i with
      | zero => rfl
      | succ i => exact ih ht i

private theorem rowAt_col {l : List ℕ} (h : IsPartitionList l) (j i : ℕ) :
    rowAt (crimColDel l (j + 1)) i = shrink j (rowAt l i) := by
  rw [col_eq, rowAt_filter_zero (h.1.map (shrink j) (fun _ _ hle => shrink_mono j hle))]
  simp only [rowAt, List.getElem?_map]
  cases l[i]? <;> simp [shrink_zero]

private theorem lt_shrink (j k x : ℕ) :
    k < shrink j x ↔ (if k < j then k else k + 1) < x := by
  simp only [shrink]
  split <;> split <;> omega

private theorem mem_erase_diagram {l : List ℕ} (h : IsPartitionList l) (i k j : ℕ) :
    (k, j) ∈ diagram (l.eraseIdx i) (erase_partition h i) ↔
      ((if k < i then k else k + 1), j) ∈ diagram l h := by
  simp only [mem_diagram, rowAt_erase]

private theorem mem_col_diagram {l : List ℕ} (h : IsPartitionList l) (j i k : ℕ) :
    (i, k) ∈ diagram (crimColDel l (j + 1)) (col_partition h j) ↔
      (i, if k < j then k else k + 1) ∈ diagram l h := by
  simp only [mem_diagram, rowAt_col h, lt_shrink]

def conjugate (l : List ℕ) (h : IsPartitionList l) : List ℕ :=
  (diagram l h).transpose.rowLens

theorem conjugate_partition {l : List ℕ} (h : IsPartitionList l) :
    IsPartitionList (conjugate l h) :=
  ⟨List.sortedGE_iff_pairwise.mp ((diagram l h).transpose.rowLens_sorted),
    (diagram l h).transpose.pos_of_mem_rowLens⟩

private theorem diagram_conjugate {l : List ℕ} (h : IsPartitionList l) :
    diagram (conjugate l h) (conjugate_partition h) = (diagram l h).transpose :=
  diagram_of_rows _

private theorem conjugate_twice {l : List ℕ} (h : IsPartitionList l) :
    conjugate (conjugate l h) (conjugate_partition h) = l := by
  rw [conjugate, diagram_conjugate, YoungDiagram.transpose_transpose, diagram_rows]

theorem conjugate_length {l : List ℕ} (h : IsPartitionList l) :
    (conjugate l h).length = l.headI := by
  rw [conjugate, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose,
    diagram_rowLen, rowAt_head]

theorem conjugate_head {l : List ℕ} (h : IsPartitionList l) :
    (conjugate l h).headI = l.length := by
  rw [← conjugate_length (conjugate_partition h), conjugate_twice]

private theorem conjugate_sum {l : List ℕ} (h : IsPartitionList l) :
    (conjugate l h).sum = l.sum := by
  calc
    _ = (diagram l h).transpose.card := YoungDiagram.sum_rowLens_eq_card _
    _ = (diagram l h).card := YoungDiagram.card_transpose _
    _ = (diagram l h).rowLens.sum := (YoungDiagram.sum_rowLens_eq_card _).symm
    _ = _ := by rw [diagram_rows]

private theorem conjugate_erase {l : List ℕ} (h : IsPartitionList l) (i : ℕ) :
    conjugate (l.eraseIdx i) (erase_partition h i) = crimColDel (conjugate l h) (i + 1) := by
  have hd : (diagram (l.eraseIdx i) (erase_partition h i)).transpose =
      diagram (crimColDel (conjugate l h) (i + 1)) (col_partition (conjugate_partition h) i) := by
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_prod_mk, mem_col_diagram (conjugate_partition h), diagram_conjugate,
      YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_erase_diagram h]
  rw [conjugate, hd, diagram_rows]

private theorem conjugate_col {l : List ℕ} (h : IsPartitionList l) (j : ℕ) :
    conjugate (crimColDel l (j + 1)) (col_partition h j) = (conjugate l h).eraseIdx j := by
  have hd : (diagram (crimColDel l (j + 1)) (col_partition h j)).transpose =
      diagram ((conjugate l h).eraseIdx j) (erase_partition (conjugate_partition h) j) := by
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_prod_mk, mem_erase_diagram (conjugate_partition h), diagram_conjugate,
      YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_col_diagram h]
  rw [conjugate, hd, diagram_rows]

private theorem mem_followers_iff {l q : List ℕ} (h : IsPartitionList l) :
    q ∈ crimFollowers l ↔
      (∃ i, i < l.length ∧ l.eraseIdx i = q) ∨
      (∃ j, j < l.headI ∧ crimColDel l (j + 1) = q) := by
  rw [crimFollowers, width_eq_head h]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_range', Nat.one_mul]
  apply or_congr_right
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, hq⟩
    exact ⟨i, hi, by simpa [Nat.add_comm] using hq⟩
  · rintro ⟨j, hj, hq⟩
    exact ⟨j + 1, ⟨j, hj, Nat.add_comm j 1⟩, hq⟩

private theorem follower_partition {l q : List ℕ} (h : IsPartitionList l) (hq : q ∈ crimFollowers l) :
    IsPartitionList q := by
  rcases (mem_followers_iff h).mp hq with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact erase_partition h i
  · exact col_partition h j

private theorem conjugate_follower {l q : List ℕ} (h : IsPartitionList l)
    (hq : q ∈ crimFollowers l) :
    conjugate q (follower_partition h hq) ∈ crimFollowers (conjugate l h) := by
  apply (mem_followers_iff (conjugate_partition h)).mpr
  rcases (mem_followers_iff h).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inr ⟨i, by simpa only [conjugate_head] using hi, (conjugate_erase h i).symm⟩
  · exact Or.inl ⟨j, by simpa only [conjugate_length] using hj, (conjugate_col h j).symm⟩

private theorem conjugate_losing_aux (n : ℕ) {l : List ℕ} (h : IsPartitionList l) :
    crimLosingAux n l ↔ crimLosingAux n (conjugate l h) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [crimLosingAux]
    constructor
    · intro hl q hq hlq
      have hc := conjugate_follower (conjugate_partition h) hq
      rw [conjugate_twice] at hc
      exact hl _ hc ((ih (follower_partition (conjugate_partition h) hq)).mp hlq)
    · intro hl q hq hlq
      exact hl _ (conjugate_follower h hq) ((ih (follower_partition h hq)).mp hlq)

theorem conjugate_losing {l : List ℕ} (h : IsPartitionList l) :
    crimLosing l ↔ crimLosing (conjugate l h) := by
  simpa only [crimLosing, conjugate_sum] using conjugate_losing_aux l.sum h

end CrimTranspose
