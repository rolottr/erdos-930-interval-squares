import Proof.Transfer
open Finset
namespace Erdos930

def cell (d i : ℕ) := ∏ x ∈ Icc (i*d+1) ((i+1)*d), x

def Packed (r d low high v : ℕ) : Prop :=
  ∃ A B : Fin r → ℕ,
    (∀ i, low < A i ∧ A i + d ≤ B i + 1 ∧ (B i + 1 = A i + d ∨ B i + 1 = A i + 2*d) ∧ B i ≤ high) ∧
    (∀ i j, i < j → B i < A j) ∧
    v = ∏ i : Fin r, ∏ m ∈ Icc (A i) (B i), m

theorem prepend {r d low high v a b c : ℕ} (h : Packed r d c high v)
    (ha : low < a) (hb : a+d ≤ b+1) (hlen : b+1 = a+d ∨ b+1 = a+2*d)
    (hc : b ≤ c) (hu : b ≤ high) :
    Packed (r+1) d low high ((∏ x ∈ Icc a b, x)*v) := by
  obtain ⟨A,B,h1,h2,h3⟩ := h
  refine ⟨Fin.cons a A, Fin.cons b B, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro ha (And.intro hb (And.intro hlen hu))
    | succ i =>
      have hl := (h1 i).1
      have : low < A i := by omega
      simpa using And.intro this (h1 i).2
  · intro i j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using lt_of_le_of_lt hc (h1 j).1
      | succ i => simpa using h2 i j
  · rw [Fin.prod_univ_succ, h3]
    simp

theorem twoCells (i d : ℕ) :
    cell d i * cell d (i+1) = ∏ x ∈ Icc (i*d+1) ((i+2)*d), x := by
  unfold cell
  simp only [← Ico_add_one_right_eq_Icc]
  exact prod_Ico_consecutive _ (by simp [Nat.succ_mul]) (by simp [Nat.succ_mul])

/-- Select exactly r intervals. Pair adjacent cells only if we still have a surplus. -/
theorem pack {d r : ℕ} (hd : 0 < d) (s : Finset ℕ) (a b : ℕ)
    (hr : r ≤ s.card) (hw : b ≤ a + 2*r ∨ s.card = r)
    (hs : ∀ i ∈ s, a ≤ i ∧ i < b) :
    Packed r d (a*d) (b*d) (s.prod (cell d)) := by
  induction r generalizing a s with
  | zero =>
    have : s = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have := hs i hi
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      omega
    subst s
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
  | succ r ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let i := s.min' hn
    have hi : i ∈ s := min'_mem s hn
    obtain ⟨hai,hib⟩ := hs i hi
    have hlow := Nat.mul_le_mul_right d hai
    have hcard := card_erase_of_mem hi
    have ht (x : ℕ) (hx : x ∈ s.erase i) : i < x ∧ x < b := by
      obtain ⟨hne,hx'⟩ := mem_erase.mp hx
      exact ⟨lt_of_le_of_ne (min'_le _ _ hx') (Ne.symm hne), (hs x hx').2⟩
    rw [← mul_prod_erase s (cell d) hi]
    by_cases h : s.card > r+1 ∧ i+1 ∈ s.erase i
    · have hcard' := card_erase_of_mem h.2
      have hh := ht _ h.2
      have hu := Nat.mul_le_mul_right d (show i+2 ≤ b by omega)
      rw [← mul_prod_erase _ (cell d) h.2, ← mul_assoc, twoCells]
      have hnext := ih ((s.erase i).erase (i+1)) (i+2) (by omega) (by omega)
        (by
          intro x hx
          obtain ⟨hne,hx'⟩ := mem_erase.mp hx
          have := ht x hx'
          omega)
      apply prepend hnext (by omega) _ _ le_rfl hu <;> simp only [Nat.succ_mul] <;> omega
    · let j := if s.card = r+1 then i+1 else i+2
      have hj : i+1 ≤ j := by unfold j; split <;> omega
      have hnext := ih (s.erase i) j (by omega) (by unfold j; split <;> omega)
        (by
          intro x hx
          have := ht x hx
          unfold j
          split
          · omega
          · have hne : x ≠ i+1 := fun e => h ⟨by omega, e ▸ hx⟩
            omega)
      exact prepend hnext (a := i*d+1) (b := (i+1)*d) (by omega)
        (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
        (Nat.mul_le_mul_right d hj) (Nat.mul_le_mul_right d hib)
end Erdos930
