import Proof.Statement

open Finset
namespace Erdos930

def countProduct (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => countProduct a n * (a+n)

theorem countProduct_eq (a n : ℕ) :
    countProduct a n = ∏ x ∈ Ico a (a+n), x := by
  induction n with
  | zero => simp [countProduct]
  | succ n ih =>
    rw [countProduct, ih, ← Nat.add_assoc, prod_Ico_succ_top (Nat.le_add_right a n)]

def piece (t : ℕ × ℕ) := countProduct t.1 (t.2+1-t.1)

theorem piece_eq (t : ℕ × ℕ) (h : t.1 ≤ t.2 + 1) :
    piece t = ∏ x ∈ Icc t.1 t.2, x := by
  rw [piece, countProduct_eq, Nat.add_sub_of_le h, Ico_add_one_right_eq_Icc]

def Fits (L : List (ℕ × ℕ)) (d : ℕ) : Prop :=
  (∀ i : Fin L.length, 0 < (L.get i).1 ∧ (L.get i).1 + d ≤ (L.get i).2 + 1) ∧
  (∀ i j : Fin L.length, i < j → (L.get i).2 < (L.get j).1)

instance (L : List (ℕ × ℕ)) (d : ℕ) : Decidable (Fits L d) := by
  unfold Fits
  infer_instance

def SquareFamily (r d : ℕ) : Prop :=
  ∃ A B : Fin r → ℕ,
    (∀ i, 0 < A i ∧ A i + d ≤ B i + 1) ∧
    (∀ i j, i < j → B i < A j) ∧
    ∃ z : ℕ, z^2 = ∏ i : Fin r, ∏ m ∈ Icc (A i) (B i), m

theorem certificate (L : List (ℕ × ℕ)) (d z : ℕ) (hf : Fits L d)
    (hs : z^2 = (L.map piece).prod) : SquareFamily L.length d := by
  refine ⟨fun i => (L.get i).1, fun i => (L.get i).2, hf.1, hf.2, z, hs.trans ?_⟩
  have he : L.map piece = List.ofFn (fun i : Fin L.length => piece (L.get i)) := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [he, Fin.prod_ofFn]
  refine prod_congr rfl fun i _ => piece_eq _ ?_
  exact le_trans (Nat.le_add_right _ d) (hf.1 i).2

theorem transfer {r d : ℕ} (h : SquareFamily r d) :
    ∀ k, Excludes r k → d < k := by
  obtain ⟨A,B,ha,hb,z,hz⟩ := h
  intro k hk
  by_contra hn
  apply hk A B _ hb
  · exact ⟨z,2,by decide,hz⟩
  · intro i
    exact ⟨(ha i).1, le_trans (Nat.add_le_add_left (Nat.le_of_not_gt hn) _) (ha i).2⟩

theorem consequence {r d : ℕ} (hr : 0 < r) (h : SquareFamily r d) (hq : Question) :
    ∃ k, d < k ∧ Excludes r k := by
  obtain ⟨k,hk⟩ := unpack.mp hq r hr
  exact ⟨k, transfer h k hk, hk⟩

end Erdos930
