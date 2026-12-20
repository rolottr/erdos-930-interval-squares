import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring

open Finset
namespace Erdos930

def cost : ℕ → ℕ
  | 0 => 0
  | q+1 => cost q + Nat.primeCounting (2^(q+1))

/-- Charge one bit for every prime below the new cutoff at each doubling. -/
theorem dyadic (q n : ℕ) :
    2 ^ (q * Nat.primeCounting n) ≤ 2 ^ cost q * primorial n := by
  let S := Nat.primesLE n
  have aux (i : ℕ) :
      2 ^ (i*S.card) ≤ 2 ^ cost i * ∏ p ∈ S, min p (2^i) := by
    induction i with
    | zero =>
      simp only [zero_mul, pow_zero, cost, one_mul]
      exact one_le_prod fun p hp => le_min (Nat.one_lt_of_mem_primesLE hp).le le_rfl
    | succ i ih =>
      let T := S.filter fun p => p ≤ 2^(i+1)
      have ht : T.card ≤ Nat.primeCounting (2^(i+1)) := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        apply card_le_card
        intro p hp
        obtain ⟨h1,h2⟩ := mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨h2,Nat.prime_of_mem_primesLE h1⟩
      have step : (∏ p ∈ S, min p (2^i)) * 2^S.card ≤
          2^T.card * ∏ p ∈ S, min p (2^(i+1)) := by
        have hprod : 2^T.card = ∏ p ∈ S, if p ≤ 2^(i+1) then (2 : ℕ) else 1 := by
          rw [← prod_filter, prod_const]
        rw [hprod, ← prod_const (s := S) (b := (2 : ℕ)), ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_le_prod
        intro p _
        rw [pow_succ]
        split <;> omega
      rw [Nat.succ_mul, pow_add, cost, pow_add, mul_assoc]
      exact (Nat.mul_le_mul_right _ ih).trans (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (step.trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))))
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (aux q).trans (Nat.mul_le_mul_left _ (prod_le_prod fun _ _ => min_le_left _ _))

theorem primeBound (q n : ℕ) : q * Nat.primeCounting n ≤ cost q + 2*n := by
  by_contra! h
  have hlo := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hhi := (dyadic q n).trans (Nat.mul_le_mul_left _ (primorial_le_four_pow n))
  rw [pow_add, pow_mul] at hlo
  exact (not_lt_of_ge hhi) hlo

theorem costSimple (q : ℕ) : cost q ≤ 2 * 2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : Nat.primeCounting (2^(q+1)) ≤ 2^(q+1) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply le_trans (b := (Icc 1 (2^(q+1))).card)
      · apply card_le_card
        exact fun _ hp => mem_Icc.mpr
          ⟨(Nat.one_lt_of_mem_primesLE hp).le,Nat.le_of_mem_primesLE hp⟩
      · simp
    rw [cost]
    rw [pow_succ] at h ⊢
    omega

theorem costSharp (q : ℕ) : q * cost q ≤ 10 * 2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := primeBound (q+1) (2^(q+1))
    have h₀ := costSimple q
    have h₁ := costSimple (q+1)
    rw [cost, Nat.mul_add, Nat.succ_mul]
    rw [pow_succ] at h h₁ ⊢
    omega

theorem manyPrimesBound {d r : ℕ} (hr : cost (4*d+1) ≤ r) :
    Nat.primeCounting (2*r*d) ≤ r := by
  have h := primeBound (4*d+1) (2*r*d)
  by_contra! hl
  have h' := Nat.mul_lt_mul_of_pos_left hl (Nat.succ_pos (4*d))
  have he : (4*d+1)*r = 2*(2*r*d)+r := by ring
  change (4*d+1)*r < (4*d+1)*Nat.primeCounting (2*r*d) at h'
  omega

theorem explicitBound {d r : ℕ} (hr : 10 * 2^(4*d+1) ≤ (4*d+1)*r) :
    Nat.primeCounting (2*r*d) ≤ r := by
  apply manyPrimesBound
  exact Nat.le_of_mul_le_mul_left ((costSharp _).trans hr) (Nat.succ_pos _)
end Erdos930
