import Mathlib.Tactic.Tauto
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Associated
import Proof.Pack

open Finset
namespace Erdos930

/-- Among any n columns over the binary field, some zero-sum subfamily
omits at most as many columns as there are rows. -/
theorem paritySelection (U P : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∃ S ⊆ U, U.card ≤ S.card + P.card ∧ ∀ p ∈ P, (∑ i ∈ S, f i p) % 2 = 0 := by
  classical
  let G := U.powerset.filter fun S => ∀ p ∈ P, (∑ i ∈ S, f i p) % 2 = 0
  have hn : G.Nonempty := ⟨∅, by simp [G]⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image G card hn
  obtain ⟨hs,hg⟩ := mem_filter.mp hS
  have hsu := mem_powerset.mp hs
  refine ⟨S,hsu,?_,hg⟩
  by_contra h
  let T := U \ S
  have hlt : P.powerset.card < T.powerset.card := by
    rw [card_powerset, card_powerset]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold T
    rw [card_sdiff_of_subset hsu]
    omega
  let sig := fun X : Finset ℕ => P.filter fun p => (∑ i ∈ X, f i p) % 2 = 0
  have hmap : Set.MapsTo sig T.powerset P.powerset :=
    fun X _ => mem_powerset.mpr (filter_subset _ _)
  obtain ⟨X,hx,Y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have hx' := mem_powerset.mp hx
  have hy' := mem_powerset.mp hy
  let D := (X \ Y) ∪ (Y \ X)
  have hdt : D ⊆ T := union_subset (sdiff_subset.trans hx') (sdiff_subset.trans hy')
  have hd : D.Nonempty := by
    by_contra h0
    apply hne
    ext i
    have := not_nonempty_iff_eq_empty.mp h0
    have hi : i ∉ D := by rw [this]; simp
    simp only [D, mem_union, mem_sdiff] at hi
    tauto
  have hdis : Disjoint S D := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hdt hj)).2 hi
  have hdis' : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have hu : S ∪ D ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsu (hdt.trans sdiff_subset)), ?_⟩
    intro p hp
    have heq : p ∈ sig X ↔ p ∈ sig Y := by rw [he]
    simp only [sig, mem_filter, hp, true_and] at heq
    have h1 := sum_sdiff (s₁ := X ∩ Y) (s₂ := X) (f := fun i => f i p) inter_subset_left
    have h2 := sum_sdiff (s₁ := X ∩ Y) (s₂ := Y) (f := fun i => f i p) inter_subset_right
    have e1 : X \ (X ∩ Y) = X \ Y := by ext; simp
    have e2 : Y \ (X ∩ Y) = Y \ X := by ext; simp
    rw [e1] at h1
    rw [e2] at h2
    rw [sum_union hdis, sum_union hdis']
    have := hg p hp
    omega
  have hle := hm _ hu
  rw [card_union_of_disjoint hdis] at hle
  have := card_pos.mpr hd
  omega

theorem manyCells (d n : ℕ) :
    ∃ S ⊆ range n, n ≤ S.card + Nat.primeCounting (n*d) ∧ IsSquare (S.prod (cell d)) := by
  obtain ⟨S,hs,hc,he⟩ := paritySelection (range n) (Nat.primesLE (n*d))
    (fun i p => (cell d i).factorization p)
  rw [card_range, Nat.primesLE_card_eq_primeCounting] at hc
  refine ⟨S,hs,hc,Nat.isSquare_iff_even_factorization.mpr ?_⟩
  intro p hp
  have hn : ∀ i ∈ S, cell d i ≠ 0 := by
    intro i _
    exact prod_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hx).1)
  rw [Nat.factorization_prod_apply hn, Nat.even_iff]
  by_cases h : p ≤ n*d
  · exact he p (Nat.mem_primesLE.mpr ⟨h,hp⟩)
  · have hz : ∀ i ∈ S, (cell d i).factorization p = 0 := by
      intro i hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdv
      obtain ⟨x,hx,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hdv
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      exact h (le_trans (Nat.le_of_dvd (by omega) hdiv)
        (le_trans hu (Nat.mul_le_mul_right d (mem_range.mp (hs hi)))))
    rw [sum_eq_zero hz]
    decide

theorem grid {r d : ℕ} (hd : 0 < d) (hp : Nat.primeCounting (2*r*d) ≤ r) :
    ∃ z, Packed r d 0 (2*r*d) (z^2) := by
  obtain ⟨S,hs,hc,z,hz⟩ := manyCells d (2*r)
  refine ⟨z, ?_⟩
  rw [sq, ← hz]
  simpa using pack (r := r) hd S 0 (2*r) (by omega) (by omega)
    (fun _ hi => ⟨Nat.zero_le _,mem_range.mp (hs hi)⟩)

theorem gridSquare {r d : ℕ} (hd : 0 < d) (hp : Nat.primeCounting (2*r*d) ≤ r) :
    SquareFamily r d := by
  obtain ⟨z,A,B,h1,h2,h3⟩ := grid hd hp
  exact ⟨A,B,fun i => ⟨(h1 i).1,(h1 i).2.1⟩,h2,z,h3⟩

end Erdos930
