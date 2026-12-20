import Proof.Parity
import Proof.Size
import Proof.Examples
open Finset
namespace Erdos930

theorem prescribed {r d : ℕ} (hd : 0 < d) (hr : 10 * 2^(4*d+1) ≤ (4*d+1)*r) :
    ∃ z, Packed r d 0 (2*r*d) (z^2) := grid hd (explicitBound hr)

theorem prescribedLower {r d : ℕ} (hd : 0 < d) (hr : 10 * 2^(4*d+1) ≤ (4*d+1)*r) :
    ∀ k, Excludes r k → d < k :=
  transfer (gridSquare hd (explicitBound hr))

theorem threeLower : ∀ k, Excludes 3 k → 8 < k := transfer three

theorem thresholds (h : Question) :
    ∀ r > 0, ∃ k, Excludes r k ∧ (r = 3 → 8 < k) ∧
      (∀ d > 0, Nat.primeCounting (2*r*d) ≤ r → d < k) ∧
      (∀ d > 0, 10 * 2^(4*d+1) ≤ (4*d+1)*r → d < k) := by
  intro r hr
  obtain ⟨k,hk⟩ := unpack.mp h r hr
  refine ⟨k,hk,?_,fun d hd hp => transfer (gridSquare hd hp) k hk,
    fun d hd hb => prescribedLower hd hb k hk⟩
  rintro rfl
  exact threeLower k hk

theorem zeroLength (r : ℕ) : ¬ Excludes r 0 := by
  intro h
  apply h (fun _ => 1) (fun _ => 0) (by simp) (by simp)
  exact ⟨1,2,by decide,by simp⟩

theorem oneCell : SquareFamily 1 1 :=
  certificate [(1,1)] 1 1 (by decide +kernel) (by decide +kernel)

end Erdos930
