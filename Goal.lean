import Achieve
import Prices

namespace Broadcast.Rates
open Lower

/-- Select the family using only the larger summand of the price, before
    specifying the broadcast size or the slot codes. -/
theorem converse : Converse 250675200 := by
  intro m n R b hm hn pos quarter
  let d := min m n
  have hd : 0 < d := by unfold d; omega
  by_cases full : (b+1)*A d (E n R b) ≤ A d (L n)
  · obtain ⟨F,h,w⟩ := hard hm hn (Lmono (Nat.min_le_right m n)) (Nat.le_refl _)
    refine ⟨F,w.1,?_⟩
    intro K cs len acc
    have cost := price_full hd w pos quarter len acc
    change A d (L n) ≤ 614400*((b+1)*K) at cost
    change (b+1)*A d (E n R b) + A d (L n) ≤ _
    apply Nat.le_trans (Nat.add_le_add full (Nat.le_refl _))
    rw [← Nat.two_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 cost)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  · let t := max (E n R b) (L d)
    have lim := Lmono (Nat.min_le_right m n)
    have small : t ≤ L n := by
      have := Ehi n R b
      unfold t d; omega
    obtain ⟨F,h,w⟩ := hard hm hn (Nat.le_max_right _ _) small
    refine ⟨F,w.1,?_⟩
    intro K cs len acc
    have cost := Nat.mul_le_mul_left (b+1) (price_short hd w rfl pos quarter len acc)
    rw [Nat.mul_left_comm (b+1) 125337600] at cost
    change (b+1)*A d (E n R b) ≤ 125337600*((b+1)*K) at cost
    change (b+1)*A d (E n R b) + A d (L n) ≤ _
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.le_of_not_ge full))
    rw [← Nat.two_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 cost)
      (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)

/-- One absolute constant for a common table and the arbitrary-code converse. -/
theorem goal : Goal :=
  ⟨250675200,by decide,achieve (by decide),converse⟩

#print axioms converse
#print axioms goal
end Broadcast.Rates
