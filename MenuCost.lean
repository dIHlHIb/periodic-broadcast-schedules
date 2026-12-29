import Packed
import GoodMenu

namespace Broadcast.Rates.Lower
open Classical
variable {m n t h K b R : Nat} {F : Family (Fin m)} {cs : List (Code (Fin m) 2 (2^K))}

/-- Cost forced by the first min(R, 4b+1) slots. -/
theorem first_cost (d : depth F allOf h) (pos : 0 < R) (quarter : 4*b ≤ R)
    (len : cs.length = R) (acc : allows F cs b) :
    h ≤ 16*((b+1)*K) := by
  obtain ⟨w,nw,lw,_⟩ := words (List.finRange m) (finNodup m) (0 : Fin 2)
  have live : cs.take (4*b+1) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take]; omega
  have cost := robustBits d _ (finNodup m) labels _ live w nw
    (fun x _ => takeReliable acc (by omega) x) (s := 0) (by simp [lw])
  have upper := Nat.mul_le_mul_left K (show (cs.take (4*b+1)).length ≤ 4*(b+1) by
    rw [List.length_take]; omega)
  rw [Nat.mul_left_comm, Nat.mul_comm K (b+1)] at upper
  omega

/-- A single hard family pays the second cost by the retained-input estimate. -/
theorem sampled_cost (w : witness m n t F h) (et : E n R b ≤ t) (pos : 0 < R)
    (quarter : 4*b ≤ R) (len : cs.length = R) (acc : allows F cs b) :
    E n R b * h ≤ 3264*(t*K) := by
  obtain ⟨ok,size,deep,hp,_⟩ := w
  have positive : 0 < K := by
    have z := first_cost deep pos quarter len acc
    by_cases zero : K = 0
    · rw [zero, Nat.mul_zero] at z; omega
    · omega
  obtain ⟨l,nd,sz,_⟩ := words (List.finRange m) (finNodup m) (0 : Fin 2)
  obtain ⟨v,live,price,good⟩ := sampled_words ok.2 size et pos quarter len acc l
  let inputs := l.filter fun x => decide (reliable F v x)
  have good' : 2^(List.finRange m).length ≤ inputs.length*2^1 := by
    rw [← sz, Nat.pow_one, Nat.mul_comm]; exact good
  have cost := robustBits deep _ (finNodup m) labels _ live inputs
    (List.Pairwise.sublist List.filter_sublist nd)
    (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) good'
  have one := Nat.mul_pos positive (List.length_pos_iff.mpr live)
  have c : h ≤ 8*(K*v.length) := by omega
  have a := Nat.mul_le_mul_left (E n R b) c
  rw [Nat.mul_left_comm, Nat.mul_left_comm (E n R b)] at a
  have y := Nat.mul_le_mul_left K price
  rw [Nat.mul_left_comm K 408,Nat.mul_comm K t] at y
  omega

#print axioms sampled_cost
end Broadcast.Rates.Lower
