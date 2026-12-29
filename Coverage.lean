import Isolation

namespace Broadcast.Rates.Bank
open Sampling
variable {s m : Nat}

theorem disjoint {l : List (Fin m)} (nd : l.Nodup) (t : Mask) :
    total l (fun j => bit (solo l t j)) ≤ bit (good l t) := by
  rw [sum_bit]
  cases e : good l t with
  | true =>
    apply at_most_one nd
    intro i _ hi j hj h
    have q := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).2
    exact (q j hj (Bool.and_eq_true _ _ |>.mp h).1).symm
  | false =>
    have zero : l.filter (solo l t) = [] := List.filter_eq_nil_iff.mpr (fun i hi h =>
      Bool.false_ne_true (e.symm.trans (List.any_eq_true.mpr ⟨i,hi,h⟩)))
    rw [zero]; exact Nat.zero_le _

/-- At least one eighth of the entries of `masks m s`, counted with multiplicity,
    isolate the given projection. -/
theorem eighth (pos : 0 < s) {l : List (Fin m)} (nd : l.Nodup)
    (lo : s ≤ l.length) (hi : l.length < 2*s) :
    (masks m s).length ≤ 8 * ((masks m s).filter (good l)).length := by
  let ts := masks m s
  have h (j : Fin m) : ts.length ≤ 2 * (4*s * total ts (fun t => bit (solo l t j))) := by
    have e (t : Mask) : bit (solo l t j) = bit (t j.val) * bit (quiet l j t) := by
      unfold solo
      cases t j.val <;> cases quiet l j t <;> rfl
    simp only [e]
    rw [coin_count pos j _ (by simp [free_quiet])]
    exact quiet_sum pos l hi j
  have b := total_mono (l := l) (f := fun _ => ts.length) (g := fun j =>
    2 * (4*s * total ts (fun t => bit (solo l t j)))) (fun j _ => h j)
  rw [total_const, total_mul, total_mul, swap_total] at b
  have upper : total ts (fun t => total l (fun j => bit (solo l t j))) ≤
      total ts (fun t => bit (good l t)) := total_mono (fun t _ => disjoint nd t)
  rw [sum_bit] at upper
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (Nat.mul_le_mul_right _ lo)
  apply Nat.le_trans b
  rw [← Nat.mul_assoc 2, ← Nat.mul_assoc, ← Nat.mul_assoc s 8, Nat.mul_comm s 8]
  exact Nat.mul_le_mul_left _ upper

end Broadcast.Rates.Bank
