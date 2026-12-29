import Counting

namespace Broadcast.Rates.Bank
open Sampling
variable {s m : Nat}
abbrev Mask := Nat → Bool
def coins (s : Nat) : List Bool := true :: List.replicate (4*s-1) false
def masks (m s : Nat) := tables (coins s) false m

theorem ncoins (pos : 0 < s) : (coins s).length = 4*s := by
  simp [coins]; omega

theorem coin_count (pos : 0 < s) (j : Fin m) (f : Mask → Nat)
    (free : ∀ t y, f (put j.val y t) = f t) :
    4*s * total (masks m s) (fun t => bit (t j.val) * f t) =
      total (masks m s) f := by
  have one : total (coins s) bit = 1 := by
    rw [show bit = fun b => bit (id b) by rfl, sum_bit]
    simp [coins, List.filter_replicate]
  have h := factor (coins s) false j.isLt f bit free
  rw [ncoins pos, one, Nat.one_mul] at h
  exact h

theorem mass (pos : 0 < s) (l : List (Fin m)) :
    4*s * total (masks m s) (fun t => total l (fun i => bit (t i.val))) =
    l.length * (masks m s).length := by
  have one (j : Fin m) : 4*s * total (masks m s) (fun t => bit (t j.val)) =
      (masks m s).length := by
    simpa [total_const] using coin_count pos j (fun _ => 1) (by simp)
  rw [swap_total, ← total_mul]
  simp only [one, total_const]

def quiet (l : List (Fin m)) (j : Fin m) (t : Mask) : Bool :=
  decide (∀ i ∈ l, t i.val = true → i = j)

def solo (l : List (Fin m)) (t : Mask) (j : Fin m) := t j.val && quiet l j t

def good (l : List (Fin m)) (t : Mask) := l.any (solo l t)

theorem free_quiet (l : List (Fin m)) (j : Fin m) (t : Mask) (b : Bool) :
    quiet l j (put j.val b t) = quiet l j t := by
  have eq : ∀ i : Fin m, (put j.val b t i.val = true → i = j) ↔
      (t i.val = true → i = j) := by
    intro i
    by_cases h : i.val = j.val
    · simp [Fin.ext h]
    · rw [put_other h]
  simp only [quiet, eq]

theorem quiet_sum (pos : 0 < s) (l : List (Fin m)) (hi : l.length < 2*s) (j : Fin m) :
    (masks m s).length ≤ 2 * total (masks m s) (fun t => bit (quiet l j t)) := by
  have aux (t : Mask) : 1 ≤ bit (quiet l j t) + total l (fun i => bit (t i.val)) := by
    by_cases ex : ∃ i ∈ l, t i.val = true
    · obtain ⟨i,hi',ht⟩ := ex
      have h := sum_one hi' (fun i => bit (t i.val))
      rw [ht, show bit true = 1 by rfl] at h
      omega
    · have e : quiet l j t = true := decide_eq_true (fun i h he => (ex ⟨i,h,he⟩).elim)
      rw [e, show bit true = 1 by rfl]; omega
  have z := total_mono (l := masks m s) (f := fun _ => 1) (g := fun t =>
    bit (quiet l j t) + total l (fun i => bit (t i.val))) (fun t _ => aux t)
  rw [total_add, total_const, Nat.mul_one] at z
  have a := Nat.mul_le_mul_left (4*s) z
  rw [Nat.mul_add, mass pos] at a
  have b := Nat.mul_le_mul_right (masks m s).length (Nat.le_of_lt hi)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  simp only [Nat.mul_assoc] at a b
  omega

end Broadcast.Rates.Bank
