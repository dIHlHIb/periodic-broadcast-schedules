import Bank
import Arithmetic

namespace Broadcast.Rates.Lower
open Sampling Classical
variable {X : Type} {w t e R b n : Nat} {xs : List X} {p : X → Prop}

theorem sum_fail (xs : List X) (p : X → Prop) :
    total xs (fun x => bit (!decide (p x))) + count xs p = xs.length :=
  bad_count xs (fun x => decide (p x))

theorem tail {r : Nat}
    (mean : 2^(t+1) * (total xs (fun x => 2^(r * bit (!decide (p x)))))^(24*w) ≤
      2^(r*(9*w)) * xs.length^(24*w)) :
    2^(t+1) * count (draws xs (24*w)) (fun v => 8*count v p < 5*v.length) ≤
      (draws xs (24*w)).length := by
  apply markov _ (fun v => total v (fun x => r * bit (!decide (p x)))) _
    (k := r*(9*w))
  · intro v hv bad
    have := length_draw hv
    have := sum_fail v p
    rw [total_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  · rwa [sum_product, size_draws]

theorem triple {x y : Nat} (h : 4*x ≤ 5*y) (w : Nat) :
    x^(24*w) ≤ 2^(8*w) * y^(24*w) := by
  have p : x^3 ≤ 2*y^3 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^3)
    rw [← Nat.mul_pow, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.pow_le_pow_left h _)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 5^3 ≤ 4^3 * 2)
  have a := Nat.pow_le_pow_left p (8*w)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 3*(8*w) = 24*w by omega] at a
  exact a

theorem small_tail (enough : t+1 ≤ w) (bound : xs.length ≤ count xs p + b)
    (rate : 4*b ≤ xs.length) :
    2^(t+1) * count (draws xs (24*w)) (fun v => 8*count v p < 5*v.length) ≤
      (draws xs (24*w)).length := by
  apply tail (r := 1)
  simp only [Nat.one_mul]
  have h : 4*total xs (fun x => 2 ^ bit (!decide (p x))) ≤ 5*xs.length := by
    have eq : (fun x => 2 ^ bit (!decide (p x))) = (fun x => 1 + bit (!decide (p x))) := by
      funext x
      cases decide (p x) <;> rfl
    rw [eq,total_add,total_const,Nat.mul_one]
    have := sum_fail xs p
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (triple h w))
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem large_tail (enough : t+1 ≤ e*w) (big : 8 ≤ e)
    (bound : xs.length ≤ count xs p + b) (rate : 2^(e-1)*b ≤ xs.length) :
    2^(t+1) * count (draws xs (24*w)) (fun v => 8*count v p < 5*v.length) ≤
      (draws xs (24*w)).length := by
  let r := e-1
  have h : total xs (fun x => 2^(r * bit (!decide (p x)))) ≤ 2*xs.length := by
    have h := total_mono (l := xs) (f := fun x => 2^(r * bit (!decide (p x))))
      (g := fun x => 1 + 2^r * bit (!decide (p x))) (by
        intro x _
        by_cases a : p x <;> simp [bit,a])
    rw [total_add,total_const,Nat.mul_one,total_mul] at h
    have f := sum_fail xs p
    have z := Nat.mul_le_mul_left (2^r) (by omega :
      total xs (fun x => bit (!decide (p x))) ≤ b)
    change 2^r*b ≤ xs.length at rate
    omega
  apply tail (r := r)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have one : e*w = r*w+w := by
    rw [show e = r+1 by unfold r; omega, Nat.succ_mul]
  have ge := Nat.mul_le_mul_right w big
  rw [Nat.mul_left_comm r]
  omega

end Broadcast.Rates.Lower
