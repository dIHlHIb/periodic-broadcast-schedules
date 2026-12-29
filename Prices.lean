import MenuCost
namespace Broadcast.Rates.Lower
variable {d t e m n h K R b : Nat} {F : Family (Fin m)} {cs : List (Code (Fin m) 2 (2^K))}

theorem twice_exp (x : Nat) : 2*x ≤ 2^x := by
  induction x with
  | zero => decide
  | succ x ih =>
    by_cases z : x = 0
    · subst x; decide
    · rw [Nat.pow_succ]; omega

theorem square (hd : 0 < d) : L d * L d ≤ 2*value d (L d) := by
  have half := Nat.le_trans (twice_exp (L d).log2)
    (Nat.log2_self_le (Nat.ne_of_gt (Lpos d)))
  unfold value width
  rw [Nat.min_eq_right (Lsize hd), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem coarse (d e : Nat) : A d e ≤ L d * e := by
  rw [asSum]
  have b := sum_mono (d := L d) (f := fun i => min (2^i) e)
    (g := fun _ => e) (fun _ _ => Nat.min_le_right _ _)
  unfold sigma at *
  rwa [total_const,List.length_range] at b

theorem trade (hd : 0 < d) (he : 0 < e) (eq : t = max e (L d)) :
    t*A d e ≤ 2*(e*value d t) := by
  rcases Nat.le_or_ge (L d) e with h|h
  · rw [eq,Nat.max_eq_left h]
    have z := Nat.mul_le_mul_left e (upperA hd he)
    rw [Nat.mul_left_comm e] at z
    exact z
  · rw [eq,Nat.max_eq_right h]
    have z := Nat.mul_le_mul_left (L d) (coarse d e)
    rw [← Nat.mul_assoc] at z
    have u := Nat.le_trans z (Nat.mul_le_mul_right e (square hd))
    rw [Nat.mul_assoc, Nat.mul_comm (value d (L d)) e] at u
    exact u

theorem price_full (hd : 0 < min m n) (w : witness m n (L n) F h)
    (pos : 0 < R) (quarter : 4*b ≤ R) (len : cs.length = R) (acc : allows F cs b) :
    A (min m n) (L n) ≤ 614400*((b+1)*K) := by
  have c := first_cost w.2.2.1 pos quarter len acc
  have v := w.2.2.2.2
  have z : A (min m n) (L n) ≤ 2*value (min m n) (L n) := upperA hd (Lpos n)
  omega

theorem price_short (hd : 0 < min m n) (w : witness m n t F h)
    (eq : t = max (E n R b) (L (min m n))) (pos : 0 < R) (quarter : 4*b ≤ R)
    (len : cs.length = R) (acc : allows F cs b) :
    A (min m n) (E n R b) ≤ 125337600*K := by
  have ep := Epos n R b
  have z := trade hd ep eq
  have y := Nat.mul_le_mul_left (E n R b) w.2.2.2.2
  rw [Nat.mul_left_comm] at y
  have c := sampled_cost w (by omega : E n R b ≤ t) pos quarter len acc
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
  rw [Nat.mul_left_comm t]
  omega

end Broadcast.Rates.Lower
