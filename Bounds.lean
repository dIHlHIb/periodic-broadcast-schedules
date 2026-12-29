import Moment

namespace Broadcast.Rates.Sampling
open Classical
variable {X : Type} {P k a w : Nat}

/-- Clear denominators in (1 + 1/H)^r ≤ H/(H-r). -/
theorem power_aux {H r : Nat} (le : r ≤ H) :
    (H+1)^r * (H-r) ≤ H^r * H := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : (H+1) * (H-(r+1)) ≤ H * (H-r) := by
      rw [show H-r = H-(r+1)+1 by omega, Nat.succ_mul H, Nat.mul_succ]
      omega
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.pow_succ' (m := H)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm, Nat.mul_assoc H]
    exact Nat.mul_le_mul_left _ (ih (by omega))

theorem doubling {D : Nat} (pos : 0 < D) :
    (2*D+1)^D ≤ (2*D)^D * 2 := by
  have aux := power_aux (by omega : D ≤ 2*D)
  rw [show 2*D-D = D by omega, ← Nat.mul_assoc _ 2 D] at aux
  exact Nat.le_of_mul_le_mul_right aux pos

theorem growth {D : Nat} (pos : 0 < D) (w : Nat) :
    (2*D+1)^w ≤ (2*D)^w * 2^(w/D+1) := by
  let m := w/D+1
  have le : w ≤ D*m := by
    unfold m
    rw [Nat.mul_succ]
    have := Nat.div_add_mod w D
    have := Nat.mod_lt w pos
    omega
  let r := D*m-w
  have sum : w+r = D*m := Nat.add_sub_of_le le
  have live : 0 < (2*D)^r := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ live
  calc
    (2*D+1)^w * (2*D)^r ≤ (2*D+1)^w * (2*D+1)^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) r)
    _ = ((2*D+1)^D)^m := by rw [← Nat.pow_add, sum, Nat.pow_mul]
    _ ≤ ((2*D)^D * 2)^m := Nat.pow_le_pow_left (doubling pos) _
    _ = (2*D)^w * 2^m * (2*D)^r := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← sum, Nat.pow_add, Nat.mul_right_comm]

theorem tail_count (ts : List X) (f : X → Nat) (bad : X → Prop) {q b : Nat}
    (large : ∀ t, bad t → b+q < f t)
    (bound : total ts (fun t => 2^(f t)) ≤ 2^(q+1) * ts.length) :
    2^b * count ts bad ≤ ts.length := by
  have low : total ts (fun t => 2^(q+1) * (2^b * (if bad t then 1 else 0))) ≤
      total ts (fun t => 2^(f t)) := by
    apply total_mono
    intro t _
    by_cases h : bad t
    · rw [if_pos h, Nat.mul_one, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := large t h; omega)
    · simp [h]
  rw [total_mul, total_mul, total_count] at low
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans low bound) (Nat.pow_pos (by decide))

/-- Each test fails on at most 2^(-7u) of the tables, including k = u. -/
theorem one_test {xs : List X} {p : X → Bool} (d : X) (live : 0 < xs.length)
    (hk : 0 < k) (rare : 2^(12*k) * total xs (fun x => bit (p x)) ≤ xs.length)
    (ha : a < P) (hw : w ≤ P) (u : Nat) :
    2^(7*u) * count (tables xs d P) (fun t =>
      7*u+w/2^k < 8*k * Window.misses (fails p P t) a w) ≤
    (tables xs d P).length := by
  apply tail_count _ (fun t => 8*k * Window.misses (fails p P t) a w)
    (q := w/2^k) _ (fun _ h => h)
  have m := moment d live hk rare ha hw
  have g := growth (Nat.pow_pos (by decide : 0 < 2) (n := k)) w
  have b := Nat.le_trans m (Nat.mul_le_mul_right _ g)
  rw [Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))

end Broadcast.Rates.Sampling
