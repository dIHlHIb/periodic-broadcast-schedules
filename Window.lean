import Std
/- AI-generated. No human review. Finite-to-infinite part of the scheduling proof. -/
namespace Broadcast.Window

def misses (bad : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => misses bad a n + (if bad (a+n) then 1 else 0)

variable {P u k : Nat} {bad : Nat → Bool}

theorem add (a r s : Nat) : misses bad a (r+s) = misses bad a r + misses bad (a+r) s := by
  induction s with
  | zero => simp [misses]
  | succ s ih =>
    rw [← Nat.add_assoc r s 1,misses,ih,misses,Nat.add_assoc a r s,Nat.add_assoc]

theorem shift (cyc : ∀ j, bad (j+P) = bad j) (a r : Nat) :
    misses bad (a+P) r = misses bad a r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [misses,misses,ih,show a+P+r = a+r+P by omega,cyc]

def localBound (bad : Nat → Bool) (P u k : Nat) : Prop :=
  ∀ a < P, ∀ w ≤ P, misses bad a w * (k*2^k) ≤ w*k + u*2^k

theorem allStarts (cyc : ∀ j, bad (j+P) = bad j) (pos : 0 < P)
    (check : localBound bad P u k) (a w : Nat) (h : w ≤ P) :
    misses bad a w * (k*2^k) ≤ w*k + u*2^k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases lt : a < P
    · exact check a lt w h
    · have sf := shift cyc (a-P) w
      rw [show a-P+P=a by omega] at sf
      rw [sf]
      exact ih (a-P) (by omega)

theorem extend (cyc : ∀ j, bad (j+P) = bad j) (pos : 0 < P)
    (check : localBound bad P u k) (budget : u*2^k ≤ P*k) (R a : Nat) :
    misses bad a R * (k*2^k) ≤ 2*(R*k) + u*2^k := by
  induction R using Nat.strongRecOn generalizing a with
  | ind R ih =>
    by_cases small : R ≤ P
    · have := allStarts cyc pos check a R small
      omega
    · have head := allStarts cyc pos check a P (Nat.le_refl _)
      have tail := ih (R-P) (by omega) (a+P)
      have e := add (bad := bad) a P (R-P)
      have f : P + (R-P) = R := by omega
      rw [f] at e
      have sum := congrArg (fun z => z*k) f
      change (P+(R-P))*k = R*k at sum
      rw [Nat.add_mul] at sum
      rw [e,Nat.add_mul]
      omega

/-- For a periodic trace and 0 < k ≤ u, the finite tests (2) give at most
    b misses in any R slots in a row when both reliability and share hold.
    The terminal case below needs neither numerical threshold. -/
theorem guarantee {R b a : Nat} (cyc : ∀ j, bad (j+2^(2*u)) = bad j)
    (hk : 0 < k) (ku : k ≤ u) (check : localBound bad (2^(2*u)) u k)
    (reliability : 8*R ≤ (b+1)*2^k) (share : 4*u ≤ (b+1)*k) :
    misses bad a R ≤ b := by
  have cost : u*2^k ≤ 2^(2*u)*k := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := u)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) ku))
    rw [← Nat.pow_add, show u+u = 2*u by omega]
    simpa using Nat.mul_le_mul_left (2^(2*u)) hk
  have long := extend cyc (Nat.pow_pos (by decide)) check cost R a
  have one := Nat.mul_le_mul_right k reliability
  rw [Nat.mul_assoc 8, Nat.mul_right_comm (b+1), Nat.mul_assoc (b+1)] at one
  have two := Nat.mul_le_mul_right (2^k) share
  rw [Nat.mul_assoc 4, Nat.mul_assoc (b+1)] at two
  have ge : 0 < (b+1)*(k*2^k) := Nat.mul_pos (by omega) (Nat.mul_pos hk (Nat.pow_pos (by decide)))
  have lt : misses bad a R * (k*2^k) < (b+1)*(k*2^k) := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)
/-- Terminal tests cover each slot of one period, including the last one. -/
theorem terminal (cyc : ∀ j, bad (j+P) = bad j) (pos : 0 < P)
    (hit : ∀ a < P, bad a = false) (a R : Nat) : misses bad a R = 0 := by
  have allHit : ∀ j, bad j = false := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases lt : j < P
      · exact hit j lt
      · have eq := cyc (j-P)
        rw [show j-P+P=j by omega] at eq
        exact eq.trans (ih (j-P) (by omega))
  induction R with
  | zero => rfl
  | succ R ih => simp [misses,ih,allHit]

/-- At denominator 2^(12u), at most 2^(6u) proper-prefix tests with weight
    2^(3u) each plus at most 2^(3u) terminal tests of weight one. -/
theorem testBudget (pos : 0 < u) :
    2^(6*u) * 2^(3*u) + 2^(3*u) < 2^(12*u) := by
  rw [← Nat.pow_add]
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*u ≤ 6*u+3*u)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6*u+3*u+2 ≤ 12*u)
  rw [Nat.pow_add 2 _ 2] at b
  have := Nat.pow_pos (by decide : 0 < 2) (n := 6*u+3*u)
  omega

#print axioms guarantee
#print axioms terminal
#print axioms testBudget
end Broadcast.Window
