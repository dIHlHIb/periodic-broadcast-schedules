import Result
/- AI-generated. No human review. -/
namespace Broadcast
theorem bracket {n : Nat} (hn : 2^10 ≤ n) :
    ∃ i : Nat, 2^(10*4^i) ≤ n ∧ n < 2^(40*4^i) := by
  have hi : ∃ k : Nat, n < 2^(10*4^k) := by
    refine ⟨n,?_⟩
    have p := Nat.lt_two_pow_self (n := n)
    have t := Nat.pow_le_pow_left (by decide : 2 ≤ 4) n
    exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨k,hk⟩ := hi
  induction k with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases b : n < 2^(10*4^k)
    · exact ih b
    · rw [Nat.pow_succ 4, show 10*(4^k*4) = 40*4^k by omega] at hk
      exact ⟨k,by omega,hk⟩

/-- B can be any binary log upper rounding with 2^(B-1) < n (or B=0). -/
theorem everyBudget (n B : Nat) (hn : 1024 ≤ n) (hb : 2^(B-1) < n) :
    ∃ (X : Type) (u : List X) (F : Family X) (D : Nat),
    u.Nodup ∧ (∀ x, x ∈ u) ∧ u.length ≤ n ∧ F.length ≤ n ∧ B*B < 1600*D ∧
    limits F u.length D := by
  obtain ⟨i,low,high⟩ := bracket hn
  obtain ⟨X,u,F,du,full,um,rf,lim⟩ := quadratic i
  have px : 2^(B-1) < 2^(40*4^i) := Nat.lt_trans hb high
  have bb : B ≤ 40*4^i := by
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40*4^i ≤ B-1)
    omega
  refine ⟨X,u,F,_,du,full,Nat.le_trans um (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega : 5*4^i ≤ 10*4^i)) low),
    Nat.le_trans rf low,?_,lim⟩
  have sq := Nat.mul_le_mul bb bb
  rw [Nat.mul_mul_mul_comm, ← Nat.mul_pow] at sq
  change B*B ≤ 1600*16^i at sq
  omega

#print axioms quadratic
#print axioms everyBudget
end Broadcast
