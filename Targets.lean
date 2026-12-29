import LocalPlan

namespace Broadcast.Rates
open Classical Sampling
variable {d n T j b R u : Nat}

theorem least_nat {p : Nat → Prop} {a : Nat} (h : p a) :
    ∃ z, p z ∧ ∀ i, p i → z ≤ i := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases earlier : ∃ j, j < a ∧ p j
    · obtain ⟨j,hj,g⟩ := earlier
      exact ih j hj g
    · exact ⟨a,h,fun i hi => Nat.le_of_not_lt (fun e => earlier ⟨i,e,hi⟩)⟩

theorem greatest_nat (p : Nat → Prop) (zero : p 0) (a : Nat) :
    ∃ z ≤ a, p z ∧ ∀ i ≤ a, p i → i ≤ z := by
  induction a with
  | zero => exact ⟨0,Nat.le_refl _,zero,fun _ hi _ => hi⟩
  | succ a ih =>
    by_cases h : p (a+1)
    · exact ⟨_,Nat.le_refl _,h,fun _ hi _ => hi⟩
    · obtain ⟨z,hz,g,k⟩ := ih
      refine ⟨z,by omega,g,?_⟩
      intro i hi pi
      have ne : i ≠ a+1 := fun e => h (e ▸ pi)
      exact k i (by omega) pi

/-- Two independently affordable contributions. q is the smallest positive
    denominator such that the price of a terminal prefix fits into q·T. -/
def affordable (d n T f q : Nat) :=
  f ≤ L n ∧ A d f ≤ T ∧ (∀ e ≤ L n, A d e ≤ T → e ≤ f) ∧
  0 < q ∧ A d (L n) ≤ q*T ∧ (∀ z, A d (L n) ≤ (z+1)*T → q ≤ z+1)

theorem choose_cost (h : 0 < T) (d n : Nat) : ∃ f q, affordable d n T f q := by
  have hz : A d 0 = 0 := by
    rw [asSum]; simp [sigma,total_const]
  obtain ⟨f,lf,c,top⟩ := greatest_nat (fun e => A d e ≤ T) (by simp [hz]) (L n)
  have ge : A d (L n) ≤ (A d (L n)+1)*T := by
    have b := Nat.mul_le_mul_left (A d (L n)+1) h
    rw [Nat.mul_one] at b
    omega
  obtain ⟨z,g,minimal⟩ := least_nat (p := fun z => A d (L n) ≤ (z+1)*T) ge
  exact ⟨f,z+1,lf,c,top,Nat.succ_pos _,g,fun y hy => Nat.succ_le_succ (minimal y hy)⟩

def target (f q u : Nat) := min u (4*min u f + 4*u/q)

theorem target_ok {f q : Nat} (hp : E n R b ≤ f) (hq : q ≤ b+1)
    (pos : 0 < q) (hu : u ≤ L n) : enough u (target f q u) R b := by
  let k := target f q u
  by_cases e : k = u
  · exact .inl e
  · have ep := Epos n R b
    have divpos := Nat.zero_le (4*u/q)
    have a : k < u ∧ f < u ∧ 4*f+4*u/q = k := by unfold k target at *; omega
    have inc : E n R b+3 ≤ k := by omega
    refine .inr ⟨by change 0 < k; omega,a.1,?_,?_⟩
    · have rhs := Nat.mul_le_mul_left 8 (Eupper (by omega : E n R b < L n))
      rw [Nat.mul_left_comm 8] at rhs
      apply Nat.le_trans rhs
      apply Nat.mul_le_mul_left
      change 2^3 * 2^E n R b ≤ 2^k
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have div : 4*u/q < k := by omega
      have h := (Nat.div_lt_iff_lt_mul pos).mp div
      rw [Nat.mul_comm k q] at h
      exact Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul_right _ hq)

end Broadcast.Rates
