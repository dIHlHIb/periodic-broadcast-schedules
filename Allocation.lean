import Targets
namespace Broadcast.Rates
open Sampling
variable {m n d T f q R b : Nat}

theorem all_units (hd : 0 < d) (n : Nat) :
    sigma (L d) (units d n) ≤ 32*A d (L n) := by
  have eq : (fun i => min (units d n i) (L n)) = units d n :=
    funext fun _ => Nat.min_eq_left (Nat.min_le_left _ _)
  have h := sum_units hd n (Lpos n)
  rwa [eq] at h

theorem floor_cost (hd : 0 < d) (pos : 0 < q) (budget : A d (L n) ≤ q*T) :
    sigma (L d) (fun i => 4*units d n i/q) ≤ 128*T := by
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold sigma
  rw [← total_mul]
  have h : sigma (L d) (fun i => q*(4*units d n i/q)) ≤
      sigma (L d) (fun i => 4*units d n i) := sum_mono (fun _ _ => Nat.mul_div_le _ _)
  apply Nat.le_trans h
  unfold sigma
  rw [total_mul, Nat.mul_left_comm q]
  have b := all_units hd n
  unfold sigma at b
  omega

def fits (d n T R b : Nat) := A d (E n R b) ≤ T ∧ A d (L n) ≤ (b+1)*T

theorem allocate (hd : 0 < d) (n : Nat) (h : 0 < T) :
    ∃ k : Nat → Nat, (∀ i, k i ≤ units d n i) ∧ sigma (L d) k ≤ 256*T ∧
    ∀ R b, fits d n T R b → ∀ i, enough (units d n i) (k i) R b := by
  obtain ⟨f,q,_,fc,top,pos,bc,small⟩ := choose_cost h d n
  refine ⟨fun i => target f q (units d n i),fun _ => Nat.min_le_left _ _,?_,?_⟩
  · have uni : sigma (L d) (fun i => min (units d n i) f) ≤ 32*T := by
      cases f with
      | zero => simp [sigma,total_const]
      | succ f => exact Nat.le_trans (sum_units hd n (Nat.succ_pos f)) (Nat.mul_le_mul_left _ fc)
    have extra := floor_cost hd pos bc
    have adj := sum_mono (d := L d) (f := fun i => target f q (units d n i))
      (g := fun i => 4*min (units d n i) f + 4*units d n i/q)
      (fun _ _ => Nat.min_le_right _ _)
    unfold sigma at *
    rw [total_add,total_mul] at adj
    omega
  · intro R b paid i
    exact target_ok (top _ (Ehi _ _ _) paid.1) (small _ paid.2) pos (Nat.min_le_left _ _)

/-- Stage count includes a final stage large enough to pay both costs. -/
def stagesN (d n : Nat) := L (A d (L n)) + 1

theorem pow_le_twice {x : Nat} (hx : 0 < x) : 2^L x ≤ 2*x := by
  rw [L,Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem final_size (d n : Nat) : 2^stagesN d n ≤ 4*A d (L n) := by
  have a := pow_le_twice (Apos d (Lpos n))
  rw [stagesN,Nat.pow_succ]
  omega

theorem stopping (m n R b : Nat) :
    ∃ j < stagesN (min m n) n, fits (min m n) n (2^j) R b ∧
      (b+1)*2^j ≤ 2*price m n R b := by
  let d := min m n
  let x := A d (L n)
  have ok : fits d n (2^L x) R b := by
    have le : A d (E n R b) ≤ x := Amono _ (Ehi _ _ _)
    have less := Lgt x
    have ge : 2^L x ≤ (b+1)*2^L x := by rw [Nat.succ_mul]; omega
    exact ⟨Nat.le_trans le (Nat.le_of_lt less),Nat.le_trans (Nat.le_of_lt less) ge⟩
  obtain ⟨j,pay,first⟩ := least_nat (p := fun j => fits d n (2^j) R b) ok
  refine ⟨j,Nat.succ_le_succ (first _ ok),pay,?_⟩
  change (b+1)*2^j ≤ 2*((b+1)*A d (E n R b)+x)
  cases j with
  | zero =>
    have h := Nat.mul_le_mul_left (b+1) (Apos d (Epos n R b))
    rw [Nat.mul_one] at h
    rw [Nat.pow_zero, Nat.mul_one]; omega
  | succ j =>
    have no : ¬ fits d n (2^j) R b := fun e => Nat.not_succ_le_self j (first _ e)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    by_cases hi : A d (E n R b) ≤ 2^j
    · have h : ¬ x ≤ (b+1)*2^j := fun e => no ⟨hi,e⟩
      omega
    · have := Nat.mul_le_mul_left (b+1) (Nat.le_of_not_ge hi)
      omega

end Broadcast.Rates
