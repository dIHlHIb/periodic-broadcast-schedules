import Arithmetic

namespace Broadcast.Rates
variable {d t i j D : Nat}

/-- Powers from floor(log₂ p) up to the last scale pay at least p/2 each. -/
theorem sum_low (le : i ≤ j) (p : Nat) (f : Nat → Nat)
    (h : ∀ r, i ≤ r → r < j → p ≤ f r) : (j-i)*p ≤ sigma j f := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    · have a := ih (by omega) (fun r hi hj => h r hi (by omega))
      have b := h j (by omega) (by omega)
      rw [stepSum, show j+1-i = j-i+1 by omega, Nat.succ_mul]
      omega

theorem lowerA {p : Nat} (hd : p ≤ d) (ht : p ≤ t) :
    (L d-p.log2)*p ≤ 2*A d t := by
  have a := Lmono hd
  unfold L at a
  rw [asSum]
  have half : p ≤ 2*2^p.log2 := by
    have h := Lgt p
    rw [L,Nat.pow_succ'] at h
    omega
  have h : (L d-p.log2)*p ≤ sigma (L d) (fun i => 2 * min (2^i) t) := by
    apply sum_low (by unfold L; omega)
    intro r hr _
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    omega
  unfold sigma at *
  rwa [total_mul] at h

theorem upperA (hd : 0 < d) (ht : 0 < t) :
    A d t ≤ 2 * ((L d - (min d t).log2) * min d t) := by
  let p := min d t
  let r := p.log2
  have hp : 0 < p := by unfold p; omega
  have le : r < L d := Lmono (Nat.min_le_left d t)
  have pr : 2^r ≤ p := Nat.log2_self_le (by omega)
  have head : sigma r (fun i => min (2^i) t) ≤ p := by
    have b := geom r
    exact Nat.le_trans (sum_mono (d := r) (g := fun i => 2^i)
      (fun _ _ => Nat.min_le_left _ _)) (by omega)
  have b := sum_split (fun i => min (2^i) t) (Nat.le_of_lt le) (c := p) (by
    intro i _ hi
    have v := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : i ≤ L d-1)) (Lbottom hd)
    change min (2^i) t ≤ min d t; omega)
  have c : p ≤ (L d-r)*p := by
    simpa using Nat.mul_le_mul_right p (by omega : 1 ≤ L d-r)
  rw [asSum]
  change _ ≤ 2*((L d-r)*p)
  omega

/-- Logarithmic bound on the number of receivers in class i, capped by L n. -/
def units (d n i : Nat) := min (L n) ((2*(L d-i)+4)*2^i)

theorem units_pos (d n i : Nat) : 0 < units d n i := by
  have := Lpos n
  have := Nat.mul_pos (by omega : 0 < 2*(L d-i)+4) (Nat.two_pow_pos i)
  unfold units; omega

theorem head_bound (le : i ≤ D) :
    sigma i (fun j => (2*(D-j)+4)*2^j) ≤ (2*(D-i)+8)*2^i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a := ih (by omega)
    rw [stepSum, Nat.pow_succ]
    change sigma i _ + (2*(D-i)+4)*2^i ≤ _
    rw [← Nat.mul_assoc _ (2^i) 2]
    rw [show D-i = D-(i+1)+1 by omega] at a ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at a ⊢
    omega

theorem sum_units (hd : 0 < d) (n : Nat) (ht : 0 < t) :
    sigma (L d) (fun i => min (units d n i) t) ≤ 32*A d t := by
  let p := min d t
  let r := p.log2
  let z := L d-r
  have hp : 0 < p := by unfold p; omega
  have le : r < L d := Lmono (Nat.min_le_left d t)
  have pr : 2^r ≤ p := Nat.log2_self_le (by omega)
  let f := fun i => min (units d n i) t
  have small : sigma r f ≤ 10*(z*p) := by
    have h : sigma r f ≤ sigma r (fun j => (2*(L d-j)+4)*2^j) := by
      apply sum_mono
      intro i _
      unfold f units; omega
    apply Nat.le_trans (Nat.le_trans h (head_bound (Nat.le_of_lt le)))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold z; omega) pr
  by_cases h : t ≤ d
  · have pt : t ≤ p := by unfold p; omega
    have s := sum_split f (Nat.le_of_lt le) (c := p) (fun i _ _ =>
      Nat.le_trans (Nat.min_le_right _ _) pt)
    change sigma (L d) f ≤ sigma r f + z*p at s
    have low : z*p ≤ 2*A d t := lowerA (Nat.min_le_left d t) (Nat.min_le_right d t)
    change sigma (L d) f ≤ _
    omega
  · have pd : p = d := by unfold p; omega
    have e : L d = r+1 := by unfold r; rw [pd]; rfl
    have last : f r ≤ 6*p := by
      have b : f r ≤ (2*(L d-r)+4)*2^r := by unfold f units; omega
      rw [show L d-r = 1 by omega] at b
      exact Nat.le_trans b (Nat.mul_le_mul_left 6 pr)
    have low : z*p ≤ 2*A d t := lowerA (Nat.min_le_left d t) (Nat.min_le_right d t)
    have eq : z*p = p := by rw [show z = 1 by unfold z; omega, Nat.one_mul]
    change sigma (L d) f ≤ _
    rw [e, stepSum]
    -- The last scale is charged to the last term of A.
    omega

end Broadcast.Rates
