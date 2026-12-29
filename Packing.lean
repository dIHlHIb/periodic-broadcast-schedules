import Embedding
import Scales

namespace Broadcast.Rates.Lower
variable {p d t a c z n : Nat}

def width (d t : Nat) := L d - (min d t).log2
def value (d t : Nat) := width d t * min d t

theorem width_bounds (hd : 0 < d) (ht : L d ≤ t) :
    0 < width d t ∧ width d t ≤ min d t := by
  have := Lpos d
  have b : (min d t).log2 < L d := Lmono (Nat.min_le_left _ _)
  unfold width
  by_cases h : d ≤ t
  · rw [Nat.min_eq_left h, L]; omega
  · omega

theorem doubling_fit (ha : 0 < a) (fit : 2*a ≤ p) :
    ∃ i, 2*(2^i*a) ≤ p ∧ p ≤ 4*(2^i*a) := by
  let q := p/(2*a)
  have pos : 0 < 2*a := by omega
  have hq : 0 < q := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  have small := (Nat.le_div_iff_mul_le pos).mp (Nat.log2_self_le (by omega : q ≠ 0))
  have big := (Nat.div_lt_iff_lt_mul pos).mp (Lgt q)
  rw [L,Nat.pow_succ',Nat.mul_mul_mul_comm] at big
  rw [Nat.mul_left_comm] at small
  exact ⟨q.log2,small,Nat.le_of_lt big⟩

theorem packet_fit (hd : 0 < d) (hp' : p ≤ d)
    (ha : 0 < a) (scale : a = max 1 ((L d-p.log2)/2)) (fit : 2*(c*a) ≤ p) :
    c*2^a ≤ d := by
  have one : c ≤ c*a := by simpa using Nat.mul_le_mul_left c ha
  by_cases e : a = 1
  · rw [e, Nat.pow_one]; omega
  · have low := Lgt p
    rw [L,Nat.pow_succ'] at low
    have bound : c ≤ 2^p.log2 := by omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
    rw [← Nat.pow_add]
    apply Nat.le_trans _ (Lbottom hd)
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stack_depth {h : Nat} (ha : z ≤ 3*a) (copies : p ≤ 4*(c*a))
    (dep : a*a ≤ 1600*h) : z*p ≤ 19200*(c*h) := by
  have b := Nat.mul_le_mul ha copies
  rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm a c] at b
  apply Nat.le_trans b
  have := Nat.mul_le_mul_left c dep
  rw [Nat.mul_left_comm c 1600] at this
  omega

end Broadcast.Rates.Lower
