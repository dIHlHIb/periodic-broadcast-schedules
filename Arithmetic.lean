import Counting
namespace Broadcast.Rates
open Sampling
variable {d n t R b i j : Nat}

theorem Lpos (n : Nat) : 0 < L n := Nat.succ_pos _

theorem Lgt (n : Nat) : n < 2^L n := by
  by_cases h : n = 0
  · subst n; exact Nat.two_pow_pos _
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem Lbottom (hd : 0 < d) : 2^(L d-1) ≤ d := Nat.log2_self_le (by omega)

theorem Lmono (h : d ≤ n) : L d ≤ L n := by
  by_cases z : d = 0
  · subst d; simp [L, Nat.log2_zero]
  · exact (Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h (Lgt n))

theorem Lsize (hd : 0 < d) : L d ≤ d :=
  (Nat.log2_lt (by omega : d ≠ 0)).mpr Nat.lt_two_pow_self

theorem Epos (n R b : Nat) : 0 < E n R b := by
  have := Lpos n
  have := Lpos ((R-1)/(b+1))
  unfold E; omega

theorem Ehi (n R b : Nat) : E n R b ≤ L n := Nat.min_le_left _ _

theorem Eupper (short : E n R b < L n) : R ≤ (b+1)*2^E n R b := by
  have e : E n R b = L ((R-1)/(b+1)) := by unfold E at *; omega
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).mp (Lgt ((R-1)/(b+1)))
  rw [e, Nat.mul_comm]
  omega

theorem Elower (big : 2 ≤ E n R b) : 2^(E n R b-1)*b ≤ R := by
  let q := (R-1)/(b+1)
  have h : E n R b ≤ L q := Nat.min_le_right _ _
  have pos : 0 < q := by
    by_cases z : q = 0
    · rw [z, show L 0 = 1 by simp [L, Nat.log2_zero]] at h; omega
    · exact Nat.pos_of_ne_zero z
  have p := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show E n R b-1 ≤ L q-1 by omega)) (Lbottom pos)
  exact Nat.le_trans (Nat.mul_le_mul p (Nat.le_succ b))
    (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _))

def sigma (d : Nat) (f : Nat → Nat) := total (List.range d) f

theorem stepSum (d : Nat) (f : Nat → Nat) :
    sigma (d+1) f = sigma d f + f d := by
  simp [sigma, List.range_succ, total_append, total]

theorem sum_mono {f g : Nat → Nat} (h : ∀ i < d, f i ≤ g i) :
    sigma d f ≤ sigma d g :=
  total_mono (fun i hi => h i (List.mem_range.mp hi))

theorem sum_split (f : Nat → Nat) (le : i ≤ j) {c : Nat}
    (h : ∀ r, i ≤ r → r < j → f r ≤ c) :
    sigma j f ≤ sigma i f + (j-i)*c := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    · have a := ih (by omega) (fun r hi hj => h r hi (by omega))
      have b := h j (by omega) (by omega)
      rw [stepSum, show j+1-i = j-i+1 by omega, Nat.succ_mul]
      omega

theorem sum_eq (l : List Nat) (f : Nat → Nat) : (l.map f).sum = total l f := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total,ih]

theorem asSum (d t : Nat) : A d t = sigma (L d) (fun i => min (2^i) t) :=
  sum_eq _ _

theorem Amono (d : Nat) (h : i ≤ j) : A d i ≤ A d j := by
  rw [asSum, asSum]
  apply sum_mono
  intro r _
  omega

theorem Apos (d : Nat) (h : 0 < t) : 0 < A d t := by
  have mem : 0 ∈ List.range (L d) := List.mem_range.mpr (Lpos d)
  rw [asSum]
  exact Nat.lt_of_lt_of_le (by simp; omega) (sum_one mem (fun i => min (2^i) t))

theorem geom (j : Nat) : sigma j (fun i => 2^i) + 1 = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stepSum, Nat.pow_succ]; omega

end Broadcast.Rates
