import Optimal
namespace Broadcast.Rates
variable {m n R b e : Nat}

/-- All dyadic scales counted at the cap e contribute Θ(L n * e). -/
theorem A_bounds (hn : 0 < n) (he : 0 < e) (le : e ≤ L n) :
    A n e ≤ L n * e ∧ L n * e ≤ 4*A n e := by
  have a := Lower.twice_exp e.log2
  have b := Nat.log2_self_le (Nat.ne_of_gt he)
  have c := lowerA (Nat.le_trans le (Lsize hn)) (Nat.le_refl e)
  have d := Nat.mul_le_mul_right e (by omega : L n ≤ 2*(L n-e.log2))
  rw [Nat.mul_assoc] at d
  exact ⟨Lower.coarse _ _,by omega⟩

theorem zero_price (mn : n ≤ m) (hn : 0 < n) (R : Nat) :
    price m n R 0 ≤ 2*(L n * L n) ∧ L n * L n ≤ 4*price m n R 0 := by
  have c := A_bounds hn (Lpos n) (Nat.le_refl _)
  have b := Amono n (Ehi n R 0)
  rw [price,Nat.min_eq_right mn,Nat.one_mul]
  omega

theorem quarter_E (n R : Nat) : E n R (R/4) ≤ 2 := by
  let q := (R-1)/(R/4+1)
  have h : q < 2^2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  have v : L q ≤ 2 := by
    by_cases e : q = 0
    · rw [e]; simp [L,Nat.log2_zero]
    · exact (Nat.log2_lt e).mpr h
  exact Nat.le_trans (Nat.min_le_right _ _) v

def quarterScale (n R : Nat) := R * L n + L n * L n

theorem quarter_price (mn : n ≤ m) (hn : 0 < n) (hr : 0 < R) :
    price m n R (R/4) ≤ 2*quarterScale n R ∧
    quarterScale n R ≤ 4*price m n R (R/4) := by
  let b := R/4
  let x := A n (E n R b)
  have hi : x ≤ L n * 2 :=
    Nat.le_trans (Lower.coarse _ _) (Nat.mul_le_mul_left _ (quarter_E n R))
  have lo : L n ≤ x := by
    have p := Epos n R b
    unfold x
    rw [asSum]
    have t : sigma (L n) (fun _ => 1) ≤ sigma (L n) (fun i => min (2^i) (E n R b)) :=
      sum_mono (fun i _ => by have := Nat.two_pow_pos i; omega)
    simpa [sigma, total_const] using t
  have one : b+1 ≤ R := by unfold b; omega
  have two : R ≤ 4*(b+1) := by unfold b; omega
  have a := Nat.mul_le_mul one hi
  rw [← Nat.mul_assoc] at a
  have c := Nat.mul_le_mul two lo
  rw [Nat.mul_assoc] at c
  have z := A_bounds hn (Lpos n) (Nat.le_refl _)
  rw [price,Nat.min_eq_right mn,quarterScale]
  change (b+1)*x + A n (L n) ≤ _ ∧ _ ≤ 4*((b+1)*x + A n (L n))
  omega

end Broadcast.Rates
