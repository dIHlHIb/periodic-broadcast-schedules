import RatePrice

namespace Broadcast.Rates
variable {m n R : Nat}

/-- Worst-case cost for perfect service, with no restriction on the encoder. -/
theorem zero_misses (mn : n ≤ m) (hn : 0 < n) (hr : 0 < R) :
    ∃ K, optimal m n R 0 K ∧
      K ≤ 786432*(L n * L n) ∧ L n * L n ≤ 1002700800*K := by
  obtain ⟨K,w,up,lo⟩ := optimum (Nat.lt_of_lt_of_le hn mn) hn hr
    (by simp : 4*0 ≤ R)
  rw [Nat.one_mul] at lo up
  obtain ⟨a,b⟩ := zero_price mn hn R
  refine ⟨K,w,?_,?_⟩
  · apply Nat.le_trans up
    apply Nat.le_trans (Nat.mul_le_mul_left _ a)
    rw [← Nat.mul_assoc]
    exact Nat.le_refl _
  · apply Nat.le_trans b
    apply Nat.le_trans (Nat.mul_le_mul_left _ lo)
    rw [← Nat.mul_assoc]
    exact Nat.le_refl _

/-- Multiplication by R avoids rounding the term (L n)²/R to an integer. -/
theorem quarter_misses (mn : n ≤ m) (hn : 0 < n) (hr : 0 < R) :
    ∃ K, optimal m n R (R/4) K ∧
      R*K ≤ 3145728*(R*L n + L n*L n) ∧ R*L n + L n*L n ≤ 1002700800*(R*K) := by
  obtain ⟨K,w,up,lo⟩ := optimum (Nat.lt_of_lt_of_le hn mn) hn hr (Nat.mul_div_le R 4)
  obtain ⟨a,b⟩ := quarter_price mn hn hr
  refine ⟨K,w,?_,?_⟩
  · have c := Nat.mul_le_mul_right K (by omega : R ≤ 4*(R/4+1))
    rw [Nat.mul_assoc] at c
    apply Nat.le_trans c
    apply Nat.le_trans (Nat.mul_le_mul_left _ up)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.le_refl _
  · apply Nat.le_trans b
    apply Nat.le_trans (Nat.mul_le_mul_left _ lo)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

#print axioms zero_misses
#print axioms quarter_misses
end Broadcast.Rates
