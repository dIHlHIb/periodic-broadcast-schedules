import Build
/- AI-generated. No human review. Explicit integer bounds only. -/
namespace Broadcast

theorem stages (i : Nat) : let a := 2^i
    ∃ m r h : Nat, realized m r (h+1) ∧ 0 < m ∧ 2 ≤ r ∧
      m ≤ 2^(5*a-4) ∧ r ≤ 2^(5*(a*a)-3*a) ∧ a*a*a ≤ h := by
  induction i with
  | zero =>
    exact ⟨2,4,1,twice seed,by decide,by decide,by decide,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨m,r,h,w,mp,rp,em,er,eh⟩ := ih
    let a := 2^i
    have ap : 1 ≤ a := Nat.pow_pos (by decide)
    have aa : a ≤ a*a := by simpa using Nat.mul_le_mul_left a ap
    have hm : 4*m ≤ 2^(5*a-2) := by
      rw [show 5*a-2 = 2+(5*a-4) by omega, Nat.pow_add]
      exact Nat.mul_le_mul_left 4 em
    have h1 : 1+4*m ≤ 2^(5*a-1) := by
      rw [show 5*a-1 = (5*a-2)+1 by omega, Nat.pow_succ]
      omega
    have h2 : r*r ≤ 2^(5*(a*a)-3*a + (5*(a*a)-3*a)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul er er
    have np : 2 ≤ (1+4*m)*(r*r*(r*r)) := by
      have rr := Nat.mul_le_mul rp rp
      exact Nat.le_trans (by decide : 2 ≤ 1*(2*2*(2*2)))
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul rr rr))
    rw [Nat.pow_succ]
    refine ⟨_,_,_,step w,Nat.mul_pos (by omega) (by omega),np,?_,?_,?_⟩
    · change _ ≤ 2^(5*(a*2)-4)
      rw [show 5*(a*2)-4 = (5*a-2)+(5*a-2) by omega, Nat.pow_add]
      exact Nat.mul_le_mul hm hm
    · change _ ≤ 2^(5*(a*2*(a*2))-3*(a*2))
      have u := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      rw [← Nat.pow_add, ← Nat.pow_add] at u
      apply Nat.le_trans u
      apply Nat.pow_le_pow_right (by decide)
      rw [show a*2*(a*2) = a*a*4 by
        rw [Nat.mul_mul_mul_comm]]
      omega
    · change a*2*(a*2)*(a*2) ≤ _
      rw [Nat.mul_mul_mul_comm a 2 a 2, Nat.mul_mul_mul_comm (a*a) (2*2) a 2]
      change a*a*a ≤ h at eh
      omega

theorem construction (i : Nat) : ∃ m r h : Nat, realized m r h ∧
    m ≤ 2^(5*4^i) ∧ r ≤ 2^(10*4^i) ∧ 1+16^i ≤ h := by
  obtain ⟨m,r,h,w,mp,rp,em,er,eh⟩ := stages i
  let a := 2^i
  have ap : 1 ≤ a := Nat.pow_pos (by decide)
  have aa : a*a = 4^i := by
    change 2^i * 2^i = (2*2)^i
    rw [Nat.mul_pow]
  have a4 : a*(a*a*a) = 16^i := by
    rw [← Nat.mul_assoc a (a*a) a, ← Nat.mul_assoc, Nat.mul_assoc (a*a), aa]
    exact (Nat.mul_pow 4 4 i).symm
  obtain ⟨b,v,eb⟩ := stack w mp rp a
  refine ⟨_,_,_,v,?_,?_,?_⟩
  · apply Nat.le_trans (Nat.pow_le_pow_left em a)
    rw [← Nat.pow_mul, ← aa, ← Nat.mul_assoc]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · have sm : 2*m ≤ 2^(5*a) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 em)
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans eb
    apply Nat.le_trans (Nat.mul_le_mul er (Nat.pow_le_pow_left sm a))
    rw [← Nat.pow_mul, ← Nat.pow_add, ← aa, Nat.mul_assoc 5 a a]
    apply Nat.pow_le_pow_right (by decide)
    change 5*(a*a)-3*a + 5*(a*a) ≤ 10*(a*a)
    omega
  · rw [← a4]
    have t := Nat.mul_le_mul_left a eh
    change a * (a*a*a) ≤ a*h at t
    omega
end Broadcast
