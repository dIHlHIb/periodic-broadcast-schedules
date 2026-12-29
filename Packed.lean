import Packing
namespace Broadcast.Rates.Lower
variable {d t n : Nat}

theorem packed (hd : 0 < d) (ht : L d ≤ t) (tn : t ≤ L n)
    (hn : 0 < n) (big : 2 ≤ min d t) :
    ∃ x y h, realized x y h ∧ x ≤ d ∧ y ≤ n ∧ y ≤ 2^t ∧ value d t ≤ 19200*h := by
  let p := min d t
  let z := width d t
  let a := max 1 (z/2)
  have pp : 2 ≤ p := big
  have zp : z ≤ p := (width_bounds hd ht).2
  have ha : 0 < a := by unfold a; omega
  have fit : 2*a ≤ p := by unfold a; omega
  obtain ⟨i,le,ge⟩ := doubling_fit ha fit
  let c := 2^i
  obtain ⟨x,y,h,w,ex,ey,eh⟩ := block ha
  have ca : 2*(c*a) ≤ p := le
  have pt : p ≤ t := Nat.min_le_right _ _
  have size := packet_fit hd (Nat.min_le_left d t) ha rfl ca
  have count : y^c ≤ 2^(c*a) := by
    rw [Nat.mul_comm c a, Nat.pow_mul]
    exact Nat.pow_le_pow_left ey c
  refine ⟨_,_,_,copies w i,Nat.le_trans (Nat.mul_le_mul_left c ex) size,
    Nat.le_trans count (Nat.le_trans ?_ (Lbottom hn)),Nat.le_trans count ?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · change z*p ≤ 19200*(c*h)
    exact stack_depth (by unfold a; omega) ge eh

def witness (m n t : Nat) (F : Family (Fin m)) (h : Nat) :=
  instanceOK F n ∧ F.length ≤ 2^t ∧ depth F allOf h ∧ 0 < h ∧
    value (min m n) t ≤ 19200*h

theorem hard {m : Nat} (hm : 0 < m) (hn : 0 < n)
    (ht : L (min m n) ≤ t) (tn : t ≤ L n) :
    ∃ F h, witness m n t F h := by
  let d := min m n
  have hd : 0 < d := by unfold d; omega
  have tp : 0 < t := Nat.lt_of_lt_of_le (Lpos d) ht
  have w := width_bounds hd ht
  by_cases big : 2 ≤ min d t
  · obtain ⟨x,y,h,p,dx,ny,ty,top⟩ := packed hd ht tn hn big
    obtain ⟨F,⟨sz,active⟩,dep⟩ := install p (Nat.le_trans dx (Nat.min_le_left m n))
    have pos : 0 < value d t := Nat.mul_pos w.1 (by omega)
    exact ⟨F,h,⟨Nat.le_trans sz ny,active⟩,Nat.le_trans sz ty,dep,by omega,top⟩
  · have eq : min d t = 1 := by omega
    have one : active (allOf : Fin m → Prop) := ⟨⟨0,hm⟩,trivial⟩
    refine ⟨[allOf],1,⟨hn,fun _ hu => (List.mem_singleton.mp hu).symm ▸ one⟩,
      Nat.two_pow_pos t,singleton hm,by decide,?_⟩
    change width d t * min d t ≤ _
    rw [eq,Nat.mul_one]
    omega

#print axioms hard
end Broadcast.Rates.Lower
