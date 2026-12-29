import Budget
import Menu
/- AI-generated. No human review. -/
namespace Broadcast
variable {X : Type} {M : Nat}

def allows (F : Family X) (cs : List (Code X 2 M)) (b : Nat) : Prop :=
  ∀ x : Word X 2, ∀ R ∈ F, active R →
    cs.length ≤ count cs (fun C => hits C R x) + b

theorem takeReliable {F : Family X} {cs : List (Code X 2 M)} {b : Nat}
    (acc : allows F cs b) (few : 4*b ≤ cs.length) (x : Word X 2) :
    reliable F (cs.take (4*b+1)) x := by
  intro R hr act
  have bound := acc x R hr act
  let t := 4*b+1
  let p := fun (C : Code X 2 M) => hits C R x
  have eq : count cs p = count (cs.take t) p + count (cs.drop t) p := by
    conv => lhs; rw [← List.take_append_drop t cs]
    simp only [count,List.filter_append,List.length_append]
  have small : count (cs.drop t) p ≤ cs.length - t := by
    rw [← List.length_drop]
    exact List.length_filter_le _ _
  change cs.length ≤ count cs p + b at bound
  change 5*(cs.take t).length ≤ 8*count (cs.take t) p
  rw [List.length_take]
  omega

theorem robustBits {F : Family X} {h : Nat} (d : depth F allOf h)
    (u : List X) (du : u.Nodup) (full : ∀ x, x ∈ u)
    {K : Nat} (cs : List (Code X 2 (2^K))) (live : cs ≠ [])
    (l : List (Word X 2)) (nd : l.Nodup) (suc : ∀ x ∈ l, reliable F cs x)
    {s : Nat} (size : 2^u.length ≤ l.length * 2^s) :
    h ≤ 4*(K*cs.length+s) := by
  have h1 := robust d u du full cs live l nd suc
  have h2 := Nat.le_trans (Nat.mul_le_mul_right (5^h) size)
    (show l.length*2^s*5^h ≤ (2^K)^cs.length*(2^u.length*4^h)*2^s by
      rw [Nat.mul_right_comm l.length]
      exact Nat.mul_le_mul_right _ h1)
  rw [← Nat.pow_mul, show 2^(K*cs.length)*(2^u.length*4^h)*2^s =
      2^u.length*(2^(K*cs.length+s)*4^h) by
      rw [Nat.pow_add]
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]] at h2
  have est := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))
  let a := K*cs.length+s
  have pow : 2^h * (4^h)^4 ≤ (5^h)^4 := by
    rw [← Nat.pow_mul, Nat.mul_comm h, Nat.pow_mul, ← Nat.mul_pow,
      ← Nat.pow_mul, Nat.mul_comm h, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) h
  have top : (5^h)^4 ≤ 2^(4*a)*(4^h)^4 := by
    rw [Nat.mul_comm 4 a, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left est _
  have fin := Nat.le_of_mul_le_mul_right (Nat.le_trans pow top)
    (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp fin

theorem finiteMenu (n B : Nat) (hn : 1024 ≤ n) (hb : 2^(B-1) < n) :
    ∃ (X : Type) (u : List X) (F : Family X),
    u.Nodup ∧ (∀ x, x ∈ u) ∧ u.length ≤ n ∧ F.length ≤ n ∧
    ∀ (K b : Nat) (cs : List (Code X 2 (2^K))), cs ≠ [] → 4*b ≤ cs.length →
      allows F cs b → B*B < 6400*(K*min (4*b+1) cs.length) := by
  obtain ⟨i,low,high⟩ := bracket hn
  obtain ⟨m,r,h,⟨X,u,F,nd,full,_,lm,lr,_,d⟩,pm,pr,ph⟩ := construction i
  refine ⟨X,u,F,nd,full,?_,?_,?_⟩
  · rw [lm]
    exact Nat.le_trans pm (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (by omega : 5*4^i ≤ 10*4^i)) low)
  · rw [lr]
    exact Nat.le_trans pr low
  intro K b cs live few acc
  obtain ⟨w,nw,lw,_⟩ := words u nd (0 : Fin 2)
  have take : cs.take (4*b+1) ≠ [] := by
    apply List.length_pos_iff.mp
    have := List.length_pos_iff.mpr live
    rw [List.length_take]
    omega
  have cost := robustBits d u nd full _ take w nw (fun x _ => takeReliable acc few x)
    (s := 0) (by simp [lw])
  rw [List.length_take] at cost
  have bb : B ≤ 40*4^i := by
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40*4^i ≤ B-1)
    omega
  have sq := Nat.mul_le_mul bb bb
  rw [Nat.mul_mul_mul_comm, ← Nat.mul_pow] at sq
  change B*B ≤ 1600*16^i at sq
  omega

#print axioms robustBits
#print axioms finiteMenu
end Broadcast
