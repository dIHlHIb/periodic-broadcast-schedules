import Arithmetic

namespace Broadcast.Rates.Lower
open Classical
variable {X : Type} {m u v h : Nat}

theorem trim {F : Family X} {S : X → Prop} (d : depth F S h) :
    depth (F.filter (fun U => decide (active U))) S h := by
  induction h generalizing S with
  | zero => trivial
  | succ h ih =>
    obtain ⟨U,hu,a,sub,next⟩ := d
    exact ⟨U,List.mem_filter.mpr ⟨hu,decide_eq_true a⟩,a,sub,fun x hx => ih (next x hx)⟩

theorem embed {l : List X} (full : ∀ x, x ∈ l) (small : l.length ≤ m) :
    ∃ f : X → Fin m, ∀ x y, f x = f y → x = y := by
  let j := fun x => (List.get_of_mem (full x)).choose
  let f := fun x => (⟨(j x).val,Nat.lt_of_lt_of_le (j x).isLt small⟩ : Fin m)
  have eq (x : X) : l.get (j x) = x := (List.get_of_mem (full x)).choose_spec
  refine ⟨f,?_⟩
  intro x y h
  have he : j x = j y := Fin.ext (congrArg (fun z : Fin m => z.val) h)
  exact (eq x).symm.trans ((congrArg l.get he).trans (eq y))

/-- Transfer to the specified word length and delete idle options. -/
theorem install (w : realized u v h) (le : u ≤ m) :
    ∃ F : Family (Fin m), instanceOK F v ∧ depth F allOf h := by
  obtain ⟨X,l,F,_,full,_,size,num,_,deep⟩ := w
  obtain ⟨f,inj⟩ := embed full (Nat.le_trans (Nat.le_of_eq size) le)
  let send := fun (U : X → Prop) (y : Fin m) => ∃ x, U x ∧ f x = y
  let G := F.map send
  have mapped : depth G allOf h := by
    refine mapDepth f ?_ inj deep (fun _ _ => trivial)
    exact fun U hu => ⟨send U,List.mem_map.mpr ⟨U,hu,rfl⟩,fun _ => Iff.rfl⟩
  refine ⟨_,⟨?_,?_⟩,trim mapped⟩
  · apply Nat.le_trans (List.length_filter_le _ _)
    simp [G,num]
  · exact fun U hU => of_decide_eq_true (List.mem_filter.mp hU).2

theorem singleton (hm : 0 < m) : depth ([allOf] : Family (Fin m)) allOf 1 :=
  ⟨allOf,by simp,⟨⟨0,hm⟩,trivial⟩,fun _ _ => trivial,fun _ _ => trivial⟩

theorem copies (w : realized u v h) (i : Nat) :
    realized (2^i*u) (v^(2^i)) (2^i*h) := by
  induction i with
  | zero => simpa using w
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two, Nat.mul_right_comm _ 2 u,
      Nat.mul_right_comm _ 2 h, Nat.mul_two, Nat.mul_two]
    exact twice ih

theorem block {a : Nat} (ha : 0 < a) :
    ∃ x y h, realized x y h ∧ x ≤ 2^a ∧ y ≤ 2^a ∧ a*a ≤ 1600*h := by
  by_cases big : 10 ≤ a
  · obtain ⟨i,lo,hi⟩ := bracket (n := 2^a) (Nat.pow_le_pow_right (by decide) big)
    obtain ⟨x,y,h,w,ex,ey,eh⟩ := construction i
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi
    have sq := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)
    rw [Nat.mul_mul_mul_comm, ← Nat.mul_pow] at sq
    change a*a ≤ 1600*16^i at sq
    exact ⟨x,y,h,w,Nat.le_trans ex (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega)) lo),Nat.le_trans ey lo,by omega⟩
  · have two : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a)
    have := Nat.mul_le_mul (by omega : a ≤ 9) (by omega : a ≤ 9)
    exact ⟨1,2,1,seed,by omega,two,by omega⟩

end Broadcast.Rates.Lower
