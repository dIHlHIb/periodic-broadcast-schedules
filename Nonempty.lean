import Rates
open Broadcast Broadcast.Rates

def lone : Family (Fin 1) := [allOf]
def bit : Code (Fin 1) 2 (2^1) where
  send x := x 0
  read _ a _ := (0, a)

theorem hasReceiver : instanceOK lone 1 ∧ depth lone allOf 1 := by
  constructor
  · refine ⟨Nat.le_refl _, ?_⟩
    intro U h
    rw [List.mem_singleton.mp h]
    exact ⟨0,trivial⟩
  · exact ⟨allOf, by simp [lone], ⟨0,trivial⟩,fun _ _ => trivial,fun _ _ => trivial⟩

theorem successBit (x : Word (Fin 1) 2) : hits bit allOf x := ⟨trivial,rfl⟩

theorem goodList : allows lone [bit] 0 := by
  intro x R hr _
  rw [List.mem_singleton.mp hr]
  simp [count, successBit]

theorem badZero (c : Code (Fin 1) 2 (2^0)) : ¬ allows lone [c] 0 := by
  intro acc
  have ok : ∀ x, hits c allOf x := by
    intro x
    have h := acc x allOf (by simp [lone]) ⟨0,trivial⟩
    apply Classical.byContradiction
    intro hn
    simp [count,hn] at h
  let x : Word (Fin 1) 2 := fun _ => 0
  let y : Word (Fin 1) 2 := fun _ => 1
  have eq : output c allOf x = output c allOf y := by
    unfold output
    have hc : c.send x = c.send y := by
      apply Fin.ext
      have h1 := (c.send x).isLt
      have h2 := (c.send y).isLt
      simp at h1 h2
      omega
    rw [hc]
    exact congrArg (c.read allOf (c.send y)) (funext fun _ => funext fun h => False.elim (h trivial))
  have bad : (0:Fin 2) = 1 := (ok x).2.symm.trans ((congrArg Prod.snd eq).trans (ok y).2)
  exact (by decide : (0:Fin 2) ≠ 1) bad

/-- info: (2, 2, 7, 36) -/
#guard_msgs in
#eval (price 1 1 1 0, E 255 8 2, A 8 2, price 8 255 8 2)

#print axioms goodList
#print axioms badZero

def tab : Table 1 where
  bank := [fun _ => true]
  slots := fun _ => [⟨0, by simp⟩]

theorem hitOne (a : Nat) : bad tab 1 allOf a = false := by
  have h : ∃ j ∈ (tab.slots a).take 1, isolates (tab.bank.get j) allOf := by
    refine ⟨⟨0, by simp [tab]⟩, by simp [tab], 0, trivial, rfl, ?_⟩
    intro i _ _
    exact Fin.ext (by have := i.isLt; omega)
  classical
  unfold bad
  exact decide_eq_false (not_not_intro h)

theorem missZero (a : Nat) : bad tab 0 allOf a = true := by
  simp [bad]

theorem windowOne (a n : Nat) : Window.misses (bad tab 1 allOf) a n = 0 ∧
    Window.misses (bad tab 0 allOf) a n = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [Window.misses, hitOne, missZero, ih.1, ih.2]

#print axioms windowOne
