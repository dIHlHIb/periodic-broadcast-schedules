import Assemble

namespace Broadcast.Rates
open Classical
variable {m n R b C : Nat}

theorem trace_mono {f g : Nat → Bool} (h : ∀ a, g a = false → f a = false) (a R : Nat) :
    Window.misses f a R ≤ Window.misses g a R := by
  induction R with
  | zero => exact Nat.le_refl _
  | succ R ih =>
    rw [Window.misses, Window.misses]
    apply Nat.add_le_add ih
    cases e : g (a+R) with
    | false => simp [h _ e]
    | true => simp; split <;> omega

theorem meets {T : Table m} {K : Nat} {U : Fin m → Prop}
    (ok : serves (fun a => ((T.slots a).map T.bank.get).take K) U R b) (a : Nat) :
    Window.misses (bad T K U) a R ≤ b := by
  obtain ⟨g,le,good⟩ := ok
  refine Nat.le_trans (trace_mono ?_ a R) (le a)
  intro j h
  obtain ⟨r,hr,hit⟩ := good j h
  change r ∈ ((T.slots j).map T.bank.get).take K at hr
  rw [← List.map_take] at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact decide_eq_false fun no => no ⟨i,hi,hit⟩

theorem period_le (hn : 0 < n) : cycle n ≤ 4*(n+1)^2 := by
  rw [cycle,Nat.mul_comm 2 (L n),Nat.pow_mul]
  have a := Nat.pow_le_pow_left (Nat.le_trans (pow_le_twice hn)
    (Nat.mul_le_mul_left _ (Nat.le_succ n))) 2
  rw [Nat.mul_pow] at a
  exact a

/-- A single periodic table of bank indices, fixed before R and b. -/
theorem achieve (hc : 393216 ≤ C) : Achieve C := by
  intro m n hm hn F ok
  let d := min m n
  let J := stagesN d n
  obtain ⟨bank,size,choose⟩ := batches (by omega) ok
  let rows := fun j => (choose j).choose
  have g (j : Nat) : stage F n d bank j (rows j) := (choose j).choose_spec
  let xs := assemble rows J
  have contained (a : Nat) : xs a ⊆ bank := by
    intro r hr
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hr
    exact (g j).2.2.1 a h
  let T : Table m := ⟨bank,fun a => indices bank (xs a) (contained a)⟩
  have eq (a : Nat) : (T.slots a).map T.bank.get = xs a := recover bank (xs a) (contained a)
  have len (a : Nat) : (T.slots a).length = (xs a).length := by
    rw [← eq,List.length_map]
  refine ⟨T,cycle n,Nat.two_pow_pos _,period_le hn,?_,?_,?_,?_⟩
  · intro a
    apply same_indices (h := contained (a+cycle n)) (g := contained a)
    apply flat_eq
    exact fun j _ => (g j).2.2.2.1 a
  · exact Nat.le_trans size (Nat.mul_le_mul_right _ (by omega))
  · intro a
    rw [len]
    have h := Nat.le_trans (slot_cap g J a) (Nat.mul_le_mul_left _ (final_size d n))
    rw [← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  · intro R b _ _
    obtain ⟨K,cost,fits,service⟩ := assembled g R b
    refine ⟨K,Nat.le_trans cost (Nat.mul_le_mul_right _ hc),?_,?_⟩
    · intro a; rw [len]; exact fits _
    · intro U hU a
      apply meets _ a
      simp only [eq]
      exact service U hU

#print axioms achieve
end Broadcast.Rates
