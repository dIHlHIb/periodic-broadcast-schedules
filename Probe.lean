import Period
import Nonempty

/- Check the exported statements against independent types. -/
#check Broadcast.Rates.bankTable
#check Broadcast.Rates.goal
#print Broadcast.Rates.Goal
#print Broadcast.Rates.Achieve
#print Broadcast.Rates.Converse
#check Broadcast.Rates.common_table
#check Broadcast.Rates.optimum
#check Broadcast.Rates.zero_misses
#check Broadcast.Rates.quarter_misses
#check Broadcast.Rates.period_necessary

namespace Broadcast.Rates
open Classical

/- Check the meanings used below, including the unrestricted encoder and
   the side information available to an observation-dependent reader. -/
section
variable {m n K R b : Nat} {F : Family (Fin m)}

example (send : (Fin m → Fin 2) → Fin (2^K))
    (read : (U : Fin m → Prop) → Fin (2^K) → ((j : Fin m) → ¬U j → Fin 2) →
      Fin m × Fin 2) : Code (Fin m) 2 (2^K) := ⟨send,read⟩

example : instanceOK F n ↔ F.length ≤ n ∧ ∀ U ∈ F, ∃ j, U j := Iff.rfl

example (c : Code (Fin m) 2 (2^K)) (U : Fin m → Prop) (x : Fin m → Fin 2) :
    hits c U x ↔
      let y := c.read U (c.send x) (fun j _ => x j)
      U y.1 ∧ y.2 = x y.1 := Iff.rfl

example (cs : List (Code (Fin m) 2 (2^K))) :
    allows F cs b ↔ ∀ x : Fin m → Fin 2, ∀ U ∈ F, (∃ j, U j) →
      cs.length ≤ (cs.filter fun c => decide (hits c U x)).length + b := Iff.rfl

example (f : Nat → Bool) (a : Nat) : Window.misses f a 0 = 0 := rfl
example (f : Nat → Bool) (a : Nat) : Window.misses f a (R+1) =
    Window.misses f a R + (if f (a+R) then 1 else 0) := rfl

example (T : Table m) (U : Fin m → Prop) (a : Nat) :
    bad T K U a = decide (¬ ∃ j ∈ (T.slots a).take K,
      ∃ i, U i ∧ T.bank.get j i = true ∧ ∀ h, U h → T.bank.get j h = true → h = i) := rfl

example (cs : Nat → Code (Fin m) 2 (2^K)) : valid F cs R b ↔
    ∀ xs : Nat → Fin m → Fin 2, ∀ U ∈ F, ∀ a,
      Window.misses (fun i => !decide (hits (cs i) U (xs i))) a R ≤ b := Iff.rfl

example : sufficient m n R b K ↔ ∀ G : Family (Fin m), instanceOK G n →
    ∃ cs : Nat → Code (Fin m) 2 (2^K), valid G cs R b := Iff.rfl

example : optimal m n R b K ↔
    sufficient m n R b K ∧ ∀ k, sufficient m n R b k → K ≤ k := Iff.rfl

example : L n = n.log2 + 1 := rfl
example : E n R b = min (L n) (L ((R-1)/(b+1))) := rfl
example (d t : Nat) : A d t = ((List.range (L d)).map fun i => min (2^i) t).sum := rfl
example : price m n R b =
    (b+1) * A (min m n) (E n R b) + A (min m n) (L n) := rfl
end

example : BankTable := bankTable
example :
  ∀ u N : Nat, 0 < u → N < 2^u →
  ∀ good : Fin N → Fin (64*u) → Bool,
    (∀ i, 2*u ≤ ((List.finRange (64*u)).filter (good i)).length) →
    ∃ rows : Nat → List (Fin (64*u)),
      (∀ a, (rows a).length = 384*u) ∧
      (∀ a, rows (a+2^(2*u)) = rows a) ∧
      (∀ i a, (rows a).any (good i) = true) ∧
      ∀ i k, 0 < k → k < u →
        Window.localBound (fun a => !((rows a).take (384*k)).any (good i)) (2^(2*u)) u k
  := bankTable

example : Goal := goal

example : ∃ C : Nat, 0 < C ∧
    (∀ m n : Nat, 0 < m → 0 < n → ∀ F : Family (Fin m), instanceOK F n →
      ∃ (T : Table m) (P : Nat),
        0 < P ∧ P ≤ 4*(n+1)^2 ∧ (∀ a, T.slots (a+P) = T.slots a) ∧
        T.bank.length ≤ C * A (min m n) (L n) ∧
        (∀ a, (T.slots a).length ≤ C * A (min m n) (L n)) ∧
        ∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K : Nat, (b+1)*K ≤ C*price m n R b ∧
          (∀ a, K ≤ (T.slots a).length) ∧
          ∀ U ∈ F, ∀ a, Window.misses (bad T K U) a R ≤ b) ∧
    (∀ m n R b : Nat, 0 < m → 0 < n → 0 < R → 4*b ≤ R →
      ∃ F : Family (Fin m), instanceOK F n ∧
        ∀ (K : Nat) (cs : List (Code (Fin m) 2 (2^K))), cs.length = R →
          allows F cs b → price m n R b ≤ C*((b+1)*K)) := goal

example : Achieve 250675200 ∧ Converse 250675200 := ⟨achieve (by decide),converse⟩

example {m n : Nat} {F : Family (Fin m)} (hm : 0 < m) (hn : 0 < n) (ok : instanceOK F n) :
    ∃ (T : Table m) (P : Nat),
      0 < P ∧ P ≤ 4*(n+1)^2 ∧ (∀ a, T.slots (a+P) = T.slots a) ∧
      T.bank.length ≤ 393216 * A (min m n) (L n) ∧
      (∀ a, (T.slots a).length ≤ 393216 * A (min m n) (L n)) ∧
      ∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K : Nat,
        (b+1)*K ≤ 393216*price m n R b ∧ (∀ a, K ≤ (T.slots a).length) ∧
        valid F (Binary.schedule hm T (Nat.le_refl K)) R b := common_table hm hn ok

example {m n R b : Nat} (hm : 0 < m) (hn : 0 < n) (hr : 0 < R) (hb : 4*b ≤ R) :
    ∃ K, optimal m n R b K ∧ (b+1)*K ≤ 393216*price m n R b ∧
      price m n R b ≤ 250675200*((b+1)*K) := optimum hm hn hr hb

example {m n R : Nat} (mn : n ≤ m) (hn : 0 < n) (hr : 0 < R) :
    ∃ K, optimal m n R 0 K ∧
      K ≤ 786432*(L n * L n) ∧ L n * L n ≤ 1002700800*K := zero_misses mn hn hr

example {m n R : Nat} (mn : n ≤ m) (hn : 0 < n) (hr : 0 < R) :
    ∃ K, optimal m n R (R/4) K ∧
      R*K ≤ 3145728*(R*L n + L n*L n) ∧
      R*L n + L n*L n ≤ 1002700800*(R*K) := quarter_misses mn hn hr

example {m n : Nat} (mn : n ≤ m) (hn : 0 < n) :
    ∃ F : Family (Fin m), instanceOK F n ∧
      ∀ (T : Table m) (P C : Nat), 0 < P → (∀ a, T.slots (a+P) = T.slots a) →
        (∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K, (b+1)*K ≤ C*price m n R b ∧
          ∀ U ∈ F, ∀ a, Window.misses (bad T K U) a R ≤ b) →
        L n ≤ 2457600*(C*(L P+3)) := period_necessary mn hn

end Broadcast.Rates

/-- info: 'Broadcast.Rates.Bank.generate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.Bank.generate

/-- info: 'Broadcast.Rates.goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.goal

/-- info: 'Broadcast.Rates.common_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.common_table

/-- info: 'Broadcast.Rates.optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.optimum

/-- info: 'Broadcast.Rates.zero_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.zero_misses

/-- info: 'Broadcast.Rates.quarter_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.quarter_misses

/-- info: 'Broadcast.Rates.period_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.period_necessary

/-- info: 'Broadcast.Rates.bankTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.bankTable
