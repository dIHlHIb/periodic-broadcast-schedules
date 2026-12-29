import Cost
import Window
/- The proposed all-parameter theorem, stated as a proposition, WITHOUT a proof.
   This file adds no axiom. AI-generated, no human review. -/
namespace Broadcast.Rates
open Classical

def L (n : Nat) := n.log2 + 1
def E (n R b : Nat) := min (L n) (L ((R-1)/(b+1)))
def A (d t : Nat) := ((List.range (L d)).map fun i => min (2^i) t).sum
/-- The paper's V multiplied by b+1. Parameters m,n,R are positive. -/
def price (m n R b : Nat) :=
  (b+1) * A (min m n) (E n R b) + A (min m n) (L n)

def instanceOK {m : Nat} (F : Family (Fin m)) (n : Nat) :=
  F.length ≤ n ∧ ∀ U ∈ F, active U

abbrev Row (m : Nat) := Fin m → Bool

def isolates {m : Nat} (row : Row m) (U : Fin m → Prop) :=
  ∃ j, U j ∧ row j = true ∧ ∀ i, U i → row i = true → i = j

/-- The schedule contains positions in one data-independent bank of XOR masks.
    Isolating a missing bit gives a deterministic decoder for every word. -/
structure Table (m : Nat) where
  bank : List (Row m)
  slots : Nat → List (Fin bank.length)

noncomputable def bad {m : Nat} (T : Table m) (K : Nat) (U : Fin m → Prop) (slot : Nat) :=
  decide (¬ ∃ j ∈ (T.slots slot).take K, isolates (T.bank.get j) U)

def Achieve (C : Nat) :=
  ∀ m n : Nat, 0 < m → 0 < n → ∀ F : Family (Fin m), instanceOK F n →
    ∃ (T : Table m) (P : Nat),
      0 < P ∧ P ≤ 4*(n+1)^2 ∧ (∀ a, T.slots (a+P) = T.slots a) ∧
      T.bank.length ≤ C * A (min m n) (L n) ∧
      (∀ a, (T.slots a).length ≤ C * A (min m n) (L n)) ∧
      ∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K : Nat, (b+1)*K ≤ C*price m n R b ∧
        (∀ a, K ≤ (T.slots a).length) ∧
        ∀ U ∈ F, ∀ a, Window.misses (bad T K U) a R ≤ b

/-- The converse tests only a single R-slot list with repeated input, even
    allowing incorrect predictions with no error indicator. -/
def Converse (C : Nat) :=
  ∀ m n R b : Nat, 0 < m → 0 < n → 0 < R → 4*b ≤ R →
    ∃ F : Family (Fin m), instanceOK F n ∧
      ∀ (K : Nat) (cs : List (Code (Fin m) 2 (2^K))), cs.length = R →
        allows F cs b → price m n R b ≤ C*((b+1)*K)

/-- Single-bank table guarantee. Each of N receiver sets is good on at least
    2u of 64u bank positions. The same draws must pass every test. -/
def BankTable : Prop :=
  ∀ u N : Nat, 0 < u → N < 2^u →
  ∀ good : Fin N → Fin (64*u) → Bool,
    (∀ i, 2*u ≤ ((List.finRange (64*u)).filter (good i)).length) →
    ∃ rows : Nat → List (Fin (64*u)),
      (∀ a, (rows a).length = 384*u) ∧
      (∀ a, rows (a+2^(2*u)) = rows a) ∧
      (∀ i a, (rows a).any (good i) = true) ∧
      ∀ i k, 0 < k → k < u →
        Window.localBound (fun a => !((rows a).take (384*k)).any (good i)) (2^(2*u)) u k

def Goal : Prop := ∃ C : Nat, 0 < C ∧ Achieve C ∧ Converse C
#print Goal
end Broadcast.Rates
