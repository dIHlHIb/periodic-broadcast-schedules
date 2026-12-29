import BankTable

-- Verify the exported type, then check the expanded statement independently.
#check Broadcast.Rates.bankTable
namespace Broadcast.Rates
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
end Broadcast.Rates

/-- info: 'Broadcast.Rates.bankTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Broadcast.Rates.bankTable
