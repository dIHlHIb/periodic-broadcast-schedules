import Coverage

namespace Broadcast.Rates
open Sampling Classical
variable {X : Type}

/-- Finite Markov bound after clearing denominators. -/
theorem markov (ts : List X) (f : X → Nat) (p : X → Prop) {b k : Nat}
    (large : ∀ t ∈ ts, p t → k ≤ f t)
    (small : b * total ts (fun t => 2^f t) ≤ 2^k * ts.length) :
    b * count ts p ≤ ts.length := by
  have h : total ts (fun t => 2^k * (if p t then 1 else 0)) ≤ total ts (fun t => 2^f t) := by
    apply total_mono
    intro t ht'
    by_cases ht : p t
    · rw [if_pos ht, Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (large t ht' ht)
    · simp [ht]
  rw [total_mul, total_count] at h
  have v := Nat.le_trans (Nat.mul_le_mul_left b h) small
  rw [Nat.mul_left_comm] at v
  exact Nat.le_of_mul_le_mul_left v (Nat.pow_pos (by decide))

namespace Bank
variable {u s m : Nat}

theorem mean {xs : List X} {g : X → Bool} (many : xs.length ≤ 8 * (xs.filter g).length) :
    8 * total xs (fun x => 2 ^ bit (!g x)) ≤ 15 * xs.length := by
  have eq : (fun x => 2 ^ bit (!g x)) = (fun x => 1 + bit (!g x)) := by
    funext x
    cases g x <;> rfl
  rw [eq, total_add, total_const, Nat.mul_one]
  have := bad_count xs g
  omega

theorem scale {a d : Nat} (h : 8*a ≤ 15*d) (u : Nat) :
    a^(64*u) ≤ 2^(60*u) * d^(64*u) := by
  have p : a^16 ≤ 2^15 * d^16 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^16)
    rw [← Nat.mul_pow, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.pow_le_pow_left h _)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 15^16 ≤ 8^16 * 2^15)
  have t := Nat.pow_le_pow_left p (4*u)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    show 16*(4*u) = 64*u by omega, show 15*(4*u) = 60*u by omega] at t
  exact t

theorem few {xs : List X} {g : X → Bool} (many : xs.length ≤ 8 * (xs.filter g).length)
    (u : Nat) :
    2^u * count (draws xs (64*u)) (fun v => (v.filter g).length < 2*u) ≤
      (draws xs (64*u)).length := by
  apply markov _ (fun v => total v (fun x => bit (!g x))) _ (k := 61*u)
  · intro v hv h
    have z := bad_count v g
    have := length_draw hv
    omega
  · rw [sum_product, size_draws]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (scale (mean many) u))
    rw [← Nat.mul_assoc, ← Nat.pow_add, show u+60*u = 61*u by omega]
    exact Nat.le_refl _

/-- A common bank with the exact density required by BankTable, including duplicates. -/
theorem generate (hs : 0 < s) {G : List (List (Fin m))} (small : G.length < 2^u)
    (sizes : ∀ l ∈ G, l.Nodup ∧ s ≤ l.length ∧ l.length < 2*s) :
    ∃ bank : List Mask, bank.length = 64*u ∧
      ∀ l ∈ G, 2*u ≤ (bank.filter (good l)).length := by
  let ts := draws (masks m s) (64*u)
  have pos : 0 < ts.length := by
    unfold ts masks
    rw [size_draws, size_tables, ncoins hs]
    exact Nat.pow_pos (Nat.pow_pos (by omega))
  let bad := fun (v : List Mask) (i : Fin G.length) =>
    (v.filter (good (G.get i))).length < 2*u
  have prob (i : Fin G.length) : 2^u * count ts (fun v => bad v i) ≤ ts.length := by
    obtain ⟨nd,lo,hi⟩ := sizes _ (G.get_mem i)
    exact few (eighth hs nd lo hi) u
  obtain ⟨v,hv,h⟩ := avoid pos (by rw [List.length_finRange]; exact small :
    (List.finRange G.length).length < 2^u) fin_mem bad prob
  refine ⟨v,length_draw hv,?_⟩
  intro l hl
  obtain ⟨i,rfl⟩ := List.get_of_mem hl
  exact Nat.le_of_not_lt (h i)

#print axioms generate
end Bank
end Broadcast.Rates
