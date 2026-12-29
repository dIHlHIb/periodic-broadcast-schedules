import Sums

namespace Broadcast.Rates.Sampling
variable {X : Type}

/-- The complete finite sample space of ordered draws with replacement. -/
def draws (bank : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => pairs bank (draws bank n) List.cons

theorem size_draws (bank : List X) (n : Nat) :
    (draws bank n).length = bank.length^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih => rw [draws, size_pairs, ih, Nat.pow_succ']

theorem length_draw {bank : List X} {n : Nat} {v : List X} (hv : v ∈ draws bank n) :
    v.length = n := by
  induction n generalizing v with
  | zero =>
    simp only [draws, List.mem_singleton] at hv
    simp [hv]
  | succ n ih =>
    rw [draws, mem_pairs] at hv
    obtain ⟨x, _, l, hl, rfl⟩ := hv
    rw [List.length_cons, ih hl]

def miss (good : X → Bool) (t : Nat) (v : List X) : Bool :=
  !((v.take t).any good)

def bit (b : Bool) : Nat := if b then 1 else 0

theorem bad_count (bank : List X) (g : X → Bool) :
    total bank (fun x => bit (!g x)) + (bank.filter g).length = bank.length := by
  induction bank with
  | nil => rfl
  | cons x xs ih =>
    cases e : g x <;> simp [total, bit, e] at * <;> omega

theorem prefix_count (bank : List X) (g : X → Bool) (t s : Nat) :
    total (draws bank (t+s)) (fun v => bit (miss g t v)) =
      (total bank (fun x => bit (!g x)))^t * bank.length^s := by
  induction t with
  | zero => simp [miss, bit, total_const, size_draws]
  | succ t ih =>
    have step (x : X) (v : List X) :
        bit (miss g (t+1) (x::v)) = bit (!g x) * bit (miss g t v) := by
      cases e : g x <;> simp [miss, bit, e]
    rw [Nat.succ_add, draws, sum_pairs]
    simp only [step, total_mul, total_right, ih, Nat.pow_succ', Nat.mul_assoc]

theorem scale32 (u : Nat) : 2 * (62*u)^32 ≤ (64*u)^32 := by
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide : 2 * 62^32 ≤ 64^32)

/-- Every prefix of k chunks has miss fraction at most 2^(-12k). -/
theorem prefix_bound {u k : Nat} (hk : k ≤ u) (g : Fin (64*u) → Bool)
    (rich : 2*u ≤ ((List.finRange (64*u)).filter g).length) :
    2^(12*k) * total (draws (List.finRange (64*u)) (384*u))
      (fun v => bit (miss g (384*k) v)) ≤
    (draws (List.finRange (64*u)) (384*u)).length := by
  let b := List.finRange (64*u)
  let z := total b (fun x => bit (!g x))
  have small : z ≤ 62*u := by
    have sum : z + (b.filter g).length = 64*u := (bad_count b g).trans List.length_finRange
    change 2*u ≤ (b.filter g).length at rich
    omega
  have block : 2 * z^32 ≤ (64*u)^32 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)) (scale32 u)
  have p := Nat.pow_le_pow_left block (12*k)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 32*(12*k) = 384*k by omega] at p
  let s := 384*u-384*k
  rw [show 384*u = 384*k+s by unfold s; omega, prefix_count, size_draws,
      Nat.pow_add, List.length_finRange, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ p

end Broadcast.Rates.Sampling
