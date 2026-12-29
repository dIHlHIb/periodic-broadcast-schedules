import Draws

namespace Broadcast.Rates.Sampling
variable {X : Type}

def put (j : Nat) (y : X) (t : Nat → X) (i : Nat) : X :=
  if i = j then y else t i

theorem put_same (j : Nat) (y : X) (t : Nat → X) : put j y t j = y := by
  simp [put]

theorem put_other {i j : Nat} (h : i ≠ j) (y : X) (t : Nat → X) :
    put j y t i = t i := by simp [put, h]

theorem put_swap {i j : Nat} (h : i ≠ j) (x y : X) (t : Nat → X) :
    put j y (put i x t) = put i x (put j y t) := by
  funext k
  by_cases e : k = i
  · subst k
    rw [put_other h, put_same, put_same]
  · simp [put, e]

/-- All assignments on [0,n). Values outside that range are never sampled. -/
def tables (xs : List X) (defaultValue : X) : Nat → List (Nat → X)
  | 0 => [fun _ => defaultValue]
  | n+1 => pairs xs (tables xs defaultValue n) (put n)

theorem size_tables (xs : List X) (d : X) (n : Nat) :
    (tables xs d n).length = xs.length^n := by
  induction n with
  | zero => simp [tables]
  | succ n ih => rw [tables, size_pairs, ih, Nat.pow_succ']

theorem entry {xs : List X} {d : X} {n j : Nat} {t : Nat → X}
    (ht : t ∈ tables xs d n) (hj : j < n) : t j ∈ xs := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [tables, mem_pairs] at ht
    obtain ⟨x, hx, s, hs, rfl⟩ := ht
    by_cases e : j = n
    · rwa [e, put_same]
    · rw [put_other e]
      exact ih hs (by omega)

/-- Separate the weight at j from any function invariant under changes at j.
    This is independence in integer sums, with both denominators cleared. -/
theorem factor (xs : List X) (d : X) {n j : Nat} (hj : j < n)
    (f : (Nat → X) → Nat) (g : X → Nat)
    (free : ∀ t y, f (put j y t) = f t) :
    xs.length * total (tables xs d n) (fun t => g (t j) * f t) =
      total xs g * total (tables xs d n) f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [tables, sum_pairs, sum_pairs]
    by_cases e : j = n
    · subst j
      simp only [put_same, free, total_mul, total_const, total_right]
      rw [Nat.mul_left_comm]
    · simp only [put_other e]
      rw [← total_mul, ← total_mul]
      apply congrArg (total xs)
      funext x
      apply ih (by omega) (fun t => f (put n x t))
      intro t y
      rw [put_swap e, free]

end Broadcast.Rates.Sampling
