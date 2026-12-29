import Bounds

namespace Broadcast.Rates.Sampling
open Classical
variable {X Y : Type} {u N P : Nat}

/-- Double-count failing (table, test) pairs. Tests may be arbitrarily dependent. -/
theorem avoid {ts : List X} {tests : List Y} {B : Nat}
    (live : 0 < ts.length) (few : tests.length < B)
    (cover : ∀ j, j ∈ tests) (bad : X → Y → Prop)
    (small : ∀ j, B * count ts (fun t => bad t j) ≤ ts.length) :
    ∃ t ∈ ts, ∀ j, ¬ bad t j := by
  apply Classical.byContradiction
  intro no
  have hit (t : X) (ht : t ∈ ts) : 1 ≤ count tests (bad t) := by
    have ex : ∃ j, bad t j := by
      apply Classical.byContradiction
      intro h
      exact no ⟨t, ht, fun j hj => h ⟨j,hj⟩⟩
    obtain ⟨j,hj⟩ := ex
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨cover j, decide_eq_true hj⟩)
  have lo := total_mono (l := ts) (f := fun _ => 1)
    (g := fun t => count tests (bad t)) hit
  rw [total_const, Nat.mul_one, swap_count ts tests bad] at lo
  have hi := total_mono (l := tests) (f := fun j => B * count ts (fun t => bad t j))
    (g := fun _ => ts.length) (fun j _ => small j)
  rw [total_mul, total_const] at hi
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right few live)
    (Nat.le_trans (Nat.mul_le_mul_left B lo) hi)

abbrev Test (N u P : Nat) := Fin N × Fin u × Fin P × Fin P

def tests (N u P : Nat) : List (Test N u P) :=
  pairs (List.finRange N) (pairs (List.finRange u)
    (pairs (List.finRange P) (List.finRange P) Prod.mk) Prod.mk) Prod.mk

theorem covered (j : Test N u P) : j ∈ tests N u P := by
  obtain ⟨i,k,a,w⟩ := j
  have pair {A B : Type} {xs : List A} {ys : List B} {x : A} {y : B}
      (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys Prod.mk :=
    mem_pairs.mpr ⟨x,hx,y,hy,rfl⟩
  exact pair (fin_mem i) (pair (fin_mem k) (pair (fin_mem a) (fin_mem w)))

theorem few_tests (hu : 0 < u) (hn : N < 2^u) :
    (tests N u (2^(2*u))).length < 2^(7*u) := by
  simp only [tests, size_pairs, List.length_finRange]
  have a := Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.mul_le_mul_right _ a))
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

/-- Choose one table before fixing any receiver, prefix, start or length. -/
theorem simultaneous (hu : 0 < u) (hn : N < 2^u) {xs : List X}
    (d : X) (live : 0 < xs.length) (p : Fin N → Nat → X → Bool)
    (rare : ∀ i k, 0 < k → k ≤ u →
      2^(12*k) * total xs (fun x => bit (p i k x)) ≤ xs.length) :
    ∃ t ∈ tables xs d (2^(2*u)), ∀ i k, 0 < k → k ≤ u →
      ∀ a < 2^(2*u), ∀ w, 0 < w → w ≤ 2^(2*u) →
        8*k * Window.misses (fails (p i k) (2^(2*u)) t) a w ≤ 7*u + w/2^k := by
  let P := 2^(2*u)
  let bad := fun (t : Nat → X) (j : Test N u P) =>
    let k := j.2.1.val + 1
    let w := j.2.2.2.val + 1
    7*u + w/2^k < 8*k * Window.misses (fails (p j.1 k) P t) j.2.2.1.val w
  have nonempty : 0 < (tables xs d P).length := by
    rw [size_tables]
    exact Nat.pow_pos live
  have per (j : Test N u P) :
      2^(7*u) * count (tables xs d P) (fun t => bad t j) ≤ (tables xs d P).length := by
    obtain ⟨i,k,a,w⟩ := j
    exact one_test d live (Nat.succ_pos k.val)
      (rare i _ (Nat.succ_pos k.val) k.isLt) a.isLt w.isLt u
  obtain ⟨t, ht, ok⟩ := avoid nonempty (few_tests hu hn) covered bad per
  refine ⟨t, ht, ?_⟩
  intro i k hk ku a ha w hw wp
  cases k with
  | zero => omega
  | succ k =>
    cases w with
    | zero => omega
    | succ w => exact Nat.le_of_not_lt (ok (i, ⟨k,ku⟩, ⟨a,ha⟩, ⟨w,wp⟩))

end Broadcast.Rates.Sampling
