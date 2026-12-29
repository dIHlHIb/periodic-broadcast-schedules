import Tables

namespace Broadcast.Rates.Sampling
variable {X : Type} {P k a w : Nat}

/-- No residue is repeated before leaving a cyclic window of length P. -/
theorem distinct (ha : a < P) (hw : w < P) {r : Nat} (hr : r < w) :
    (a+r)%P ≠ (a+w)%P := by
  have rem (x : Nat) (hx : x < 2*P) : x%P = x ∨ (P ≤ x ∧ x%P = x-P) := by
    by_cases lt : x < P
    · exact .inl (Nat.mod_eq_of_lt lt)
    · exact .inr ⟨by omega, (Nat.mod_eq_sub_mod (by omega : x ≥ P)).trans
        (Nat.mod_eq_of_lt (by omega))⟩
  have e := rem (a+r) (by omega)
  have f := rem (a+w) (by omega)
  have h := Nat.mod_lt (a+r) (by omega : 0 < P)
  omega

def fails (p : X → Bool) (P : Nat) (t : Nat → X) (a : Nat) : Bool := p (t (a%P))

theorem unchanged (p : X → Bool) (t : Nat → X) (y : X) {j : Nat}
    (fresh : ∀ r < w, (a+r)%P ≠ j) :
    Window.misses (fails p P (put j y t)) a w = Window.misses (fails p P t) a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Window.misses, Window.misses, ih (fun r h => fresh r (by omega))]
    simp only [fails, put_other (fresh w (by omega))]

def weight (k : Nat) (p : X → Bool) (x : X) : Nat := 2^(8*k * bit (p x))

theorem mean_weight {xs : List X} {p : X → Bool} (hk : 0 < k)
    (rare : 2^(12*k) * total xs (fun x => bit (p x)) ≤ xs.length) :
    (2*2^k) * total xs (weight k p) ≤ (2*2^k+1) * xs.length := by
  have le : 2*2^k * 2^(8*k) ≤ 2^(12*k) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.le_trans (Nat.mul_le_mul_right _ le) rare
  have e : total xs (weight k p) ≤ total xs (fun x => 1 + 2^(8*k) * bit (p x)) := by
    apply total_mono
    intro x _
    cases h : p x <;> simp [weight, bit, h]
  rw [total_add, total_const, Nat.mul_one, total_mul] at e
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [Nat.mul_add, ← Nat.mul_assoc _ (2^(8*k)), Nat.succ_mul (2*2^k)]
  exact Nat.add_le_add_left b _

def score (p : X → Bool) (P a k w : Nat) (t : Nat → X) : Nat :=
  2^(8*k * Window.misses (fails p P t) a w)

theorem score_step (xs : List X) (d : X) (p : X → Bool) (k : Nat)
    (ha : a < P) (hw : w < P) :
    xs.length * total (tables xs d P) (score p P a k (w+1)) =
      total xs (weight k p) * total (tables xs d P) (score p P a k w) := by
  have step : score p P a k (w+1) = fun t =>
      weight k p (t ((a+w)%P)) * score p P a k w t := by
    funext t
    unfold score
    rw [Window.misses, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rfl
  rw [step]
  apply factor xs d (Nat.mod_lt (a+w) (by omega : 0 < P))
  intro t y
  unfold score
  rw [unchanged p t y (fun _ hr => distinct ha hw hr)]

/-- Integer form of the product moment estimate over all P-slot tables. -/
theorem moment {xs : List X} {p : X → Bool} (d : X) (live : 0 < xs.length)
    (hk : 0 < k) (rare : 2^(12*k) * total xs (fun x => bit (p x)) ≤ xs.length)
    (ha : a < P) (hw : w ≤ P) :
    (2*2^k)^w * total (tables xs d P) (score p P a k w) ≤
      (2*2^k+1)^w * (tables xs d P).length := by
  let H := 2*2^k
  let ts := tables xs d P
  induction w with
  | zero =>
    unfold score
    simp [Window.misses, total_const]
  | succ w ih =>
    apply Nat.le_of_mul_le_mul_left _ live
    calc
      xs.length * (H^(w+1) * total ts (score p P a k (w+1))) =
          H * (H^w * (xs.length * total ts (score p P a k (w+1)))) := by
            rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm xs.length,
              Nat.mul_left_comm xs.length]
      _ = (H * total xs (weight k p)) * (H^w * total ts (score p P a k w)) := by
            unfold ts
            rw [score_step xs d p k ha hw, Nat.mul_left_comm (H^w),
              Nat.mul_assoc H (total xs (weight k p))]
      _ ≤ ((H+1) * xs.length) * ((H+1)^w * ts.length) :=
            Nat.mul_le_mul (mean_weight hk rare) (ih (by omega))
      _ = xs.length * ((H+1)^(w+1) * ts.length) := by
            rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm (H+1), Nat.mul_assoc]

end Broadcast.Rates.Sampling
