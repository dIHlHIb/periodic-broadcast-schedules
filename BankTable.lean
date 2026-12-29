import Joint

/- A proof of the single-bank guarantee in Rates.lean. AI-generated, no human review. -/
namespace Broadcast.Rates
namespace Sampling

theorem integer_bound {m k u w : Nat} (hk : 0 < k)
    (h : 8*k*m ≤ 7*u + w/2^k) :
    m * (k*2^k) ≤ w*k + u*2^k := by
  rw [Nat.mul_assoc] at h
  have le : k*m ≤ u + w/2^k := by
    have hq := Nat.zero_le (w/2^k)
    omega
  have b := Nat.mul_le_mul_right (2^k) le
  rw [Nat.add_mul, Nat.mul_comm k m, Nat.mul_assoc] at b
  have wle : w ≤ w*k := by simpa using Nat.mul_le_mul_left w hk
  have := Nat.div_mul_le_self w (2^k)
  omega

theorem full_hit {X : Type} {g : X → Bool} {rows : Nat → List X} {a u : Nat}
    (hu : 0 < u) (len : (rows a).length = 384*u)
    (h : 8*u * Window.misses (fun j => miss g (384*u) (rows j)) a 1 ≤ 7*u + 1/2^u) :
    (rows a).any g = true := by
  have big : 1 < 2^u := Nat.lt_of_le_of_lt hu Nat.lt_two_pow_self
  have take : (rows a).take (384*u) = rows a := List.take_of_length_le (Nat.le_of_eq len)
  cases e : (rows a).any g with
  | true => rfl
  | false =>
    simp [Window.misses, miss, take, e, Nat.div_eq_of_lt big] at h
    omega

end Sampling
open Sampling

/-- A single periodic table with all prefix windows controlled and no terminal misses. -/
theorem bankTable : BankTable := by
  intro u N hu hn good rich
  let xs := draws (List.finRange (64*u)) (384*u)
  let P := 2^(2*u)
  let p := fun (i : Fin N) (k : Nat) => miss (good i) (384*k)
  have live : 0 < xs.length := by
    unfold xs
    rw [size_draws, List.length_finRange]
    exact Nat.pow_pos (by omega)
  have pos : 0 < P := Nat.pow_pos (by decide)
  obtain ⟨t, ht, ok⟩ := simultaneous hu hn [] live p
    (fun i _ _ ku => prefix_bound ku (good i) (rich i))
  let rows := fun a : Nat => t (a%P)
  have len (a : Nat) : (rows a).length = 384*u :=
    length_draw (entry (t := t) (j := a%P) ht (Nat.mod_lt a pos))
  have periodic (a : Nat) : rows (a+P) = rows a := by
    unfold rows
    rw [Nat.add_mod_right]
  refine ⟨rows, len, periodic, ?_, ?_⟩
  · intro i a
    have hit := full_hit (g := good i) hu (len (a%P))
      (ok i u hu (Nat.le_refl _) _ (Nat.mod_lt a pos) 1 (by decide) pos)
    unfold rows at hit
    rwa [Nat.mod_mod] at hit
  · intro i k hk ku a ha w hw
    cases w with
    | zero => simp [Window.misses]
    | succ w =>
      exact integer_bound hk (ok i k hk (Nat.le_of_lt ku) a ha (w+1) (Nat.succ_pos _) hw)

#print axioms bankTable
end Broadcast.Rates
