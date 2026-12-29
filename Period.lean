import Regimes

namespace Broadcast.Rates
open Classical
variable {m n P K C : Nat}

/-- A miss at one phase repeats at least t times in t periods. -/
theorem repeated_phase {f : Nat → Bool} (cyc : ∀ i, f (i+P) = f i)
    (hp : 0 < P) (a : Nat) (miss : f a = true) (t : Nat) :
    t ≤ Window.misses f a (P*t) := by
  have first : 1 ≤ Window.misses f a P := by
    have eq := Window.add (bad := f) a 1 (P-1)
    rw [show 1+(P-1) = P by omega] at eq
    simp [Window.misses,miss] at eq
    omega
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm (P*t), Window.add, Window.shift cyc]
    omega

def canServe (F : Family (Fin m)) (n C : Nat) (T : Table m) :=
  ∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K, (b+1)*K ≤ C*price m n R b ∧
    ∀ U ∈ F, ∀ a, Window.misses (bad T K U) a R ≤ b

theorem one_phase (hm : 0 < m) {F : Family (Fin m)} {T : Table m}
    (hit : ∀ U ∈ F, bad T K U 0 = false) :
    allows F [Binary.schedule hm T (Nat.le_refl K) 0] 0 := by
  intro x U hu _
  have ok := Binary.decode hm (Nat.le_refl K) U 0 (hit U hu) x
  simp [count,ok]

theorem period_price (mn : n ≤ m) (P : Nat) :
    price m n (P*(4*L n)) (L n-1) ≤ L n * (L n*(L P+3)) := by
  let q := (P*(4*L n)-1)/((L n-1)+1)
  have pos := Lpos n
  have e : L n-1+1 = L n := by omega
  have b : q ≤ P*4 := by
    unfold q
    rw [e, ← Nat.mul_assoc]
    apply Nat.le_of_mul_le_mul_right _ pos
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  have low : E n (P*(4*L n)) (L n-1) ≤ L P+2 := by
    apply Nat.le_trans (Nat.min_le_right _ _)
    change L q ≤ L P + 2
    by_cases z : q = 0
    · rw [z]; simp [L,Nat.log2_zero]
    · apply (Nat.log2_lt z).mpr
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_right (Lgt P) (by decide))
  have cap := Nat.le_trans (Lower.coarse n _) (Nat.mul_le_mul_left (L n) low)
  rw [price,Nat.min_eq_right mn,e]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cap) (Lower.coarse _ _))
  rw [← Nat.mul_add, ← Nat.mul_succ]
  exact Nat.le_refl _

/-- The price guarantee alone forces a long period on some instances. -/
theorem period_necessary (mn : n ≤ m) (hn : 0 < n) :
    ∃ F : Family (Fin m), instanceOK F n ∧
      ∀ (T : Table m) (P C : Nat), 0 < P → (∀ a, T.slots (a+P) = T.slots a) →
        canServe F n C T → L n ≤ 2457600*(C*(L P+3)) := by
  have hm := Nat.lt_of_lt_of_le hn mn
  obtain ⟨F,h,w⟩ := Lower.hard hm hn (Lmono (Nat.min_le_right m n)) (Nat.le_refl _)
  refine ⟨F,w.1,?_⟩
  intro T P C hp cyc service
  have pos := Lpos n
  have ge : 4*L n ≤ P*(4*L n) := by simpa using Nat.mul_le_mul_right (4*L n) hp
  obtain ⟨K,pay,success⟩ := service (P*(4*L n)) (L n-1) (by omega) (by omega)
  have hit (U) (hu : U ∈ F) : bad T K U 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro fail
    have pc : ∀ i, bad T K U (i+P) = bad T K U i := by
      intro i; unfold bad; rw [cyc]
    have := repeated_phase pc hp 0 fail (4*L n)
    have := success U hu 0
    omega
  have z := Lower.price_full (by omega) w (Nat.lt_succ_self 0)
    (Nat.zero_le _) rfl (one_phase hm hit)
  rw [Nat.min_eq_right mn,Nat.one_mul] at z
  have low := (A_bounds hn (Lpos n) (Nat.le_refl _)).2
  have a := Nat.le_trans pay (Nat.mul_le_mul_left _ (period_price mn P))
  rw [show L n-1+1 = L n by omega,Nat.mul_left_comm C] at a
  have cost := Nat.le_of_mul_le_mul_left a pos
  rw [Nat.mul_left_comm C] at cost
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm (L n)]
  omega

#print axioms period_necessary
end Broadcast.Rates
