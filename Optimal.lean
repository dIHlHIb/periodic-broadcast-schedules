import Decoder

namespace Broadcast.Rates
open Classical Sampling
variable {m n R b k K : Nat} {F : Family (Fin m)}

/-- Every word sequence, receiver and window. Slots are decoded separately. -/
def valid (F : Family (Fin m)) (cs : Nat → Code (Fin m) 2 (2^K)) (R b : Nat) :=
  ∀ xs : Nat → Word (Fin m) 2, ∀ U ∈ F, ∀ a,
    Window.misses (fun i => !decide (hits (cs i) U (xs i))) a R ≤ b

def sufficient (m n R b K : Nat) :=
  ∀ F : Family (Fin m), instanceOK F n →
    ∃ cs : Nat → Code (Fin m) 2 (2^K), valid F cs R b

/-- Least uniform bound over families. Codes may depend on the instance and budget. -/
def optimal (m n R b K : Nat) :=
  sufficient m n R b K ∧ ∀ k, sufficient m n R b k → K ≤ k

theorem table_valid (hm : 0 < m) (T : Table m) (fit : k ≤ K)
    (service : ∀ U ∈ F, ∀ a, Window.misses (bad T k U) a R ≤ b) :
    valid F (Binary.schedule hm T fit) R b := by
  intro xs U hu a
  apply Nat.le_trans _ (service U hu a)
  apply trace_mono
  intro i h
  have g := Binary.decode hm fit U i h (xs i)
  simp only [decide_eq_true g,Bool.not_true]

/-- The very same table works on arbitrary word sequences. Choose a prefix
    length once per budget, before the words, receiver and start are known. -/
theorem common_table (hm : 0 < m) (hn : 0 < n) (ok : instanceOK F n) :
    ∃ (T : Table m) (P : Nat),
      0 < P ∧ P ≤ 4*(n+1)^2 ∧ (∀ a, T.slots (a+P) = T.slots a) ∧
      T.bank.length ≤ 393216 * A (min m n) (L n) ∧
      (∀ a, (T.slots a).length ≤ 393216 * A (min m n) (L n)) ∧
      ∀ R b : Nat, 0 < R → 4*b ≤ R → ∃ K : Nat,
        (b+1)*K ≤ 393216*price m n R b ∧ (∀ a, K ≤ (T.slots a).length) ∧
        valid F (Binary.schedule hm T (Nat.le_refl K)) R b := by
  obtain ⟨T,P,pos,cap,cyc,bank,slots,pay⟩ := achieve (Nat.le_refl _) m n hm hn F ok
  refine ⟨T,P,pos,cap,cyc,bank,slots,?_⟩
  intro R b hr hb
  obtain ⟨K,cost,fit,service⟩ := pay R b hr hb
  exact ⟨K,cost,fit,table_valid hm T (Nat.le_refl K) service⟩

theorem miss_sum (f : Nat → Bool) (R : Nat) :
    total (List.range R) (fun i => bit (f i)) = Window.misses f 0 R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [List.range_succ,total_append,ih,Window.misses]
    simp [total,bit]

theorem repeated {cs : Nat → Code (Fin m) 2 (2^K)} (ok : valid F cs R b) :
    allows F ((List.range R).map cs) b := by
  intro x U hu _
  have bound := ok (fun _ => x) U hu 0
  have count := Lower.sum_fail ((List.range R).map cs) (fun c => hits c U x)
  rw [total_map,miss_sum] at count
  omega

theorem upper (hm : 0 < m) (hn : 0 < n) (hr : 0 < R) (hb : 4*b ≤ R) :
    sufficient m n R b (393216*price m n R b/(b+1)) := by
  intro F ok
  obtain ⟨T,_,_,_,_,_,_,pay⟩ := achieve (Nat.le_refl _) m n hm hn F ok
  obtain ⟨k,cost,_,service⟩ := pay R b hr hb
  have fits : k ≤ 393216*price m n R b/(b+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]; exact cost
  exact ⟨_, table_valid hm T fits service⟩

theorem lower (hm : 0 < m) (hn : 0 < n) (hr : 0 < R) (hb : 4*b ≤ R)
    (can : sufficient m n R b K) :
    price m n R b ≤ 250675200*((b+1)*K) := by
  obtain ⟨F,ok,hard⟩ := converse m n R b hm hn hr hb
  obtain ⟨cs,h⟩ := can F ok
  exact hard K _ (by simp) (repeated h)

theorem optimum (hm : 0 < m) (hn : 0 < n) (hr : 0 < R) (hb : 4*b ≤ R) :
    ∃ K, optimal m n R b K ∧ (b+1)*K ≤ 393216*price m n R b ∧
      price m n R b ≤ 250675200*((b+1)*K) := by
  have up := upper hm hn hr hb
  obtain ⟨K,hK,best⟩ := least_nat up
  refine ⟨K,⟨hK,best⟩,?_,lower hm hn hr hb hK⟩
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mp (best _ up)

#print axioms common_table
#print axioms optimum
end Broadcast.Rates
