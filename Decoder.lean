import Parity
namespace Broadcast.Rates.Binary
open Classical
variable {m k K : Nat}

def isolated (rs : List (Row m)) (U : Fin m → Prop) := ∃ r ∈ rs, isolates r U

def agrees (U : Fin m → Prop) (known : (j : Fin m) → ¬U j → Fin 2) (x : Word (Fin m) 2) :=
  ∀ j h, x j = known j h

/-- Every word consistent with this particular observation gives the same
    value at the isolated coordinate. Inconsistent observations are arbitrary. -/
theorem answer (hm : 0 < m) (rs : List (Row m)) (size : rs.length ≤ k)
    (U : Fin m → Prop) (msg : Fin (2^k)) (known : (j : Fin m) → ¬U j → Fin 2) :
    ∃ a : Fin m × Fin 2, isolated rs U → ∀ x, encode rs size x = msg →
      agrees U known x → U a.1 ∧ a.2 = x a.1 := by
  let defaultPair : Fin m × Fin 2 := (⟨0,hm⟩,0)
  by_cases good : isolated rs U
  · obtain ⟨r,mem,j,uj,sel,only⟩ := good
    by_cases possible : ∃ y, encode rs size y = msg ∧ agrees U known y
    · obtain ⟨y,ey,ay⟩ := possible
      exact ⟨(j,y j),fun _ _ ex ax =>
        ⟨uj,determined mem sel only (fun i h => (ay i h).trans (ax i h).symm)
          (ey.trans ex.symm)⟩⟩
    · exact ⟨defaultPair,fun _ x ex ax => (possible ⟨x,ex,ax⟩).elim⟩
  · exact ⟨defaultPair,fun h => (good h).elim⟩

noncomputable def code (hm : 0 < m) (rs : List (Row m)) (size : rs.length ≤ k) :
    Code (Fin m) 2 (2^k) :=
  ⟨encode rs size, fun U msg known => (answer hm rs size U msg known).choose⟩

theorem correct (hm : 0 < m) (rs : List (Row m)) (size : rs.length ≤ k)
    (U : Fin m → Prop) (h : isolated rs U) (x : Word (Fin m) 2) :
    hits (code hm rs size) U x :=
  (answer hm rs size U (encode rs size x) (fun i _ => x i)).choose_spec h x rfl
    (fun _ _ => rfl)

def sent (T : Table m) (k a : Nat) :=
  ((T.slots a).take k).map T.bank.get

theorem sent_size {T : Table m} {a : Nat} (fit : k ≤ K) : (sent T k a).length ≤ K := by
  rw [sent,List.length_map,List.length_take]
  exact Nat.le_trans (Nat.min_le_left _ _) fit

noncomputable def schedule (hm : 0 < m) (T : Table m) (fit : k ≤ K) (a : Nat) :
    Code (Fin m) 2 (2^K) := code hm (sent T k a) (sent_size fit)

theorem decode (hm : 0 < m) {T : Table m} (fit : k ≤ K) (U : Fin m → Prop)
    (a : Nat) (h : bad T k U a = false) (x : Word (Fin m) 2) :
    hits (schedule hm T fit a) U x := by
  apply correct
  have e := of_decide_eq_false h
  obtain ⟨i,mem,hit⟩ := Classical.byContradiction e
  exact ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,hit⟩

#print axioms decode
end Broadcast.Rates.Binary
