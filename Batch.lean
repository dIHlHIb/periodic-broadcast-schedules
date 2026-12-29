import Allocation
namespace Broadcast.Rates
open Classical Sampling
variable {m n d : Nat} {F : Family (Fin m)}

theorem flat_length {X : Type} (g : Nat → List X) (v : Nat → Nat)
    (size : ∀ i < d, (g i).length = v i) :
    ((List.range d).flatMap g).length = sigma d v := by
  rw [List.length_flatMap,List.map_congr_left (g := v)
    (fun i hi => size i (List.mem_range.mp hi)),sum_eq]
  rfl

theorem flat_eq {X : Type} {l : List Nat} {f g : Nat → List X}
    (h : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons,h i (by simp), ih (fun j hj => h j (by simp [hj]))]

def cycle (n : Nat) := 2^(2*L n)

def stage (F : Family (Fin m)) (n d : Nat) (bank : List (Row m))
    (j : Nat) (rows : Nat → List (Row m)) :=
  (∀ a, (rows a).length = (rows 0).length) ∧ (rows 0).length ≤ 98304*2^j ∧
  (∀ a, rows a ⊆ bank) ∧ (∀ a, rows (a+cycle n) = rows a) ∧
  ∀ R b, fits d n (2^j) R b → ∀ U ∈ F, serves rows U R b

theorem batches (hd : 0 < min m n) (ok : instanceOK F n) :
    ∃ bank : List (Row m), bank.length ≤ 2048*A (min m n) (L n) ∧
      ∀ j, ∃ rows, stage F n (min m n) bank j rows := by
  let d := min m n
  obtain ⟨l,nd,le,active⟩ := pool ok
  have pickB (i : Nat) : ∃ B, i < L d → spec F l n i (units d n i) B := by
    by_cases hi : i < L d
    · obtain ⟨B,g⟩ := make_class nd le ok.1 hi
      exact ⟨B,fun _ => g⟩
    · exact ⟨⟨[],fun _ => []⟩,fun h => (hi h).elim⟩
  let B := fun i => (pickB i).choose
  have good (i : Nat) : i < L d → spec F l n i (units d n i) (B i) := (pickB i).choose_spec
  let bank := (List.range (L d)).flatMap fun i => (B i).bank
  refine ⟨bank,?_,?_⟩
  · have s := all_units hd n
    change sigma (L d) (units d n) ≤ 32*A d (L n) at s
    unfold bank
    rw [flat_length _ (fun i => 64*units d n i) (fun i h => (good i h).1)]
    unfold sigma at *
    rw [total_mul]
    change _ ≤ 2048*A d (L n); omega
  intro j
  obtain ⟨k,small,budget,suff⟩ := allocate hd n (Nat.two_pow_pos j)
  let slice := fun i a => ((B i).slots a).take (384*k i)
  let rows := fun a => (List.range (L d)).flatMap (fun i => slice i a)
  have len (a : Nat) : (rows a).length = 384*sigma (L d) k := by
    have h (i : Nat) (hi : i < L d) : (slice i a).length = 384*k i := by
      apply List.length_take_of_le
      rw [(good i hi).2.1]
      exact Nat.mul_le_mul_left _ (small i)
    exact (flat_length _ _ h).trans (total_mul _ _ _)
  refine ⟨rows,fun a => (len a).trans (len 0).symm, ?_, ?_, ?_, ?_⟩
  · rw [len]; exact Nat.le_trans (Nat.mul_le_mul_left _ budget)
      (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
  · intro a r hr
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hr
    have incl := (good i (List.mem_range.mp hi)).2.2.1
    exact List.mem_flatMap.mpr ⟨i,hi,incl a ((List.take_prefix _ _).subset h)⟩
  · intro a
    unfold rows
    apply flat_eq
    intro i hi
    change slice i (a+cycle n) = slice i a
    unfold slice cycle
    rw [(good i (List.mem_range.mp hi)).2.2.2.1]
  · intro R b paid U hu
    have sz := Nat.le_trans (List.length_filter_le (fun x => decide (U x)) l) le
    obtain ⟨i,hi,h⟩ := which (active U hu) sz
    have cover := (good i hi).2.2.2.2 U hu h (k i) R b (suff R b paid i)
    exact serves_mono cover (fun _ _ hx =>
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hx⟩)

end Broadcast.Rates
