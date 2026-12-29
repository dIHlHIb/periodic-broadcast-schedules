import Rates

/- Finite sums over lists count draws with their multiplicities. -/
namespace Broadcast.Rates.Sampling
variable {X Y Z : Type}

theorem total_append (xs ys : List X) (f : X → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem total_map (xs : List X) (g : X → Y) (f : Y → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

theorem total_right (xs : List X) (c : Nat) (f : X → Nat) :
    total xs (fun x => f x * c) = total xs f * c := by
  simp only [Nat.mul_comm _ c, total_mul]

def pairs (xs : List X) (ys : List Y) (g : X → Y → Z) : List Z :=
  xs.flatMap fun x => ys.map (g x)

theorem size_pairs (xs : List X) (ys : List Y) (g : X → Y → Z) :
    (pairs xs ys g).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem mem_pairs {xs : List X} {ys : List Y} {g : X → Y → Z} {z : Z} :
    z ∈ pairs xs ys g ↔ ∃ x ∈ xs, ∃ y ∈ ys, g x y = z := by
  simp only [pairs, List.mem_flatMap, List.mem_map]

theorem sum_pairs (xs : List X) (ys : List Y) (g : X → Y → Z) (f : Z → Nat) :
    total (pairs xs ys g) f = total xs (fun x => total ys (fun y => f (g x y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, total_append, total_map, total] at *
    rw [ih]

theorem fin_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

end Broadcast.Rates.Sampling
