import BankTable
namespace Broadcast.Rates
open Classical Sampling
variable {X Y : Type}

theorem swap_total (l : List X) (r : List Y) (f : X → Y → Nat) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [total, total_const]
  | cons x l ih => simp only [total, total_add, ih]

theorem sum_bit (l : List X) (f : X → Bool) :
    total l (fun x => bit (f x)) = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x <;> simp [total, h, ih, bit, Nat.add_comm] at *

theorem sum_one {l : List X} {x : X} (hx : x ∈ l) (f : X → Nat) : f x ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [total]
    rcases List.mem_cons.mp hx with e|h
    · subst y; omega
    · have := ih h; omega

theorem at_most_one {l : List X} (nd : l.Nodup) (g : X → Bool)
    (unique : ∀ i ∈ l, g i = true → ∀ j ∈ l, g j = true → i = j) :
    (l.filter g).length ≤ 1 := by
  have nd' := nd.filter g
  have uu : ∀ x ∈ l.filter g, ∀ y ∈ l.filter g, x = y := by
    intro x hx y hy
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    obtain ⟨c,d⟩ := List.mem_filter.mp hy
    exact unique x a b y c d
  generalize l.filter g = w at *
  match w with
  | [] => simp
  | [_] => simp
  | x::y::w =>
    exact False.elim ((List.nodup_cons.mp nd').1 (by rw [uu x (by simp) y (by simp)]; simp))

theorem select_average {l : List X} (live : 0 < l.length) (f : X → Nat)
    {a b : Nat} (h : l.length * a ≤ b * total l f) :
    ∃ x ∈ l, a ≤ b * f x := by
  apply Classical.byContradiction
  intro no
  have aux : total l (fun x => b * f x + 1) ≤ total l (fun _ => a) := by
    apply total_mono
    exact fun x hx => Nat.lt_of_not_ge (fun he => no ⟨x,hx,he⟩)
  rw [total_add, total_mul, total_const, total_const] at aux
  omega

theorem sum_product (l : List X) (f : X → Nat) (n : Nat) :
    total (draws l n) (fun v => 2 ^ total v f) =
    (total l (fun x => 2 ^ f x))^n := by
  induction n with
  | zero => simp [draws,total]
  | succ n ih =>
    rw [draws, sum_pairs, Nat.pow_succ']
    simp only [total, Nat.pow_add, total_mul, ih, total_right]

theorem filter_get (l : List X) {n : Nat} (e : l.length = n) (g : X → Bool) :
    ((List.finRange n).filter (fun j => g (l.get (j.cast e.symm)))).length =
    (l.filter g).length := by
  let f := fun j : Fin n => l.get (j.cast e.symm)
  have eq : (List.finRange n).map f = l := by
    apply List.ext_getElem (by simp [e])
    intro i h h'
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  calc
    _ = (((List.finRange n).map f).filter g).length := by
      rw [List.filter_map, List.length_map]
      rfl
    _ = _ := by rw [eq]

end Broadcast.Rates
