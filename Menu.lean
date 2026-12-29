import Fiber
/- AI-generated. No human review. -/
namespace Broadcast
open Classical
variable {X Y : Type} {M : Nat}

def hits (C : Code X 2 M) (R : X → Prop) (x : Word X 2) : Prop :=
  R (output C R x).1 ∧ (output C R x).2 = x (output C R x).1

noncomputable def count (l : List X) (p : X → Prop) :=
  (l.filter fun x => decide (p x)).length

/-- Different entries can return different indices. All calls are unflagged. -/
def reliable (F : Family X) (cs : List (Code X 2 M)) (x : Word X 2) : Prop :=
  ∀ R ∈ F, active R → 5*cs.length ≤ 8 * count cs (fun C => hits C R x)

def total : List X → (X → Nat) → Nat
  | [], _ => 0
  | a::l, f => f a + total l f

theorem total_mono {l : List X} {f g : X → Nat} (le : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (le x (by simp)) (ih fun y hy => le y (by simp [hy]))

theorem total_const (l : List X) (c : Nat) : total l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total,ih,Nat.succ_mul,Nat.add_comm]

theorem total_mul (l : List X) (c : Nat) (f : X → Nat) :
    total l (fun x => c*f x) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp [total,ih,Nat.mul_add]

theorem total_add (l : List X) (f g : X → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total,ih]; omega

theorem total_count (l : List X) (p : X → Prop) :
    total l (fun x => if p x then 1 else 0) = count l p := by
  induction l with
  | nil => simp [total,count]
  | cons x l ih =>
    by_cases h : p x <;> simp [total,ih,count,h,Nat.add_comm]

theorem swap_count (w : List X) (cs : List Y) (p : X → Y → Prop) :
    total w (fun x => count cs (p x)) = total cs (fun y => count w (fun x => p x y)) := by
  induction cs with
  | nil => simp [count,total_const,total]
  | cons y cs ih =>
    have recu : ∀ x, count (y::cs) (p x) = (if p x y then 1 else 0) + count cs (p x) := by
      intro x
      by_cases h : p x y <;> simp [count,h,Nat.add_comm]
    simp only [recu,total_add,ih,total]
    rw [total_count w (fun x => p x y)]

theorem average (w : List X) (cs : List Y) (live : cs ≠ []) (p : X → Y → Prop)
    (rows : ∀ x ∈ w, 5*cs.length ≤ 8*count cs (p x)) :
    ∃ y ∈ cs, w.length * 5 ≤ count w (fun x => p x y) * 8 := by
  apply Classical.byContradiction
  intro no
  have cols : ∀ y ∈ cs, 8*count w (fun x => p x y)+1 ≤ w.length * 5 := by
    intro y hy
    have h : ¬ w.length*5 ≤ count w (fun x => p x y)*8 := fun t => no ⟨y,hy,t⟩
    omega
  have lo := total_mono (l := w) (f := fun _ => 5*cs.length)
    (g := fun x => 8*count cs (p x)) rows
  rw [total_const,total_mul,swap_count w cs p] at lo
  have hi := total_mono (l := cs) (f := fun y => 8*count w (fun x => p x y)+1)
    (g := fun _ => w.length*5) cols
  rw [total_add,total_const,total_const,total_mul] at hi
  rw [show w.length*(5*cs.length) = cs.length*(w.length*5) by
    simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]] at lo
  have := List.length_pos_iff.mpr live
  omega

theorem menuRetain {F : Family X} {cs : List (Code X 2 M)} (live : cs ≠ [])
    {l : List (Word X 2)} (suc : ∀ x ∈ l, reliable F cs x)
    (same : ∀ C ∈ cs, ∀ x ∈ l, ∀ y ∈ l, C.send x = C.send y) :
    retain F l 5 4 := by
  intro w sw ne R hr act out
  obtain ⟨C,hC,large⟩ := average w cs live (fun x C => hits C R x)
    (fun x hx => suc x (sw.subset hx) R hr act)
  let v := w.filter fun x => decide (hits C R x)
  have sv : v.Sublist w := List.filter_sublist
  have positive : 0 < w.length := List.length_pos_iff.mpr ne
  have good : ∀ x ∈ v, success [R] C x := by
    intro x hx T ht _
    have := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [List.mem_singleton.mp ht]
    exact this
  change w.length * 5 ≤ v.length * 8 at large
  have nv : v ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨j,hj,fj⟩ := fixed_output nv good (fun x hx y hy =>
    same C hC x (sw.subset (sv.subset hx)) y (sw.subset (sv.subset hy)))
    (List.mem_singleton.mpr rfl) act
    (fun i hi x hx y hy => out i hi x (sv.subset hx) y (sv.subset hy))
  exact ⟨j,v,hj,sv,fj,large⟩

theorem transcripts {w cap : Nat} (cs : List (Code X 2 M)) (l : List (Word X 2))
    (bound : ∀ k : List (Word X 2), k.Sublist l →
      (∀ C ∈ cs, ∀ x ∈ k, ∀ y ∈ k, C.send x = C.send y) → k.length*w ≤ cap) :
    l.length*w ≤ M^cs.length * cap := by
  induction cs generalizing l with
  | nil => simpa using bound l (.refl _) (by simp)
  | cons C cs ih =>
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    apply countBy C.send
    intro k sk eq
    apply ih
    intro v sv same
    apply bound v (sv.trans sk)
    intro D hd
    rcases List.mem_cons.mp hd with e|t
    · subst D
      exact fun x hx y hy => eq x (sv.subset hx) y (sv.subset hy)
    · exact same D t

/-- Uniformly valid even when members of the menu disagree about which bit to return. -/
theorem robust {F : Family X} {h : Nat} (d : depth F allOf h)
    (u : List X) (du : u.Nodup) (full : ∀ x, x ∈ u)
    (cs : List (Code X 2 M)) (live : cs ≠ [])
    (l : List (Word X 2)) (nd : l.Nodup) (suc : ∀ x ∈ l, reliable F cs x) :
    l.length * 5^h ≤ M^cs.length * (2^u.length * 4^h) := by
  apply transcripts cs l
  intro k sk same
  exact shrink (List.Pairwise.sublist sk nd)
    (menuRetain live (fun x hx => suc x (sk.subset hx)) same) u du
    (fun j hj => False.elim (hj (full j))) (fun j _ => full j) d
#print axioms robust
end Broadcast
