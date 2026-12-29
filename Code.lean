import Build
/- AI-generated. No human review. -/
namespace Broadcast
open Classical
variable {X Y : Type} {q M : Nat}

theorem labels (x : Fin q) : x ∈ List.finRange q := by
  apply List.mem_iff_getElem.mpr
  exact ⟨x.val, by simp, by simp [Fin.ext_iff]⟩

theorem finNodup (q : Nat) : (List.finRange q).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h eq
  have v := congrArg Fin.val eq
  simp at v
  omega

/-- Bound a list by counting its monochromatic sublists. -/
theorem countBy {w cap : Nat} (c : X → Fin q) (l : List X)
    (mono : ∀ k : List X, k.Sublist l → (∀ x ∈ k, ∀ y ∈ k, c x = c y) →
      k.length * w ≤ cap) : l.length * w ≤ q * cap := by
  suffices aux : ∀ b : List (Fin q), ∀ k : List X, k.Sublist l → (∀ x ∈ k, c x ∈ b) →
      k.length * w ≤ b.length * cap by
    simpa using aux (List.finRange q) l (List.Sublist.refl l) (fun x _ => labels (c x))
  intro b
  induction b with
  | nil =>
    intro k _ hk
    have e : k = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
      have := hk x hx
      simp at this)
    simp [e]
  | cons a b ih =>
    intro k sk hk
    let p := fun x => decide (c x = a)
    have one := mono (k.filter p) (List.filter_sublist.trans sk) (by
      intro x hx y hy
      have ex := (List.mem_filter.mp hx).2
      have ey := (List.mem_filter.mp hy).2
      simp [p] at ex ey
      exact ex.trans ey.symm)
    have rest := ih (k.filter (fun x => !p x)) (List.filter_sublist.trans sk) (by
      intro x hx
      obtain ⟨u,v⟩ := List.mem_filter.mp hx
      simp [p] at v
      exact (List.mem_cons.mp (hk x u)).resolve_left v)
    have sz := (List.filter_append_perm p k).length_eq
    rw [List.length_append] at sz
    rw [← sz, Nat.add_mul, List.length_cons, Nat.succ_mul]
    omega

abbrev Word (X : Type) (q : Nat) := X → Fin q

/-- Only the complement of R and the transcript are visible to the decoder. -/
structure Code (X : Type) (q M : Nat) where
  send : Word X q → Fin M
  read : (R : X → Prop) → Fin M → ((x : X) → ¬R x → Fin q) → X × Fin q

def output (C : Code X q M) (R : X → Prop) (x : Word X q) :=
  C.read R (C.send x) (fun j _ => x j)

def success (F : Family X) (C : Code X q M) (x : Word X q) :=
  ∀ R ∈ F, active R → R (output C R x).1 ∧ (output C R x).2 = x (output C R x).1

def fixed (l : List (Word X q)) (j : X) := ∀ x ∈ l, ∀ y ∈ l, x j = y j

theorem fixed_output {F : Family X} {C : Code X q M} {l : List (Word X q)}
    (ne : l ≠ []) (suc : ∀ x ∈ l, success F C x)
    (same : ∀ x ∈ l, ∀ y ∈ l, C.send x = C.send y)
    {R : X → Prop} (mem : R ∈ F) (onR : active R) (outside : ∀ j, ¬R j → fixed l j) :
    ∃ j, R j ∧ fixed l j := by
  obtain ⟨a,ha⟩ : ∃ a, a ∈ l := by
    cases l with
    | nil => contradiction
    | cons x xs => exact ⟨x, by simp⟩
  refine ⟨(output C R a).1,(suc a ha R mem onR).1,?_⟩
  have eq : ∀ x ∈ l, (output C R a).2 = x (output C R a).1 := by
    intro x hx
    have e : output C R a = output C R x := by
      unfold output
      rw [same a ha x hx]
      exact congrArg (C.read R (C.send x)) (funext fun j => funext fun hj =>
        outside j hj a ha x hx)
    rw [e]
    exact (suc x hx R mem onR).2
  exact fun x hx y hy => (eq x hx).symm.trans (eq y hy)

end Broadcast
