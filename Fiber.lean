import Code
/- AI-generated. No human review. -/
namespace Broadcast
open Classical
variable {X : Type} {q M : Nat}

set_option maxHeartbeats 65000
/-- On every nonempty sublist with fixed side information for an active
    receiver, one missing coordinate is constant on a further sublist of
    the indicated size. Both a single code and a menu use this property. -/
def retain (F : Family X) (l : List (Word X q)) (a b : Nat) :=
  ∀ w : List (Word X q), w.Sublist l → w ≠ [] →
  ∀ R ∈ F, active R → (∀ j, ¬R j → fixed w j) →
  ∃ (j : X) (v : List (Word X q)), R j ∧ v.Sublist w ∧ fixed v j ∧
    w.length * a ≤ v.length * (q*b)

theorem retainSub {F : Family X} {l k : List (Word X q)} {a b : Nat}
    (r : retain F l a b) (sub : k.Sublist l) : retain F k a b :=
  fun w sw => r w (sw.trans sub)

theorem shrink {F : Family X} {l : List (Word X q)} {a b : Nat}
    (nd : l.Nodup) (r : retain F l a b)
    (u : List X) (du : u.Nodup) (freeze : ∀ j, j ∉ u → fixed l j)
    {S : X → Prop} (sub : ∀ j, S j → j ∈ u)
    {h : Nat} (d : depth F S h) : l.length * a^h ≤ q^u.length * b^h := by
  induction en : u.length using Nat.strongRecOn generalizing u l S h with
  | ind n ih =>
    by_cases nil : l = []
    · simp [nil]
    have splitAt {S : X → Prop} (sub : ∀ j, S j → j ∈ u) (d : depth F S h) (j : X) (ju : j ∈ u) (hj : ¬S j) : l.length * a^h ≤ q^n * b^h := by
      have sz : (u.erase j).length + 1 = n := by
        rw [List.length_erase_of_mem ju]
        have := List.length_pos_of_mem ju
        omega
      rw [← sz, Nat.pow_succ', Nat.mul_assoc q]
      apply countBy (fun x => x j)
      intro k subk fk
      have small := subk.subset
      refine ih _ (by omega : (u.erase j).length < n) (List.Pairwise.sublist subk nd)
        (retainSub r subk)
        (u.erase j) (du.erase _) ?_ ?_ d rfl
      · intro z hz
        by_cases e : z = j
        · subst z
          exact fk
        · exact fun x hx y hy => freeze z (fun a => hz (du.mem_erase_iff.mpr ⟨e,a⟩))
            x (small hx) y (small hy)
      · exact fun z hz => du.mem_erase_iff.mpr ⟨fun e => hj (e ▸ hz),sub z hz⟩
    cases h with
    | zero =>
      by_cases free : ∃ j, j ∈ u
      · obtain ⟨j,ju⟩ := free
        exact splitAt (S := idle) (fun _ hz => False.elim hz) trivial j ju (fun hz => hz)
      · have emp : u = [] := List.eq_nil_iff_forall_not_mem.mpr (fun j hj => free ⟨j,hj⟩)
        have eq : ∀ x ∈ l, ∀ y ∈ l, x = y := fun x hx y hy =>
          funext fun j => freeze j (fun hj => free ⟨j,hj⟩) x hx y hy
        rw [← en,emp]
        cases l with
        | nil => simp
        | cons x xs =>
          have no := (List.nodup_cons.mp nd).1
          have z : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy =>
            no ((eq y (by simp [hy]) x (by simp)) ▸ hy))
          simp [z]
    | succ h =>
      obtain ⟨R,hr,act,rs,go⟩ := d
      by_cases more : ∃ j, j ∈ u ∧ ¬R j
      · obtain ⟨j,ju,hj⟩ := more
        have w : depth F R (h+1) := ⟨R,hr,act,fun _ t => t,go⟩
        exact splitAt (fun z hz => sub z (rs z hz)) w j ju hj
      · obtain ⟨j,v,hj,sv,fj,szv⟩ := r l (.refl _) nil R hr act
          (fun z hz => freeze z (fun b => more ⟨z,b,hz⟩))
        have ju := sub j (rs j hj)
        have sz : (u.erase j).length + 1 = n := by
          rw [List.length_erase_of_mem ju]
          have := List.length_pos_of_mem ju
          omega
        have frozen : ∀ z, z ∉ u.erase j → fixed v z := by
          intro z hz
          by_cases e : z = j
          · exact e.symm ▸ fj
          · exact fun x hx y hy => freeze z (fun t => hz (du.mem_erase_iff.mpr ⟨e,t⟩))
              x (sv.subset hx) y (sv.subset hy)
        have recu := ih _ (by omega : (u.erase j).length < n) (List.Pairwise.sublist sv nd) (retainSub r sv) (u.erase j)
          (du.erase _) frozen (fun z hz => du.mem_erase_iff.mpr ⟨hz.2,sub z (rs z hz.1)⟩)
          (go j hj) rfl
        rw [← sz, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
        calc
          _ = (l.length*a)*a^h := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _ ≤ (v.length*(q*b))*a^h := Nat.mul_le_mul_right _ szv
          _ = v.length*a^h*(q*b) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _ ≤ (q^(u.erase j).length*b^h)*(q*b) := Nat.mul_le_mul_right _ recu
          _ = _ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem fiber {F : Family X} {C : Code X q M} {l : List (Word X q)}
    (nd : l.Nodup) (suc : ∀ x ∈ l, success F C x)
    (same : ∀ x ∈ l, ∀ y ∈ l, C.send x = C.send y)
    (u : List X) (du : u.Nodup) (freeze : ∀ j, j ∉ u → fixed l j)
    {S : X → Prop} (sub : ∀ j, S j → j ∈ u)
    {h : Nat} (d : depth F S h) : l.length * q^h ≤ q^u.length := by
  have rr : retain F l q 1 := by
    intro w sw ne R hr act out
    obtain ⟨j,hj,fj⟩ := fixed_output ne (fun x hx => suc x (sw.subset hx))
      (fun x hx y hy => same x (sw.subset hx) y (sw.subset hy)) hr act out
    exact ⟨j,w,hj,.refl _,fj,by simp⟩
  simpa using shrink nd rr u du freeze sub d

end Broadcast
