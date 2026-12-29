import Fiber
import Growth
/- AI-generated. No human review. -/
namespace Broadcast
open Classical
variable {X : Type} {q M : Nat}

/-- A list of q^|u| distinct inputs, agreeing off the packet list u.
    For an exhaustive u this supplies the lower count needed for zero error. -/
theorem words (u : List X) (nd : u.Nodup) (z : Fin q) :
    ∃ w : List (Word X q), w.Nodup ∧ w.length = q^u.length ∧
      (∀ x ∈ w, ∀ j, j ∉ u → x j = z) ∧
      ∀ x : Word X q, (∀ j, j ∉ u → x j = z) → x ∈ w := by
  induction u with
  | nil =>
    refine ⟨[fun _ => z],by simp,by simp,?_,?_⟩
    · simp
    · intro x h
      exact List.mem_singleton.mpr (funext fun j => h j (by simp))
  | cons i u ih =>
    obtain ⟨out,du⟩ := List.nodup_cons.mp nd
    obtain ⟨w,nw,lw,fw,all⟩ := ih du
    let put := fun (a : Fin q) (x : Word X q) (j : X) => if j = i then a else x j
    refine ⟨cross (List.finRange q) w put, ?_, by simp [lw,Nat.pow_succ'], ?_, ?_⟩
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro a _
        apply nodupMap nw
        intro x hx y hy e
        funext j
        by_cases ji : j = i
        · subst j
          exact (fw x hx i out).trans (fw y hy i out).symm
        · simpa [put,ji] using congrFun e j
      · apply List.Pairwise.imp _ (finNodup q)
        intro a b ne x hx y hy e
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
        exact ne (by simpa [put] using congrFun e i)
    · intro x hx j hj
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      simp at hj
      simp [put,hj.1,fw t ht j hj.2]
    · intro x fx
      have hit := all (put z x) (by
        intro j hj
        by_cases ji : j = i
        · simp [put,ji]
        · simp [put,ji,fx j (by simp [ji,hj])])
      have eq : put (x i) (put z x) = x := by
        funext j
        by_cases ji : j = i <;> simp [put,ji]
      exact eq ▸ crossMem put (labels (x i)) hit

def limits (F : Family X) (m D : Nat) := ∀ (q M : Nat), 2 ≤ q → ∀ C : Code X q M,
    (∀ w : List (Word X q), w.Nodup → (∀ x ∈ w, success F C x) →
      w.length * q^D ≤ M * q^m) ∧
    ((∀ x, success F C x) → q^D ≤ M)

theorem capacity {F : Family X} {D h : Nat} (u : List X) (du : u.Nodup)
    (full : ∀ x, x ∈ u) (d : depth F allOf h) (dh : D ≤ h) :
    limits F u.length D := by
  intro q M q2 C
  have good : ∀ w : List (Word X q), w.Nodup → (∀ x ∈ w, success F C x) →
      w.length * q^D ≤ M * q^u.length := by
    intro w nw sw
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < q) dh))
    apply countBy C.send
    intro k sk mono
    exact fiber (List.Pairwise.sublist sk nw) (fun x hx => sw x (sk.subset hx)) mono u du
      (fun j hj => False.elim (hj (full j))) (fun j _ => full j) d
  refine ⟨good,?_⟩
  intro always
  obtain ⟨w,nw,lw,_⟩ := words u du (⟨0,by omega⟩ : Fin q)
  have count := good w nw (fun x _ => always x)
  rw [lw, Nat.mul_comm] at count
  exact Nat.le_of_mul_le_mul_right count (Nat.pow_pos (by omega))

/-- One family for all alphabet sizes, arbitrary transcripts and adaptive outputs. -/
theorem quadratic (i : Nat) : ∃ (X : Type) (u : List X) (F : Family X),
    u.Nodup ∧ (∀ x, x ∈ u) ∧ u.length ≤ 2^(5*4^i) ∧
    F.length ≤ 2^(10*4^i) ∧ limits F u.length (1+16^i) := by
  obtain ⟨m,r,h,⟨X,u,F,nd,full,_,lm,lr,_,d⟩,pm,pr,ph⟩ := construction i
  exact ⟨X,u,F,nd,full,lm ▸ pm,lr ▸ pr,capacity u nd full d ph⟩

#print axioms quadratic
end Broadcast
