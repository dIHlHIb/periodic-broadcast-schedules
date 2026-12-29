import MenuTail
namespace Broadcast.Rates.Lower
open Classical Sampling
variable {X Y Z : Type} {n t b R e : Nat}

theorem union {tests : List Y} {vs : List X}
    (size : tests.length ≤ 2^t) (ok : X → Prop) (fail : Y → X → Prop)
    (account : ∀ v, ¬ok v → ∃ i ∈ tests, fail i v)
    (each : ∀ i ∈ tests, 2^(t+1) * count vs (fail i) ≤ vs.length) :
    vs.length ≤ 2 * count vs ok := by
  have h : total vs (fun _ => 1) ≤
      total vs (fun v => (if ok v then 1 else 0) + count tests (fun i => fail i v)) := by
    apply total_mono
    intro v _
    by_cases hv : ok v
    · simp [hv]
    · obtain ⟨i,hi,bad⟩ := account v hv
      rw [if_neg hv,Nat.zero_add]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,decide_eq_true bad⟩)
  rw [total_const,Nat.mul_one,total_add,total_count,
    swap_count vs tests (fun v i => fail i v)] at h
  have a := total_mono (l := tests) (f := fun i => 2^(t+1)*count vs (fail i))
    (g := fun _ => vs.length) each
  rw [total_mul,total_const,Nat.pow_succ,Nat.mul_assoc] at a
  have z := Nat.le_of_mul_le_mul_left
    (Nat.le_trans a (Nat.mul_le_mul_right _ size)) (Nat.two_pow_pos _)
  change vs.length ≤ count vs ok + total tests (fun i => count vs (fail i)) at h
  omega

theorem extract_menu {words : List Y} {vs : List X} (pos : 0 < vs.length)
    (ok : Y → X → Prop) (most : ∀ y, vs.length ≤ 2 * count vs (ok y)) :
    ∃ v ∈ vs, words.length ≤ 2 * count words (fun y => ok y v) := by
  apply select_average pos (fun v => count words (fun y => ok y v))
  have h := total_mono (l := words) (f := fun _ => vs.length)
    (g := fun y => 2*count vs (ok y)) (fun y _ => most y)
  rwa [total_const,total_mul,swap_count words vs ok,Nat.mul_comm] at h

theorem choose_length (he : 0 < e) (le : e ≤ t) :
    ∃ w, 0 < w ∧ e*(24*w) ≤ 408*t ∧ 8*(t+1) ≤ e*w := by
  let w := 8*(t+1)/e+1
  have a := Nat.div_add_mod (8*(t+1)) e
  have b := Nat.mod_lt (8*(t+1)) he
  refine ⟨w,Nat.succ_pos _,?_,?_⟩
  · unfold w
    rw [Nat.mul_left_comm e, Nat.mul_succ e]
    omega
  · unfold w
    rw [Nat.mul_succ e]; omega

variable {F : Family X} {M : Nat} {cs : List (Code X 2 M)}

theorem sampled_words (activeF : ∀ U ∈ F, active U) (size : F.length ≤ 2^t)
    (et : E n R b ≤ t) (pos : 0 < R) (rate : 4*b ≤ R)
    (len : cs.length = R) (acc : allows F cs b) (l : List (Word X 2)) :
    ∃ v : List (Code X 2 M), v ≠ [] ∧ E n R b * v.length ≤ 408*t ∧
      l.length ≤ 2 * count l (reliable F v) := by
  obtain ⟨w,pw,cost,large⟩ := choose_length (Epos n R b) et
  let vs := draws cs (24*w)
  have live : 0 < vs.length := by
    unfold vs; rw [size_draws,len]; exact Nat.pow_pos pos
  have most (x : Word X 2) : vs.length ≤ 2*count vs (fun v => reliable F v x) := by
    let f := fun U (v : List (Code X 2 M)) =>
      8*count v (fun C => hits C U x) < 5*v.length
    apply union size _ f
    · intro v h
      apply Classical.byContradiction
      intro no
      exact h (fun U hu _ => Nat.le_of_not_lt fun g => no ⟨U,hu,g⟩)
    · intro U hu
      have bound := acc x U hu (activeF U hu)
      by_cases he : 8 ≤ E n R b
      · have a := Elower (by omega : 2 ≤ E n R b)
        exact large_tail (by omega) he bound (by rwa [len])
      · have b := Nat.mul_le_mul_right w (Nat.le_of_not_ge he)
        exact small_tail (by omega) bound (by rwa [len])
  obtain ⟨v,hv,h⟩ := extract_menu (words := l) live (fun x v => reliable F v x) most
  have size := length_draw hv
  exact ⟨v,List.length_pos_iff.mp (by omega),by rw [size]; exact cost,h⟩

#print axioms sampled_words
end Broadcast.Rates.Lower
