import Scales
namespace Broadcast.Rates
open Sampling
variable {X : Type}

def subsets : List X → List (List X)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (a :: ·)

theorem subset_spec {l k : List X} (h : k ∈ subsets l) : k.Sublist l := by
  induction l generalizing k with
  | nil => simp [subsets] at h; simp [h]
  | cons a l ih =>
    rw [subsets] at h
    rcases List.mem_append.mp h with m | m
    · exact (ih m).cons _
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
      exact (ih hr).cons₂ _

theorem subset_filter (l : List X) (f : X → Bool) : l.filter f ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    rw [subsets]
    cases h : f a <;> simp [h,ih]

theorem weighted (l : List X) (x : Nat) :
    total (subsets l) (fun k => x^(l.length - k.length)) = (x+1)^l.length := by
  induction l with
  | nil => simp [subsets,total]
  | cons a l ih =>
    rw [subsets,total_append,total_map,List.length_cons,Nat.pow_succ']
    have eq : total (subsets l) (fun k => x^(l.length+1-k.length)) =
        total (subsets l) (fun k => x*x^(l.length-k.length)) := by
      apply Nat.le_antisymm <;> apply total_mono <;> intro k hk <;>
        have t := (subset_spec hk).length_le <;>
        rw [show l.length+1-k.length = l.length-k.length+1 by omega, Nat.pow_succ'] <;> exact Nat.le_refl _
    rw [eq,total_mul,ih]
    simp only [List.length_cons,Nat.add_sub_add_right,ih,Nat.succ_mul]

/-- A weighted count, with x^|l| clearing all denominators. -/
theorem few_subsets (l : List X) {v x : Nat} (hx : 0 < x) (p : List X → Bool)
    (small : ∀ k, p k = true → k.length ≤ v) :
    ((subsets l).filter p).length * x^l.length ≤ x^v * (x+1)^l.length := by
  have h : total (subsets l) (fun k => bit (p k) * x^l.length) ≤
      total (subsets l) (fun k => x^v * x^(l.length - k.length)) := by
    apply total_mono
    intro k _
    cases e : p k with
    | false => simp [bit]
    | true =>
      rw [show bit true = 1 by rfl, Nat.one_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right hx (by have := small k e; omega)
  rwa [total_right, sum_bit, total_mul, weighted] at h

theorem class_cap {d i : Nat} (hi : i < L d) {l : List X} (hd : l.length ≤ d)
    (p : List X → Bool) (small : ∀ k, p k = true → k.length ≤ 2*2^i) :
    ((subsets l).filter p).length < 2^((2*(L d-i)+4)*2^i) := by
  let s := 2^i
  let r := L d-i
  let D := 2^r
  let x := 2*D
  have pos : 0 < D := Nat.two_pow_pos _
  have xp : 0 < x := by unfold x; omega
  have lim : l.length < D*s := by
    unfold D s r
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_le_of_lt hd (Lgt d)
  have extra : l.length/D + 1 ≤ s := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [Nat.mul_comm]; exact lim)
  have a : (x+1)^l.length ≤ x^l.length * 2^s :=
    Nat.le_trans (growth pos l.length)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) extra))
  have b := Nat.le_trans (few_subsets l xp p small) (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm, Nat.mul_comm _ (x^l.length)] at b
  have c := Nat.le_of_mul_le_mul_left b (Nat.pow_pos xp)
  apply Nat.lt_of_le_of_lt c
  have e : x = 2^(r+1) := Nat.pow_succ'.symm
  rw [e, ← Nat.pow_mul, ← Nat.pow_add]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  change (r+1)*(2*s)+s < (2*r+4)*s
  have : 0 < s := Nat.two_pow_pos i
  simp only [Nat.add_mul,Nat.one_mul, Nat.mul_left_comm r 2, Nat.mul_assoc]
  omega

end Broadcast.Rates
