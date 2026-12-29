import Goal
/- Isolating rows implement ordinary binary encoders. -/
namespace Broadcast.Rates.Binary
variable {m k : Nat} {x y : Word (Fin m) 2}

def pack : List Bool → Nat
  | [] => 0
  | b::v => (if b then 1 else 0) + 2*pack v

theorem fits_bits (v : List Bool) : pack v < 2^v.length := by
  induction v with
  | nil => exact Nat.lt_one_iff.mpr rfl
  | cons b v ih =>
    rw [List.length_cons,Nat.pow_succ,pack]
    split <;> omega

theorem faithful {u v : List Bool} (size : u.length = v.length)
    (same : pack u = pack v) : u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at size
    | cons b v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at size
      rw [pack,pack] at same
      have both : a = b ∧ pack u = pack v := by
        cases a <;> cases b <;> simp at * <;> omega
      rw [both.1, ih size both.2]

def parity (x : Word (Fin m) 2) : List (Fin m) → Bool
  | [] => false
  | j::l => decide (x j = 1) ^^ parity x l

theorem agree {l : List (Fin m)} (same : ∀ i ∈ l, x i = y i) :
    parity x l = parity y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [parity,parity,same i (by simp),ih (fun j h => same j (by simp [h]))]

theorem cancel {l : List (Fin m)} (nd : l.Nodup) {j : Fin m} (hj : j ∈ l)
    (known : ∀ i ∈ l, i ≠ j → x i = y i)
    (eq : parity x l = parity y l) : x j = y j := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [parity,parity] at eq
    by_cases e : i = j
    · subst i
      have rest : parity x l = parity y l :=
        agree (fun i hi => known i (by simp [hi]) (fun he => out (he ▸ hi)))
      rw [rest, Bool.xor_left_inj] at eq
      have b : x j = 1 ↔ y j = 1 := by simpa using eq
      omega
    · rw [known i (by simp) e, Bool.xor_right_inj] at eq
      exact ih nd ((List.mem_cons.mp hj).resolve_left (Ne.symm e))
        (fun i hi => known i (by simp [hi])) eq

def xorRow (x : Word (Fin m) 2) (r : Row m) : Bool :=
  parity x ((List.finRange m).filter r)

def encode (rs : List (Row m)) (size : rs.length ≤ k) (x : Word (Fin m) 2) :
    Fin (2^k) :=
  ⟨pack (rs.map (xorRow x)),Nat.lt_of_lt_of_le (fits_bits _)
    (Nat.pow_le_pow_right (by decide) (by rw [List.length_map]; exact size))⟩

theorem determined {rs : List (Row m)} {size : rs.length ≤ k} {U : Fin m → Prop}
    {j : Fin m} {r : Row m} (mem : r ∈ rs) (sel : r j = true)
    (only : ∀ i, U i → r i = true → i = j)
    (out : ∀ i, ¬U i → x i = y i)
    (same : encode rs size x = encode rs size y) : x j = y j := by
  have bits : rs.map (xorRow x) = rs.map (xorRow y) :=
    faithful (by simp) (congrArg Fin.val same)
  exact cancel ((finNodup m).filter r) (List.mem_filter.mpr ⟨labels _,sel⟩)
    (fun i hi ne => out i (fun h => ne (only i h (List.mem_filter.mp hi).2)))
    (List.map_inj_left.mp bits r mem)

end Broadcast.Rates.Binary
