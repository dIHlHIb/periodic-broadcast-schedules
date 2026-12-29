import Project
namespace Broadcast.Rates
open Sampling Classical
variable {m n d i s u k R b P : Nat} {l : List (Fin m)}
  {U : Fin m → Prop} {F : Family (Fin m)}

/-- Row values while composing. Conversion to common bank indices is done once. -/
structure Plan (m : Nat) where
  bank : List (Row m)
  slots : Nat → List (Row m)

def serves (xs : Nat → List (Row m)) (U : Fin m → Prop) (R b : Nat) : Prop :=
  ∃ f : Nat → Bool, (∀ a, Window.misses f a R ≤ b) ∧
    ∀ a, f a = false → ∃ r ∈ xs a, isolates r U

theorem serves_mono {xs ys : Nat → List (Row m)} (h : serves xs U R b)
    (inc : ∀ a, xs a ⊆ ys a) : serves ys U R b := by
  obtain ⟨f,g,p⟩ := h
  refine ⟨f,g,?_⟩
  intro a ha
  obtain ⟨r,hr,e⟩ := p a ha
  exact ⟨r,inc a hr,e⟩

theorem mult_period {X : Type} {f : Nat → X} (h : ∀ a, f (a+P) = f a)
    {Q : Nat} (dvd : P ∣ Q) (a : Nat) : f (a+Q) = f a := by
  obtain ⟨q,rfl⟩ := dvd
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

def restrictRow (l : List (Fin m)) (t : Bank.Mask) : Row m :=
  fun j => decide (j ∈ l) && t j.val

theorem transfer {t : Bank.Mask} (h : Bank.good (project l U) t = true) :
    isolates (restrictRow l t) U := by
  obtain ⟨j,hj,q⟩ := List.any_eq_true.mp h
  obtain ⟨a,c⟩ := projected.mp hj
  obtain ⟨tj,quiet⟩ := (Bool.and_eq_true _ _).mp q
  refine ⟨j,c,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true a,tj⟩,?_⟩
  intro i hi hit
  obtain ⟨il,ti⟩ := (Bool.and_eq_true _ _).mp hit
  exact of_decide_eq_true quiet i (projected.mpr ⟨of_decide_eq_true il,hi⟩) ti

def enough (u k R b : Nat) :=
  k = u ∨ (0 < k ∧ k < u ∧ 8*R ≤ (b+1)*2^k ∧ 4*u ≤ (b+1)*k)

theorem local_trace {X : Type} {rows : Nat → List X} {g : X → Bool}
    (len : ∀ a, (rows a).length = 384*u)
    (cyc : ∀ a, rows (a+2^(2*u)) = rows a) (hit : ∀ a, (rows a).any g = true)
    (check : ∀ j, 0 < j → j < u →
      Window.localBound (fun a => !((rows a).take (384*j)).any g) (2^(2*u)) u j)
    (ok : enough u k R b) (a : Nat) :
    Window.misses (fun a => !((rows a).take (384*k)).any g) a R ≤ b := by
  have c (a : Nat) : (!((rows (a+2^(2*u))).take (384*k)).any g) =
      (!((rows a).take (384*k)).any g) := by rw [cyc]
  rcases ok with e|⟨pos,lt,rel,share⟩
  · have z := Window.terminal (bad := fun a => !((rows a).take (384*k)).any g)
      c (Nat.two_pow_pos _) (fun j _ => by
        simp only [e,List.take_of_length_le (Nat.le_of_eq (len j)),hit,Bool.not_true]) a R
    exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
  · exact Window.guarantee c pos (Nat.le_of_lt lt) (check k pos lt) rel share

def spec (F : Family (Fin m)) (l : List (Fin m)) (n i u : Nat) (B : Plan m) :=
  B.bank.length = 64*u ∧ (∀ a, (B.slots a).length = 384*u) ∧
  (∀ a, B.slots a ⊆ B.bank) ∧ (∀ a, B.slots (a+2^(2*L n)) = B.slots a) ∧
  ∀ U ∈ F, inClass i (project l U).length → ∀ k R b, enough u k R b →
    serves (fun a => (B.slots a).take (384*k)) U R b

/-- Compose generation and scheduling without naming a service budget. -/
theorem make_class (nd : l.Nodup) (hd : l.length ≤ d) (sz : F.length ≤ n)
    (hi : i < L d) : ∃ B : Plan m, spec F l n i (units d n i) B := by
  let u := units d n i
  have le : u ≤ L n := Nat.min_le_left _ _
  obtain ⟨G,gsize,valid,inc⟩ := groups nd hd sz hi
  obtain ⟨v,hv,rich⟩ := Bank.generate (Nat.two_pow_pos i) gsize valid
  let atRow := fun j : Fin (64*u) => v.get (j.cast hv.symm)
  let good := fun h : Fin G.length => fun j => Bank.good (G.get h) (atRow j)
  have density (h : Fin G.length) :
      2*u ≤ ((List.finRange (64*u)).filter (good h)).length := by
    unfold good atRow
    rw [filter_get v hv (Bank.good (G.get h))]
    exact rich _ (G.get_mem h)
  obtain ⟨rows,len,cyc,allhit,part⟩ :=
    bankTable u G.length (units_pos _ _ _) gsize good density
  let row := fun j => restrictRow l (atRow j)
  let B : Plan m := ⟨v.map (restrictRow l),fun a => (rows a).map row⟩
  refine ⟨B, by simp [B,hv], by simp [B,len,u], ?_, ?_, ?_⟩
  · intro a x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨atRow j,v.get_mem _,rfl⟩
  · intro a
    exact congrArg (List.map row) (mult_period cyc
      (Nat.pow_dvd_pow _ (by omega : 2*u ≤ 2*L n)) a)
  · intro V hV group k R b ok
    obtain ⟨h,eq⟩ := List.get_of_mem (inc V hV group)
    refine ⟨_,local_trace len cyc (allhit h) (part h) ok,?_⟩
    intro a ha
    have hit : ((rows a).take (384*k)).any (good h) = true := by simpa using ha
    obtain ⟨j,hj,gj⟩ := List.any_eq_true.mp hit
    change Bank.good (G.get h) (atRow j) = true at gj
    rw [eq] at gj
    refine ⟨row j, ?_, transfer gj⟩
    change row j ∈ ((rows a).map row).take (384*k)
    rw [← List.map_take]
    exact List.mem_map.mpr ⟨j,hj,rfl⟩

#print axioms make_class
end Broadcast.Rates
