import Batch
namespace Broadcast.Rates
open Classical Sampling
variable {m n d : Nat} {F : Family (Fin m)} {bank : List (Row m)}
  {rows : Nat → Nat → List (Row m)}

def assemble (rows : Nat → Nat → List (Row m)) (J a : Nat) :=
  (List.range J).flatMap fun j => rows j a

theorem stage_prefix {j J : Nat} (h : j ≤ J) (a : Nat) :
    assemble rows j a <+: assemble rows J a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold assemble
  rw [List.range_add, List.flatMap_append]
  exact List.prefix_append _ _

theorem lengths (g : ∀ j, stage F n d bank j (rows j)) (J a : Nat) :
    (assemble rows J a).length = (assemble rows J 0).length := by
  have sz (a : Nat) : (assemble rows J a).length =
      sigma J (fun j => (rows j 0).length) :=
    flat_length _ _ (fun j _ => (g j).1 a)
  rw [sz a,sz 0]

theorem slot_cap (g : ∀ j, stage F n d bank j (rows j)) (J a : Nat) :
    (assemble rows J a).length ≤ 98304 * 2^J := by
  have h := sum_mono (d := J) (f := fun j => (rows j 0).length)
    (g := fun j => 98304 * 2^j) (fun j _ => (g j).2.1)
  rw [lengths g J a, assemble, flat_length _ (fun j => (rows j 0).length) (by intros; rfl)]
  apply Nat.le_trans h
  unfold sigma
  rw [total_mul]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (geom J))

theorem assembled (g : ∀ j, stage F n (min m n) bank j (rows j)) (R b : Nat) :
    let xs := assemble rows (stagesN (min m n) n)
    ∃ K, (b+1)*K ≤ 393216*price m n R b ∧ (∀ a, K ≤ (xs a).length) ∧
      ∀ U ∈ F, serves (fun a => (xs a).take K) U R b := by
  let J := stagesN (min m n) n
  obtain ⟨j,lt,fit,pay⟩ := stopping m n R b
  let K := (assemble rows (j+1) 0).length
  have pre (a : Nat) := stage_prefix (rows := rows) (j := j+1) (J := J) lt a
  refine ⟨K,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left (b+1) (slot_cap g (j+1) 0)
    rw [Nat.pow_succ, Nat.mul_left_comm (b+1), ← Nat.mul_assoc (b+1)] at h
    unfold K; omega
  · intro a
    unfold K
    rw [← lengths g (j+1) a]
    exact (pre a).length_le
  · intro U hu
    apply serves_mono ((g j).2.2.2.2 R b fit U hu)
    intro a
    change rows j a ⊆ (assemble rows J a).take K
    have eq := List.prefix_iff_eq_take.mp (pre a)
    rw [lengths g (j+1) a] at eq
    unfold K
    rw [← eq]
    intro x hx
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_self j),hx⟩

/-- Replace each value by a fixed occurrence in the bank. No fallback element is needed. -/
noncomputable def indices {X : Type} (l xs : List X) (h : xs ⊆ l) : List (Fin l.length) :=
  xs.attach.map fun x => (List.get_of_mem (h x.property)).choose

theorem recover {X : Type} (l xs : List X) (h : xs ⊆ l) :
    (indices l xs h).map l.get = xs := by
  unfold indices
  rw [List.map_map]
  apply Eq.trans _ (List.attach_map_subtype_val xs)
  exact List.map_congr_left (fun x _ => (List.get_of_mem (h x.property)).choose_spec)

theorem same_indices {X : Type} {l xs ys : List X} {h : xs ⊆ l} {g : ys ⊆ l}
    (e : xs = ys) : indices l xs h = indices l ys g := by subst ys; rfl

end Broadcast.Rates
