import Subsets
import Bank

namespace Broadcast.Rates
open Classical Sampling
variable {m n d i : Nat} {F : Family (Fin m)} {l : List (Fin m)}

noncomputable def project (l : List (Fin m)) (U : Fin m → Prop) :=
  l.filter fun j => decide (U j)

theorem projected {U : Fin m → Prop} {j : Fin m} :
    j ∈ project l U ↔ j ∈ l ∧ U j := by simp [project]

theorem pick (live : ∀ U ∈ F, active U) :
    ∃ l : List (Fin m), l.Nodup ∧ l.length ≤ F.length ∧
      ∀ U ∈ F, 0 < (project l U).length := by
  induction F with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons U F ih =>
    obtain ⟨j,hj⟩ := live U (by simp)
    obtain ⟨l,nd,sz,good⟩ := ih (fun V h => live V (by simp [h]))
    by_cases h : j ∈ l
    · refine ⟨l,nd,by simp; omega,?_⟩
      intro V hv
      rcases List.mem_cons.mp hv with e|a
      · subst V; exact List.length_pos_of_mem (projected.mpr ⟨h,hj⟩)
      · exact good V a
    · refine ⟨j::l,List.nodup_cons.mpr ⟨h,nd⟩,by simp [sz],?_⟩
      intro V hv
      rcases List.mem_cons.mp hv with e|a
      · subst V; exact List.length_pos_of_mem (projected.mpr ⟨by simp,hj⟩)
      · have t : (project l V).Sublist (project (j::l) V) :=
          List.Sublist.filter _ ((List.Sublist.refl l).cons _)
        exact Nat.lt_of_lt_of_le (good V a) t.length_le

theorem pool (ok : instanceOK F n) :
    ∃ l : List (Fin m), l.Nodup ∧ l.length ≤ min m n ∧
      ∀ U ∈ F, 0 < (project l U).length := by
  rcases Nat.le_or_ge m n with h|h
  · refine ⟨List.finRange m, finNodup _, by simp; omega,?_⟩
    intro U hu
    obtain ⟨j,hj⟩ := ok.2 U hu
    exact List.length_pos_of_mem (projected.mpr ⟨labels j,hj⟩)
  · obtain ⟨l,nd,sz,g⟩ := pick ok.2
    exact ⟨l,nd,by have := ok.1; omega,g⟩

def inClass (i : Nat) (v : Nat) := 2^i ≤ v ∧ v < 2*2^i

theorem which {v : Nat} (hv : 0 < v) (hd : v ≤ d) :
    ∃ i < L d, inClass i v := by
  have h := Lgt v
  rw [L,Nat.pow_succ'] at h
  exact ⟨v.log2,Lmono hd, Nat.log2_self_le (by omega),h⟩

/-- Use either the actual list or all small subsets, whichever bound applies. -/
theorem groups (nd : l.Nodup) (hd : l.length ≤ d) (sz : F.length ≤ n) (hi : i < L d) :
    ∃ G : List (List (Fin m)), G.length < 2^units d n i ∧
    (∀ v ∈ G, v.Nodup ∧ inClass i v.length) ∧
    ∀ U ∈ F, inClass i (project l U).length → project l U ∈ G := by
  let p := fun v : List (Fin m) => decide (inClass i v.length)
  have spec (T : List (List (Fin m))) (sub : ∀ v ∈ T, v.Sublist l)
      (cover : ∀ U ∈ F, project l U ∈ T) :
      (∀ v ∈ T.filter p, v.Nodup ∧ inClass i v.length) ∧
      ∀ U ∈ F, inClass i (project l U).length → project l U ∈ T.filter p := by
    constructor
    · intro v h
      obtain ⟨a,b⟩ := List.mem_filter.mp h
      exact ⟨nd.sublist (sub v a),of_decide_eq_true b⟩
    · exact fun U h g => List.mem_filter.mpr ⟨cover U h, decide_eq_true g⟩
  unfold units
  rw [Nat.min_def]
  split
  · refine ⟨(F.map (project l)).filter p, ?_, spec _ ?_ ?_⟩
    · apply Nat.lt_of_le_of_lt (List.length_filter_le _ _)
      rw [List.length_map]
      exact Nat.lt_of_le_of_lt sz (Lgt n)
    · intro v hv
      obtain ⟨U,_,rfl⟩ := List.mem_map.mp hv
      exact List.filter_sublist
    · exact fun U h => List.mem_map.mpr ⟨U,h,rfl⟩
  · refine ⟨(subsets l).filter p, class_cap hi hd p ?_,
      spec _ (fun _ h => subset_spec h) (fun _ _ => subset_filter _ _)⟩
    intro k h
    have b : inClass i k.length := of_decide_eq_true h
    exact Nat.le_of_lt b.2

end Broadcast.Rates
