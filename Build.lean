import Nest
/- AI-generated. No human review. -/
namespace Broadcast
variable {X Y : Type}

theorem nodupMap {l : List X} (nd : l.Nodup) (f : X → Y)
    (inj : ∀ x ∈ l, ∀ z ∈ l, f x = f z → x = z) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih ht (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨z,hz,e⟩ := List.mem_map.mp h
    exact hne ((inj z (by simp [hz]) x (by simp) e) ▸ hz)

theorem nodupProd {l : List X} {r : List Y} (hl : l.Nodup) (hr : r.Nodup) :
    (cross l r Prod.mk).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => nodupMap hr _ (fun _ _ _ _ e => (Prod.mk.inj e).2), ?_⟩
  apply List.Pairwise.imp _ hl
  intro a b ne u hu v hv eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  exact ne (Prod.mk.inj eq).1

def realized (m r h : Nat) : Prop :=
  ∃ (X : Type) (l : List X) (F : Family X), l.Nodup ∧ (∀ x, x ∈ l) ∧
    (∃ _ : X, True) ∧ l.length = m ∧ F.length = r ∧ idle ∈ F ∧ depth F allOf h

theorem seed : realized 1 2 1 := by
  refine ⟨Unit,[()],[idle,allOf],by simp,by simp,⟨(),trivial⟩,rfl,rfl,by simp,?_⟩
  exact ⟨allOf, by simp, ⟨(),trivial⟩, fun _ _ => trivial, fun _ _ => trivial⟩

theorem twice {m r h : Nat} (p : realized m r h) : realized (m+m) (r*r) (h+h) := by
  obtain ⟨X,l,F,nd,full,⟨x,_⟩,lm,lr,e,d⟩ := p
  refine ⟨X ⊕ X,l.map Sum.inl ++ l.map Sum.inr,par F F,?_,?_,⟨.inl x,trivial⟩,
    by simp [lm],by simp [par,lr],?_,parallel e e d d (fun _ _ => trivial) (fun _ _ => trivial)⟩
  · refine List.pairwise_append.mpr ⟨nodupMap nd _ (fun _ _ _ _ t => Sum.inl.inj t),
      nodupMap nd _ (fun _ _ _ _ t => Sum.inr.inj t), ?_⟩
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  · rintro (u|v)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨u,full u,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,full v,rfl⟩))
  · have eq : (idle : X ⊕ X → Prop) = both idle idle := by
      funext u
      cases u <;> rfl
    rw [eq]
    exact crossMem both e e

theorem compose {m r h m' r' k : Nat} (p : realized m r (h+1)) (q : realized m' r' k) :
    realized (m*m') (r+m*r') (k+h) := by
  obtain ⟨X,l,F,nd,full,⟨x,_⟩,lm,lr,e,d⟩ := p
  obtain ⟨Y,t,G,nd',full',⟨y,_⟩,lm',lr',_,g⟩ := q
  exact ⟨X × Y,cross l t Prod.mk,graft l F G,nodupProd nd nd',
    fun u => crossMem Prod.mk (full u.1) (full' u.2),⟨(x,y),trivial⟩,
    by simp [lm,lm'],by simp [graft,lm,lr,lr'],
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨idle,e,rfl⟩)),
    substitute full d g (fun _ _ _ => trivial) y⟩

theorem step {m r h : Nat} (p : realized m r (h+1)) :
    realized (4*m * (4*m)) ((1+4*m)*(r*r*(r*r))) (8*h+6+1) := by
  have z := twice (twice p)
  rw [show m+m+(m+m) = 4*m by omega,
      show h+1+(h+1)+(h+1+(h+1)) = 4*h+3+1 by omega] at z
  have w := compose z z
  rw [show 4*h+3+1+(4*h+3) = 8*h+6+1 by omega] at w
  rw [Nat.add_mul, Nat.one_mul]
  exact w

theorem stack {m r h : Nat} (p : realized m r (h+1)) (pos : 0 < m) (two : 2 ≤ r)
    (d : Nat) : ∃ b, realized (m^d) b (d*h+1) ∧ b ≤ r*(2*m)^d := by
  induction d with
  | zero =>
    refine ⟨2,?_,?_⟩
    · simpa using seed
    · simpa using two
  | succ d ih =>
    obtain ⟨b,w,eb⟩ := ih
    refine ⟨r+m*b,?_,?_⟩
    · rw [Nat.pow_succ, Nat.mul_comm (m^d), Nat.succ_mul, show d*h+h+1 = d*h+1+h by omega]
      exact compose p w
    · have ge : 1 ≤ m*(2*m)^d := Nat.mul_pos pos (Nat.pow_pos (by omega))
      have h1 : r ≤ m*(r*(2*m)^d) := by
        simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left r ge
      have h2 := Nat.mul_le_mul_left m eb
      rw [Nat.pow_succ, show r*((2*m)^d*(2*m)) = 2*(m*(r*(2*m)^d)) by
        simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]]
      omega
end Broadcast
