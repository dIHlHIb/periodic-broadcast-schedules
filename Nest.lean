import Std
/- AI-generated. No human review. Sets are predicates. The empty option is idle. -/
namespace Broadcast

abbrev Family (X : Type) := List (X → Prop)
def idle {X : Type} : X → Prop := fun _ => False
def allOf {X : Type} : X → Prop := fun _ => True
def active {X : Type} (R : X → Prop) := ∃ x, R x

def depth {X : Type} (F : Family X) (S : X → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ R ∈ F, active R ∧ (∀ x, R x → S x) ∧
      ∀ x, R x → depth F (fun y => R y ∧ y ≠ x) n

variable {X Y Z : Type}

theorem mapDepth {F : Family X} {G : Family Y} (φ : X → Y)
    (copy : ∀ R ∈ F, ∃ T ∈ G, ∀ y, T y ↔ ∃ x, R x ∧ φ x = y)
    (inj : ∀ x x', φ x = φ x' → x = x')
    {n : Nat} {S : X → Prop} {U : Y → Prop}
    (h : depth F S n) (inc : ∀ x, S x → U (φ x)) : depth G U n := by
  induction n generalizing S U with
  | zero => trivial
  | succ n ih =>
    obtain ⟨R,hr,⟨u,hu⟩,sub,go⟩ := h
    obtain ⟨T,ht,e⟩ := copy R hr
    refine ⟨T,ht,⟨φ u,(e _).mpr ⟨u,hu,rfl⟩⟩,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (e _).mp hy
      exact inc _ (sub x hx)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (e _).mp hy
      exact ih (go x hx) (fun z hz =>
        ⟨(e _).mpr ⟨z,hz.1,rfl⟩, fun eq => hz.2 (inj _ _ eq)⟩)

def cross (l : List X) (r : List Y) (f : X → Y → Z) := l.flatMap fun x => r.map (f x)

theorem crossMem {l : List X} {r : List Y} {x : X} {y : Y} (f : X → Y → Z)
    (hx : x ∈ l) (hy : y ∈ r) : f x y ∈ cross l r f :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

@[simp] theorem crossLength (l : List X) (r : List Y) (f : X → Y → Z) :
    (cross l r f).length = l.length * r.length := by
  induction l with
  | nil => simp [cross]
  | cons a l ih =>
    simp only [cross, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    omega

def both (S : X → Prop) (T : Y → Prop) : X ⊕ Y → Prop := Sum.elim S T
def par (F : Family X) (G : Family Y) := cross F G both

theorem parallel {F : Family X} {G : Family Y} (e : idle ∈ F) (f : idle ∈ G)
    {n k : Nat} {S : X → Prop} {T : Y → Prop} (h : depth F S n) (g : depth G T k)
    {U : X ⊕ Y → Prop} (sx : ∀ x, S x → U (.inl x)) (ty : ∀ y, T y → U (.inr y)) :
    depth (par F G) U (n+k) := by
  induction n generalizing S U T k with
  | zero =>
    rw [Nat.zero_add]
    refine mapDepth Sum.inr ?_ (fun _ _ he => Sum.inr.inj he) g ty
    intro R hr
    refine ⟨both idle R, crossMem both e hr, ?_⟩
    rintro (x|y) <;> simp [both, idle]
  | succ n ih =>
    induction k generalizing T U S with
    | zero =>
      rw [Nat.add_zero]
      refine mapDepth Sum.inl ?_ (fun _ _ he => Sum.inl.inj he) h sx
      intro R hr
      refine ⟨both R idle, crossMem both hr f, ?_⟩
      rintro (x|y) <;> simp [both, idle]
    | succ k jh =>
      obtain ⟨A,ha,⟨a,aA⟩,sa,ga⟩ := h
      obtain ⟨B,hb,⟨b,bB⟩,sb,gb⟩ := g
      refine ⟨both A B, crossMem both ha hb, ⟨.inl a,aA⟩,?_,?_⟩
      · rintro (x|y) hz
        · exact sx x (sa x hz)
        · exact ty y (sb y hz)
      · rintro (x|y) hz
        · change depth _ _ ((n+1)+k)
          rw [Nat.succ_add]
          have db : depth G B (k+1) := ⟨B,hb,⟨b,bB⟩,fun _ t => t,gb⟩
          exact ih (ga x hz) db (fun z h => ⟨h.1, fun eq => h.2 (Sum.inl.inj eq)⟩)
            (fun z h => ⟨h, by simp⟩)
        · have da : depth F A (n+1) := ⟨A,ha,⟨a,aA⟩,fun _ t => t,ga⟩
          exact jh da (gb y hz) (fun z h => ⟨h, by simp⟩)
            (fun z h => ⟨h.1, fun eq => h.2 (Sum.inr.inj eq)⟩)

def cylinder (R : X → Prop) : X × Y → Prop := fun p => R p.1
def inside (x : X) (T : Y → Prop) : X × Y → Prop := fun p => x = p.1 ∧ T p.2
def graft (l : List X) (F : Family X) (G : Family Y) : Family (X × Y) :=
  F.map cylinder ++ cross l G inside

theorem substitute {l : List X} (full : ∀ x, x ∈ l) {F : Family X} {G : Family Y}
    {S : X → Prop} {n k : Nat} (h : depth F S (n+1)) (g : depth G allOf k)
    {U : X × Y → Prop} (inc : ∀ x y, S x → U (x,y)) (yy : Y) :
    depth (graft l F G) U (k+n) := by
  induction n generalizing S U with
  | zero =>
    obtain ⟨A,_,⟨x,hx⟩,sub,_⟩ := h
    refine mapDepth (Prod.mk x) ?_ (fun _ _ eq => (Prod.mk.inj eq).2) g
      (fun y _ => inc x y (sub x hx))
    intro R hr
    refine ⟨inside x R, List.mem_append.mpr (.inr (crossMem inside (full x) hr)), ?_⟩
    rintro ⟨u,v⟩
    simp [inside, and_comm]
  | succ n ih =>
    obtain ⟨A,ha,⟨a,hA⟩,sub,go⟩ := h
    refine ⟨cylinder A,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨A,ha,rfl⟩)),
      ⟨(a,yy),hA⟩, fun p hp => inc _ _ (sub p.1 hp),?_⟩
    rintro ⟨x,y⟩ hx
    exact ih (go x hx) (fun u v hu => ⟨hu.1, fun eq => hu.2 (Prod.mk.inj eq).1⟩)
end Broadcast
