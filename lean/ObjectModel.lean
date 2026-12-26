import ValueDomain

/- Ordinary objects contain complete data or accessor descriptors.
   Names and values retain symbol identities. String keys are raw UTF-16
   units, including lone surrogates. Object slots preserve creation order. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects
open JsProof.Values

abbrev ObjectId := Nat
abbrev SymbolId := Nat

inductive Key where
  | string (units : Text)
  | symbol (id : SymbolId)
  deriving Repr, DecidableEq, Lean.ToExpr

def Key.Valid : Key → Prop
  | .string units => Text.Representable units
  | .symbol _ => True

inductive Value where
  | primitive (datum : Datum)
  | object (id : ObjectId)
  | symbol (id : SymbolId)
  deriving Repr, DecidableEq, Lean.ToExpr

def Value.undef := Value.primitive .undef

inductive Descriptor where
  | data (value : Value) (writable enumerable configurable : Bool)
  | accessor (getter setter : Option ObjectId) (enumerable configurable : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Descriptor.enumerable : Descriptor → Bool
  | .data _ _ e _ | .accessor _ _ e _ => e

def Descriptor.configurable : Descriptor → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

def Descriptor.fresh (v : Value) := Descriptor.data v true true true

structure Object where
  prototype : Option ObjectId := none
  extensible : Bool := true
  properties : List (Key × Descriptor) := []
  deriving Repr, DecidableEq, Lean.ToExpr

structure Heap (S : Type) where
  nodes : List Object := []
  extra : S
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Completion (A : Type) where
  | normal (value : A)
  | typeError
  | throwValue (value : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Outcome (S A : Type) := Completion A × Heap S

-- A callable ID identifies a supplied state transformer. A strict getter
-- receives the original receiver with [], and a setter receives [value].
abbrev Calls (S : Type) := ObjectId → Value → List Value → Heap S → Outcome S Value

variable {S A B : Type}

def Completion.map (f : A → B) : Completion A → Completion B
  | .normal a => .normal (f a)
  | .typeError => .typeError
  | .throwValue v => .throwValue v

def Outcome.map (f : A → B) (out : Outcome S A) : Outcome S B :=
  (out.1.map f,out.2)

def Outcome.bind (out : Outcome S A) (k : A → Heap S → Option (Outcome S B)) :
    Option (Outcome S B) :=
  match out.1 with
  | .normal a => k a out.2
  | .typeError => some (.typeError,out.2)
  | .throwValue v => some (.throwValue v,out.2)

private def find (key : Key) : List (Key × Descriptor) → Option Descriptor
  | [] => none
  | (k,d) :: ps => if key = k then some d else find key ps

private def write (key : Key) (desc : Descriptor) :
    List (Key × Descriptor) → List (Key × Descriptor)
  | [] => [(key,desc)]
  | (k,d) :: ps =>
    if key = k then (k,desc) :: ps else (k,d) :: write key desc ps

private def remove (key : Key) : List (Key × Descriptor) → List (Key × Descriptor)
  | [] => []
  | (k,d) :: ps => if key = k then remove key ps else (k,d) :: remove key ps

def Object.own (o : Object) (key : Key) : Option Descriptor := find key o.properties

def Object.creationOrder (o : Object) := o.properties.map Prod.fst

def Object.Unique (o : Object) : Prop := o.creationOrder.Nodup

-- These two operations build raw object states. Public ECMAScript
-- methods must check attributes before calling them.
def Object.put (o : Object) (key : Key) (d : Descriptor) : Object :=
  {o with properties := write key d o.properties}

def Object.erase (o : Object) (key : Key) : Object :=
  {o with properties := remove key o.properties}

private def atSlot : List Object → Nat → Option Object
  | [], _ => none
  | o :: _, 0 => some o
  | _ :: rest, i+1 => atSlot rest i

def Heap.node (h : Heap S) (id : ObjectId) : Option Object := atSlot h.nodes id

def Heap.setNode (h : Heap S) (id : ObjectId) (o : Object) : Heap S :=
  {h with nodes := h.nodes.set id o}

def Heap.allocate (h : Heap S) (o : Object) : ObjectId × Heap S :=
  (h.nodes.length,{h with nodes := h.nodes ++ [o]})


theorem Object.own_put (o : Object) (key : Key) (d : Descriptor) :
    (o.put key d).own key = some d := by
  change find key (write key d o.properties) = _
  induction o.properties with
  | nil => simp only [write,find,ite_true]
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k; simp only [write,find,ite_true]
    · simp only [write,find,ite_eq_right eq,ih]

theorem Object.own_put_other (o : Object) {key q : Key} (ne : q ≠ key) (d : Descriptor) :
    (o.put key d).own q = o.own q := by
  change find q (write key d o.properties) = find q o.properties
  induction o.properties with
  | nil => simp only [write,find,ite_eq_right ne]
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k; simp only [write,find,ite_true,ite_eq_right ne]
    · simp only [write,find,ite_eq_right eq,ih]

theorem Object.own_erase (o : Object) (key : Key) :
    (o.erase key).own key = none := by
  change find key (remove key o.properties) = _
  induction o.properties with
  | nil => rfl
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k; simp only [remove,ite_true,ih]
    · simp only [remove,find,ite_eq_right eq,ih]

theorem Object.own_erase_other (o : Object) {key q : Key} (ne : q ≠ key) :
    (o.erase key).own q = o.own q := by
  change find q (remove key o.properties) = find q o.properties
  induction o.properties with
  | nil => rfl
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k; simp only [remove,find,ite_true,ite_eq_right ne,ih]
    · simp only [remove,find,ite_eq_right eq,ih]

theorem Object.mem_creationOrder (o : Object) (key : Key) :
    key ∈ o.creationOrder ↔ (o.own key).isSome = true := by
  unfold creationOrder own
  induction o.properties with
  | nil => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    rw [List.map_cons,List.mem_cons,find]
    by_cases eq : key = k
    · subst k; exact ⟨fun _ => by rw [ite_eq_left rfl]; rfl,fun _ => .inl rfl⟩
    · rw [ite_eq_right eq]
      exact ⟨fun mem => ih.mp (mem.resolve_left eq),fun mem => .inr (ih.mpr mem)⟩

theorem Object.creationOrder_put (o : Object) (key : Key) (d : Descriptor) :
    (o.put key d).creationOrder =
      if (o.own key).isSome then o.creationOrder else o.creationOrder ++ [key] := by
  change (write key d o.properties).map Prod.fst =
    if (find key o.properties).isSome then o.properties.map Prod.fst
    else o.properties.map Prod.fst ++ [key]
  induction o.properties with
  | nil => rfl
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k; rw [write,find,ite_eq_left rfl,ite_eq_left rfl]; rfl
    · simp only [write,find,ite_eq_right eq,List.map_cons,ih]
      cases (find key ps).isSome <;> rfl

theorem Object.creationOrder_erase (o : Object) (key : Key) :
    (o.erase key).creationOrder = o.creationOrder.filter (fun k => decide (k ≠ key)) := by
  change (remove key o.properties).map Prod.fst =
    (o.properties.map Prod.fst).filter (fun k => decide (k ≠ key))
  induction o.properties with
  | nil => rfl
  | cons head ps ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : key = k
    · subst k
      simp only [remove,ite_true,ih,List.map_cons,List.filter_cons,
        decide_eq_false (fun no : key ≠ key => no rfl),Bool.false_eq_true,ite_false]
    · simp only [remove,ite_eq_right eq,ih,List.map_cons,List.filter_cons,
        decide_eq_true (Ne.symm eq),ite_true]

private theorem fresh_append {key : Key} {keys : List Key}
    (unique : keys.Nodup) (fresh : key ∉ keys) : (keys ++ [key]).Nodup := by
  induction keys with
  | nil => exact List.nodup_cons.mpr ⟨fun h => (by cases h),.nil⟩
  | cons k ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    rw [List.cons_append]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih rest (fun h => fresh (.tail _ h))⟩
    intro mem
    rcases List.mem_append.mp mem with left|right
    · exact absent left
    · have eq := List.mem_singleton.mp right
      subst k
      exact fresh (.head _)

theorem Object.Unique.put {o : Object} (unique : o.Unique) (key : Key) (d : Descriptor) :
    (o.put key d).Unique := by
  rw [Object.Unique,Object.creationOrder_put]
  split
  · exact unique
  next missing =>
    exact fresh_append unique (fun mem => missing ((o.mem_creationOrder key).mp mem))

theorem Object.Unique.erase {o : Object} (unique : o.Unique) (key : Key) :
    (o.erase key).Unique := by
  rw [Object.Unique,Object.creationOrder_erase]
  exact List.Pairwise.filter _ unique

theorem Heap.node_lt {h : Heap S} {id : ObjectId} {o : Object} (hit : h.node id = some o) :
    id < h.nodes.length := by
  suffices ∀ ns j, atSlot ns j = some o → j < ns.length from this _ _ hit
  intro ns
  induction ns with
  | nil => intro j eq; cases j <;> cases eq
  | cons a as ih =>
    intro j eq
    cases j with
    | zero => exact Nat.succ_pos _
    | succ j => exact Nat.succ_lt_succ (ih j eq)

theorem Heap.node_setNode {h : Heap S} {i : ObjectId} {old : Object}
    (found : h.node i = some old) (n : Object) : (h.setNode i n).node i = some n := by
  suffices ∀ ns j, atSlot ns j = some old → atSlot (ns.set j n) j = some n from this _ _ found
  intro ns
  induction ns with
  | nil => intro j eq; cases j <;> cases eq
  | cons a as ih =>
    intro j eq
    cases j with
    | zero => rfl
    | succ j => exact ih j eq

theorem Heap.node_setNode_other (h : Heap S) {i j : ObjectId} (ne : j ≠ i) (n : Object) :
    (h.setNode i n).node j = h.node j := by
  suffices ∀ ns i j, j ≠ i → atSlot (ns.set i n) j = atSlot ns j from this _ _ _ ne
  intro ns
  induction ns with
  | nil => intro i j _; cases i <;> cases j <;> rfl
  | cons a as ih =>
    intro i j diff
    cases i <;> cases j <;> first | rfl | contradiction | exact ih _ _ (fun eq => diff (congrArg Nat.succ eq))

theorem Heap.node_allocate (h : Heap S) (o : Object) :
    (h.allocate o).2.node (h.allocate o).1 = some o := by
  change atSlot (h.nodes ++ [o]) h.nodes.length = _
  induction h.nodes with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Heap.allocate_fresh (h : Heap S) (o : Object) :
    h.node (h.allocate o).1 = none := by
  change atSlot h.nodes h.nodes.length = _
  induction h.nodes with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Heap.allocate_preserves {h : Heap S} {i : ObjectId} {o : Object}
    (hit : h.node i = some o) (new : Object) : (h.allocate new).2.node i = some o := by
  suffices ∀ ns j, atSlot ns j = some o → atSlot (ns ++ [new]) j = some o from this _ _ hit
  intro ns
  induction ns with
  | nil => intro j eq; cases j <;> cases eq
  | cons n ns ih =>
    intro j eq
    cases j with
    | zero => exact eq
    | succ j => exact ih j eq

end JsProof.Objects
