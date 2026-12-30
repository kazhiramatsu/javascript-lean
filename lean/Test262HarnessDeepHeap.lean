import Test262HarnessSelf
import ObjectKeyedVisit
import ObjectForInExact
import ObjectArrayCreate

/-!
Closed ordinary objects, arrays, primitive wrappers, maps and sets. Keep only the intrinsic properties read by this helper. Symbol keys 0 and 1 denote @@toStringTag and @@iterator, disjoint from every script allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
theorem gate {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases yes : p
  · rw [guard,ite_eq_left yes];exact ⟨fun _ => yes,fun _ => rfl⟩
  · rw [guard,ite_eq_right yes];exact ⟨(fun eq => by cases eq),fun h => False.elim (yes h)⟩

inductive Expr where
  | literal (v : Datum)
  | ref (x : String)
  | symbol
  | box (v : Expr)
  | array (items : List Expr)
  | fields (names : List Text) (items : List Expr)
  | collection (paired : Bool) (args : List Expr)
  deriving Lean.ToExpr

inductive Statement where
  | bind (name : String) (value : Expr)
  | link (name : String) (field : Text) (source : String)
  | probe (expectedFailure : Bool) (left right : Expr)
  deriving Lean.ToExpr

abbrev Program := List Statement

inductive Slot where
  | ordinary
  | wrapper (value : V)
  | array (length : Nat)
  | collection (paired : Bool) (xs : Keyed.Table)

structure Store where
  heap : World
  slots : List (ObjectId × Slot) := []
  fresh : Nat := 2

def tag (name : String) : Object :=
  {prototype := some 0,
   properties := [(.symbol 0,.data (str name) false false true),
     (.symbol 1,.data (.object 40) true false true)]}

def initial : Store :=
  let base := HarnessSelf.initial.setNode 0 {}
  let proto : Object := {prototype := some 0, properties := [(key "valueOf",.data (.object 39) true false true)]}
  let fn := HarnessSelf.functionObject
  let builtins : List Object :=
    [Arrays.build (some 0) 0 [],tag "Map",tag "Set",proto,fn,fn]
  {heap := {base with nodes := base.nodes ++ builtins}}

def slot (s : Store) (i : ObjectId) : Option Slot := slotAt i s.slots
where
  slotAt (i : ObjectId) : List (ObjectId × Slot) → Option Slot
    | [] => none
    | (j,x)::rest => if i = j then some x else slotAt i rest

def alloc (s : Store) (o : Object) (brand : Slot) : V × Store :=
  let (i,h) := s.heap.allocate o
  (.object i,{s with heap := h, slots := (i,brand)::s.slots})

theorem allocated (s : Store) (o : Object) (brand : Slot) :
    (alloc s o brand).1 = .object s.heap.nodes.length ∧
    slot (alloc s o brand).2 s.heap.nodes.length = some brand := by
  refine ⟨rfl,?_⟩
  change slot.slotAt s.heap.nodes.length ((s.heap.nodes.length,brand)::s.slots) = _
  rw [slot.slotAt,ite_eq_left rfl]

def read (s : Store) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get TryCatch.calls s.heap i k (.object i) s.heap.nodes.length | none
  pure v

theorem read_ok {s i k v} (ok : read s i k = some v) :
    ∃ h, Get TryCatch.calls s.heap i k (.object i) s.heap.nodes.length (.normal v,h) := by
  obtain ⟨⟨r,t⟩,found,last⟩ := Assign.bind_some_iff.mp ok
  cases r <;> cases last
  exact ⟨t,get_iff.mpr found⟩

def link (strict : Bool) (dst : String) (field : Text) (src : String) (s : Store) :
    Option Store := do
  let .object i ← fetch strict dst s.heap | none
  let .ordinary ← slot s i | none
  let v ← fetch strict src s.heap
  let (.normal true,h) ← Objects.set TryCatch.calls s.heap i (.string field) v (.object i)
    s.heap.nodes.length | none
  pure {s with heap := h}

theorem linked {strict dst field src s t} (ok : link strict dst field src s = some t) :
    ∃ i v, fetch strict dst s.heap = some (.object i) ∧ slot s i = some .ordinary ∧
      fetch strict src s.heap = some v ∧
      Objects.Set TryCatch.calls s.heap i (.string field) v (.object i) s.heap.nodes.length
        (.normal true,t.heap) ∧ t.slots = s.slots := by
  obtain ⟨x,left,rest⟩ := Assign.bind_some_iff.mp ok
  cases x <;> try cases rest; done
  obtain ⟨brand,id,rest⟩ := Assign.bind_some_iff.mp rest
  cases brand <;> try cases rest; done
  obtain ⟨v,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,h⟩,acted,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest; done
  rename_i b
  cases b <;> cases rest
  exact ⟨_,v,left,id,right,set_iff.mpr acted,rfl⟩

def entries (s : Store) (i : ObjectId) : Nat → Nat → Option (List V)
  | _,0 => some []
  | j,n+1 => do pure ((← read s i (Assign.indexKey j)) :: (← entries s i (j+1) n))

def elements (s : Store) (i : ObjectId) (n : Nat) : Option (List V) := do
  guard (read s i (key "length") = some (num n))
  entries s i 0 n

def position : List V → Nat → Option V
  | [],_ => none
  | v::_,0 => some v
  | _::vs,n+1 => position vs n

theorem indexed {s i j n vs} (ok : entries s i j n = some vs) :
    vs.length = n ∧ ∀ (k : Nat) v, position vs k = some v → read s i (Assign.indexKey (j+k)) = some v := by
  induction n generalizing j vs with
  | zero => cases ok; exact ⟨rfl,fun k _ bad => by cases k <;> cases bad⟩
  | succ n ih =>
    obtain ⟨v,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨xs,more,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    obtain ⟨size,pos⟩ := ih more
    refine ⟨congrArg Nat.succ size,?_⟩
    intro k x eq
    cases k with
    | zero => cases eq;exact first
    | succ k =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact pos k x eq

end JsProof.Test262.HarnessDeep
