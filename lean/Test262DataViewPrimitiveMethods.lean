import ObjectExoticPrimitive
import Test262DataViewBytes

/-! The coercion argument never escapes one assertion. Local object
ids distinguish own functions, inherited methods, a shared throwing
function and two different error constructors. Each retrieval goes
through ordinary [[Get]]. Both retrievals and calls are logged. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewPrimitive
open Objects Conversion

inductive Body where
  | number (n : Nat)
  | object
  | wrapped (n : Nat)
  | custom
  | harness
  | self
  | text
  deriving Repr, Lean.ToExpr

inductive Field where
  | undef | null | inert | number (n : Nat)
  | method (body : Body) | poison
  deriving Repr, Lean.ToExpr

structure Hooks where
  exotic : Option Field := none
  valueOf : Option Field := none
  toString : Option Field := none
  deriving Repr, Lean.ToExpr

inductive Observation where
  | get (key : Key)
  | invoke (fn : ObjectId) (receiver : Objects.Value) (args : List Objects.Value)
  deriving Repr, Lean.ToExpr

abbrev Log := List Observation
abbrev ResultHeap := Heap Log
abbrev Reply := Objects.Outcome Log Objects.Value

def symbol : SymbolId := 3
def constructorKey := Key.string (Assignments.ascii "constructor")

inductive Exception where
  | custom | harness
  deriving Repr, Lean.ToExpr

def Exception.prototype : Exception → ObjectId
  | .custom => 8
  | .harness => 10

def Exception.ctor (e : Exception) : ObjectId := e.prototype + 1

def Exception.node (e : Exception) : Object :=
  ({} : Object).put constructorKey (.data (.object e.ctor) true false true)

def Exception.fresh (e : Exception) : Object := {prototype := some e.prototype}

def Field.value (id : ObjectId) : Field → Objects.Value
  | .undef => .undef
  | .null => .primitive .null
  | .inert => .object 12
  | .number n => .primitive (.number (.ofNat n))
  | .method _ => .object id
  | .poison => .object 7

def insert (o : Object) (key : Key) (fn : ObjectId) : Option Field → Object
  | none => o
  | some f => o.put key (.fresh (f.value fn))

def receiver (p : Hooks) : Object :=
  insert (insert (insert {prototype := some 1} (.symbol symbol) 2 p.exotic)
    valueOfKey 3 p.valueOf) toStringKey 4 p.toString

def prototype : Object :=
  (({} : Object).put valueOfKey (.data (.object 5) true false true)).put toStringKey
    (.data (.object 6) true false true)

def initial (p : Hooks) : ResultHeap :=
  ⟨[receiver p,prototype,{},{},{},{},{},{},Exception.custom.node,{},
    Exception.harness.node,{},{}],[]⟩

def noGetter : Calls Log := fun _ _ _ h => (.typeError,h)

def record (h : ResultHeap) (event : Observation) : ResultHeap :=
  {h with extra := event :: h.extra}

def read (h : ResultHeap) (i : ObjectId) (key : Key) : Option Reply := do
  let (result,t) ← Objects.get noGetter h i key (.object i) 2
  return (result,record t (.get key))

theorem read_iff {h : ResultHeap} {c : Objects.Completion Objects.Value} {t : ResultHeap} :
    read h i key = some (c,t) ↔
      ∃ u, Get noGetter h i key (.object i) 2 (c,u) ∧ t = record u (.get key) := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq;exact ⟨_,get_iff.mpr hit,rfl⟩
  · rintro ⟨_,hit,rfl⟩
    rw [read,get_iff.mp hit];rfl

def selected : Option Field → Option Body
  | some (.method b) => some b
  | _ => none

def method (p : Hooks) : ObjectId → Option Body
  | 2 => selected p.exotic
  | 3 => selected p.valueOf
  | 4 => selected p.toString
  | 5 => some .self
  | 6 => some .text
  | 7 => some .harness
  | _ => none

def callable (p : Hooks) (_ : ResultHeap) : Objects.Value → Bool
  | .object id => (method p id).isSome
  | _ => false

def raise (h : ResultHeap) (kind : Exception) : Reply :=
  let (id,t) := h.allocate kind.fresh
  (.throwValue (.object id),t)

def applyBody (h : ResultHeap) (self : Objects.Value) : Body → Reply
  | .number n => (.normal (.primitive (.number (.ofNat n))),h)
  | .wrapped _ | .object =>
    let (id,t) := h.allocate {}
    (.normal (.object id),t)
  | .custom => raise h .custom
  | .harness => raise h .harness
  | .self => (.normal self,h)
  | .text => (.normal DataViewBytes.plainText,h)

def call (p : Hooks) (h : ResultHeap) (fn self : Objects.Value) (args : List Objects.Value) :
    Option Reply := do
  let .object id := fn | none
  let body ← method p id
  return applyBody (record h (.invoke id self args)) self body

def ops (p : Hooks) : Operations Log := ⟨read,callable p,call p⟩

def convert (p : Hooks) : Option Reply :=
  Exotic.run (ops p) symbol (initial p) (some .number) (.object 0)

def Converted (p : Hooks) (r : Reply) : Prop :=
  Exotic.Converts (ops p) symbol (initial p) (some .number) (.object 0) r

theorem converted_iff : convert p = some r ↔ Converted p r := Exotic.run_iff

theorem inherited (p : Hooks) (noneExotic : p.exotic = none) :
    Get noGetter (initial p) 0 (.symbol symbol) (.object 0) 2 (.normal .undef,initial p) := by
  apply get_iff.mpr
  obtain ⟨e,v,s⟩ := p
  cases noneExotic
  cases v <;> cases s <;> rfl

theorem constructors (e : Exception) (p : Hooks) (log : Log) :
    let h := {initial p with extra := log}
    let out := h.allocate e.fresh
    Get noGetter out.2 out.1 constructorKey (.object out.1) 2 (.normal (.object e.ctor),out.2) := by
  cases e <;> exact get_iff.mpr rfl

theorem errors_distinct : Exception.custom.ctor ≠ Exception.harness.ctor := by decide

end JsProof.Test262.DataViewPrimitive
