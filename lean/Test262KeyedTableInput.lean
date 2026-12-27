import Test262KeyedTableRealm

/-!
Expression inputs execute from left to right. The heap allocator gives
each literal object a fresh identity. Symbols are allocated independently
of the object heap. A symbol from the registry is the only registered
kind the source grammar can produce.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def make (s : State) (o : Object) : V × State :=
  let (i,h) := s.heap.allocate o
  (.object i,{s with heap := h})

def dense (s : State) (xs : List V) : Option (V × State) := do
  let o ← Arrays.literal (some ObjectBox.Brand.array.prototype) (xs.map some)
  return make s o

def object : Object := Boxing.blank ObjectBox.Brand.ordinary.prototype

def bound (s : State) (x : String) : Option ObjectId := do
  let .object id ← ObjectBox.lookup s.heap x | none
  return id

def value (s : State) : Leaf → Option (V × State)
  | .literal d => some (.primitive d,s)
  | .localVar x => do return (← ObjectBox.lookup s.heap x,s)
  | .blank => some (make s object)
  | .field x v => some (make s (object.put (.string x) (.fresh (.primitive v))))
  | .emptyArray => dense s []
  | .symbol d =>
    let id := Symbols.next s.symbols
    let h := Symbols.Cell.localId s.symbols.length d::s.symbols
    some (.symbol id,{s with symbols := h})
  | .intern x =>
    let (id,h) := Symbols.intern x s.symbols
    some (.symbol id,{s with symbols := h})
  | .wellKnown c => some (.symbol c.id,s)
  | .proto b => do
    let v ← ObjectBox.read s.heap (ctor b) (key "prototype")
    return (v,s)
  | .protoOf x => do
    let id ← bound s x
    let (.normal v,h) ← Lineage.objectGet ObjectBox.realm s.heap (.object id) | none
    return (v,{s with heap := h})

def collect (read : State → α → Option (V × State)) (s : State) :
    List α → Option (List V × State)
  | [] => some ([],s)
  | x::xs => do
    let (v,t) ← read s x
    let (vs,z) ← collect read t xs
    return (v::vs,z)

inductive Collected (read : State → α → Option (V × State)) :
    State → List α → List V → State → Prop
  | nil : Collected read s [] [] s
  | next : read s x = some (v,t) → Collected read t xs vs z →
      Collected read s (x::xs) (v::vs) z

def item (s : State) : Item → Option (V × State)
  | .atom v => value s v
  | .array xs => do
    let (vs,t) ← collect value s xs
    dense t vs

inductive Source where
  | omit
  | nullish (d : Datum)
  | iterable (id : ObjectId) (length : Nat)

def Source.args : Source → List V
  | .omit => []
  | .nullish d => [.primitive d]
  | .iterable id _ => [.object id]

def input (s : State) : Initial → Option (Source × State)
  | .omit => some (.omit,s)
  | .nullish d => if d = .null ∨ d = .undef then some (.nullish d,s) else none
  | .array xs => do
    let (vs,t) ← collect item s xs
    let (.object i,u) ← dense t vs | none
    return (.iterable i vs.length,u)

variable {s t : State} {i : ObjectId} {x : String} {vs : List V}
  {α : Type} {xs : List α} {read : State → α → Option (V × State)}

theorem bound_iff : bound s x = some i ↔ ObjectBox.lookup s.heap x = some (.object i) := by
  constructor
  · intro ok
    obtain ⟨v,found,done⟩ := unpack ok
    cases v <;> cases done
    exact found
  · intro ok; exact repack ok rfl

theorem allocated {o : Object} (made : make s o = (.object i,t)) :
    s.heap.node i = none ∧ t.heap.node i = some o := by
  cases made
  exact ⟨Heap.allocate_fresh s.heap o,Heap.node_allocate s.heap o⟩

theorem dense_own (made : dense s vs = some (.object i,t)) :
    s.heap.node i = none ∧ ∃ o, t.heap.node i = some o ∧
      Arrays.lengthOf o = some (vs.length,true) ∧
      o.prototype = some ObjectBox.Brand.array.prototype ∧
      ∀ j, j < Arrays.maxLength →
        o.own (Assign.indexKey j) = (Arrays.slot (vs.map some) j).map Descriptor.fresh := by
  obtain ⟨o,literal,done⟩ := unpack made
  obtain ⟨fresh,hit⟩ := allocated (Option.some.inj done)
  obtain ⟨length,proto⟩ := Arrays.literal_length literal
  rw [List.length_map] at length
  exact ⟨fresh,o,hit,length,proto,Arrays.literal_slot literal⟩

theorem collected_iff :
    collect read s xs = some (vs,t) ↔ Collected read s xs vs t := by
  constructor
  · intro ok
    induction xs generalizing s vs with
    | nil => cases ok; exact .nil
    | cons _ _ ih =>
      obtain ⟨⟨_,_⟩,found,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,more,done⟩ := unpack ok
      cases done
      exact .next found (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | next read _ more => exact repack read (repack more rfl)
end JsProof.Test262.KeyedTable
