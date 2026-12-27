import Test262FunctionMetadataSyntax

/-!
The heap tracks ordinary own slots and Symbol identity separately from
its optional description. Metadata values are UTF-16 strings and safe
nonnegative integer arities. Class static elements can subsequently
replace the initial configurable name or length slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

inductive Event where
  | verified (label : Text) (observed : JSVal) (writable enumerable configurable : Bool)
  | different (style : Style) (observed : JSVal) (expected : Text)
  deriving Repr, DecidableEq

structure Cell where
  writable : Bool
  value : JSVal

structure State where
  h : Store := {extra := {}}
  names : List (String × Cell) := []
  symbols : List (SymbolId × Option Text) := []
  plain : List ObjectId := []
  events : List Event := []

def fetch (x : String) : List (String × Cell) → Option Cell
  | [] => none
  | (y,v)::rest => if x = y then some v else fetch x rest

def State.cell (s : State) (x : String) : Option Cell := fetch x s.names

def State.read (s : State) (x : String) : Option JSVal :=
  (s.cell x).map Cell.value

def State.put (s : State) (x : String) (writable : Bool) (v : JSVal) : State :=
  {s with names := (x,⟨writable,v⟩)::s.names}

def State.bind (s : State) (kind : Binding) (x : String) (v : JSVal) : Option State := do
  guard (s.cell x).isNone
  return s.put x (kind != .constant) v

def State.assign (s : State) (x : String) (v : JSVal) : Option State := do
  let b ← s.cell x
  guard b.writable
  return s.put x true v

def State.emit (s : State) (e : Event) : State := {s with events := s.events ++ [e]}

def State.symbol (s : State) (desc : Option Text) : JSVal × State :=
  let id := s.symbols.length
  (.symbol id,{s with symbols := (id,desc)::s.symbols})

def State.description (id : SymbolId) : List (SymbolId × Option Text) → Option (Option Text)
  | [] => none
  | (current,d)::rest => if id = current then some d else description id rest

def symbolName : Option Text → Text
  | none => []
  | some s => [91] ++ s ++ [93]

structure Resolved where
  key : Key
  display : Text

def Label.resolve (s : State) : Label → Option Resolved
  | .text t => some ⟨.string t,t⟩
  | .computed x => do
    let some (.symbol id) := s.read x | none
    let desc ← State.description id s.symbols
    return ⟨.symbol id,symbolName desc⟩

def Role.decorate (part : Text) : Role → Text
  | .data => part
  | .getter => ascii "get " ++ part
  | .setter => ascii "set " ++ part

def FunctionValue.title (f : FunctionValue) (hint : Text) (role : Role) : Text :=
  match f.name with
  | some x => ascii x
  | none => if f.infer then role.decorate hint else []

def FunctionValue.arity (f : FunctionValue) : Nat := Defaults.arity f.parameters

def FunctionValue.slots (f : FunctionValue) (hint : Text) (role : Role) : Object :=
  {properties := [
    (key "length", .data (number f.arity) false false true),
    (key "name", .data (textValue (f.title hint role)) false false true)]}

def State.allocate (s : State) (o : Object) : ObjectId × State :=
  let (id,h) := s.h.allocate o
  (id,{s with h})

def FunctionValue.allocate (s : State) (f : FunctionValue) (hint : Text)
    (role : Role) : ObjectId × State := s.allocate (f.slots hint role)

theorem slots_length (f : FunctionValue) (hint : Text) (role : Role) :
    (f.slots hint role).own (key "length") =
      some (.data (number (Defaults.arity f.parameters)) false false true) := rfl

theorem slots_name (f : FunctionValue) (hint : Text) (role : Role) :
    (f.slots hint role).own (key "name") =
      some (.data (textValue (f.title hint role)) false false true) := rfl

theorem allocation {s : State} {f : FunctionValue} {hint role id after}
    (ran : f.allocate s hint role = (id,after)) :
    s.h.node id = none ∧ after.h.node id = some (f.slots hint role) := by
  cases ran
  exact ⟨Heap.allocate_fresh s.h (f.slots hint role),
    Heap.node_allocate s.h (f.slots hint role)⟩

theorem described (s : State) (description : Option Text) :
    State.description s.symbols.length (s.symbol description).2.symbols = some description := by
  rw [State.symbol]
  change State.description s.symbols.length ((s.symbols.length,description)::s.symbols) = _
  rw [State.description,ite_eq_left rfl]
end JsProof.Test262.FunctionMetadata
