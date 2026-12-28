import Test262PrototypeChangeRealm

/-! Closed expressions. Identifiers denote hoisted Script bindings.
An early read of an uninitialized var sees undefined. Symbol allocation
has a separate identity space. The descriptor projection is a fresh
snapshot, so its getter and setter are the actual intrinsic references. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open Objects
open DescriptorScripts (Store State V root)
open Values (Datum Text)
open Objects.Prototypes.Change (API)

inductive Atom where
  | literal (d : Datum)
  | objectProto
  | arrayProto
  | variableRef (name : String)
  | fresh
  | decorated (key : Text) (name : String)
  | create (prototype : Option String)
  | symbol
  | method (write : Bool)
  deriving Lean.ToExpr, Repr

inductive Action where
  | read (term : Atom)
  | invoke (api : API) (x y : Atom)
  | prototype (x : Atom)
  | legacyCall (method : String) (receiver argument : Atom)
  | assign (receiver value : Atom)
  | member (name : String) (key : Text)
  | typeofRef (name : String)
  | prevent (receiver : Atom)
  deriving Lean.ToExpr, Repr

inductive Item where
  | declare (name : String) (rhs : Option Action)
  | write (name : String) (rhs : Action)
  | effect (action : Action)
  | same (action : Action) (expected : Atom)
  | throws (action : Action)
  | absent (name : String) (field : Text)
  | binding (d : Datum)
  deriving Lean.ToExpr, Repr

def allocate (h : Store) (o : Object) : V × Store :=
  (.object h.nodes.length,(h.allocate o).2)

def symbol (h : Store) : V × Store :=
  (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols+1}})

def atom (h : Store) : Atom → Option (V × Store)
  | .literal d => some (.primitive d,h)
  | .objectProto => some (.object root,h)
  | .arrayProto => some (.object arrayProto,h)
  | .variableRef name => do return (← DescriptorScripts.lookup h name,h)
  | .fresh => some (allocate h DescriptorScripts.normalObject)
  | .decorated k name => do
    let v ← DescriptorScripts.lookup h name
    return allocate h (DescriptorScripts.normalObject.put (.string k) (.fresh v))
  | .create none => some (allocate h {})
  | .create (some name) => do
    let v ← DescriptorScripts.lookup h name
    let parent ← Prototypes.decode v
    return allocate h {prototype := parent}
  | .symbol => some (symbol h)
  | .method write => extract h write

theorem symbol_fresh (h : Store) :
    (symbol h).1 ≠ (symbol (symbol h).2).1 ∧ (symbol h).2.nodes = h.nodes := by
  constructor
  · change Objects.Value.symbol h.extra.symbols ≠ .symbol (h.extra.symbols+1)
    intro same
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (Objects.Value.symbol.inj same)
  · rfl

def intrinsicName (v : V) : Option Values.Text :=
  match v with
  | .object i => if i == getter || i == setter then some (Assignments.ascii "function")
    else none
  | _ => none

end JsProof.Test262.PrototypeChange
