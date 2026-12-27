import Test262ObjectCreateSyntax
import Test262PropertyHelper

/-!
Ordinary Script realm, sharing the prototype identities of ObjectLineage.
The projected global fields and the domain of var bindings are disjoint.
The global is never admitted as a source of enumerable descriptor keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

inductive Event where
  | call (id : ObjectId) (receiver : V) (args : List V)
  | create (proto : Option ObjectId) (source : V) (result : Objects.Completion V)
      (attributes : List (Key × Descriptor))
  | seen (value : V)
  | same (lhs rhs : V)
  | caught (range : Bool)
  deriving Repr, Lean.ToExpr

structure State where
  locals : List (String × V) := []
  functions : List (ObjectId × Body) := []
  arguments : List ObjectId := []
  created : List ObjectId := []
  invalid : Bool := false
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Response := Outcome State V
def initial : World := ⟨ObjectLineage.initial.nodes,{}⟩

def ordinary : Object := {prototype := objectParent}

def State.record (s : State) (e : Event) : State :=
  {s with events := e::s.events}

def record (h : World) (e : Event) : World :=
  {h with extra := h.extra.record e}

def State.lookup (s : State) (x : String) : Option V :=
  (s.locals.find? fun p => p.1 == x).map Prod.snd

def State.put (s : State) (x : String) (v : V) : State :=
  {s with locals := (x,v)::s.locals}

def State.update (s : State) (x : String) (v : V) : Option State := do
  guard (s.lookup x).isSome
  return s.put x v

def assign (h : World) (x : String) (v : V) : Option World := do
  let s ← h.extra.update x v
  return {h with extra := s}

def resolve (s : State) : Base → Option V
  | .global => some (.object globalId)
  | .math => some (.object mathId)
  | .json => some (.object jsonId)
  | .slot x => s.lookup x

def address (h : World) (b : Base) : Option ObjectId := do
  let .object i ← resolve h.extra b | none
  return i

def State.callback (s : State) (i : ObjectId) : Option Body :=
  (s.functions.find? fun p => p.1 == i).map Prod.snd

def callable (h : World) (i : ObjectId) : Bool :=
  (h.extra.callback i).isSome

def typeof (h : World) : V → V
  | .object i => str (if callable h i then "function" else "object")
  | v => ObjectBox.typeof ObjectBox.initial v

def builtinPrototype (ctor : String) : Option ObjectId := do
  let id ← builtin ctor
  let .object i ← ObjectLineage.read ObjectLineage.initial id (key "prototype") | none
  return i

def Identity.test (h : World) (receiver : V) : Identity → Option Bool
  | .same b => do return ObjectBox.strict receiver (← resolve h.extra b)
  | .arguments => do
    let .object i := receiver | none
    return h.extra.arguments.contains i
  | .inherits ctor => do
    let .object i := receiver | none
    Lineage.contains h i (← builtinPrototype ctor)

def Body.arity : Body → Nat
  | .sum => 2
  | .leaf (.setter _) => 1
  | _ => 0

def literalObject (entries : List (Key × V)) : Object :=
  entries.foldl (fun obj pair => obj.put pair.1 (.fresh pair.2)) ordinary

def register (h : World) (s : State) (fx : Body) : V × World :=
  let id := h.nodes.length
  let fn := (ObjectBox.functionObject fx.arity).put (key "prototype")
      (.data (.object (id+1)) true false false)
  let proto := ordinary.put (key "constructor") (.data (.object id) true false true)
  let t := ((h.allocate fn).2.allocate proto).2
  (.object id,{t with extra := {s with functions := (id,fx)::s.functions}})

theorem register_kept (h : World) (s : State) (fx : Body) :
    Lineage.Kept h (register h s fx).2 := by
  intro i o hit
  exact Heap.allocate_preserves (Heap.allocate_preserves hit _) _
end JsProof.Test262.ObjectCreate
