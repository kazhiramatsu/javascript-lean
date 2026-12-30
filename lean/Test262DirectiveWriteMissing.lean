import Test262DirectiveCall
import ObjectAssignmentEnv
import ObjectDefineOwn

/-!
A concrete reference and PutValue for the unresolved name. Strict
assignment throws a fresh ReferenceError before any global mutation.
Ordinary creation receives the global object as its receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number)
abbrev V := Objects.Value

structure Event where
  callee : ObjectId
  receiver : V
  arguments : List V

structure Memory where
  events : List Event := []
  unsupported : Bool := false

abbrev World := Heap Memory
def target := key "test262unresolvable"
def nilValue := Objects.Value.primitive .null

def noAccessor : Calls Memory := fun _ _ _ h =>
  (.normal .undef,{h with extra := {h.extra with unsupported := true}})

def proto : Object :=
  {properties := [(key "constructor",.data (.object 4) true false true)]}

def exception : Object := {prototype := some 3}

def reference (h : World) : V × World :=
  let (i,t) := h.allocate exception
  (.object i,t)

def context (strict : Bool) : Compound.Env.Context Memory where
  name := (bytes "test262unresolvable").map Char.toNat
  strict := strict
  unscopables := 0
  calls := noAccessor
  load := fun _ _ => none
  store := fun _ _ _ => none
  referenceError := reference

/-- Only one observed name is projected here. None of the function
parameters, lexical names or catch bindings can resolve it. -/
def scope : List Compound.Env.Record := [.frame 0,.object 0 false]

def assignment (strict : Bool) :=
  Assignment.Env.actions (context strict) 0 scope (fun h _ => some (.normal nilValue,h))

def put (strict : Bool) (h : World) := Assignment.run (assignment strict) h

theorem strict_error {h : World}
    (absent : Compound.Env.Resolves (context true) h scope (.normal none,h)) :
    put true h = some (.throwValue (reference h).1,(reference h).2) ∧
    ∃ id, (reference h).1 = .object id ∧ h.node id = none ∧
      (reference h).2.node id = some exception ∧
      ∀ j o, h.node j = some o → (reference h).2.node j = some o :=
  ⟨Assignment.Env.strict_missing absent rfl rfl rfl,
    _,rfl,h.allocate_fresh exception,h.node_allocate exception,fun _ _ found => Heap.allocate_preserves found exception⟩

theorem sloppy_create {h t : World}
    (absent : Compound.Env.Resolves (context false) h scope (.normal none,h))
    (write : Set noAccessor h 0 target nilValue (.object 0) h.nodes.length (.normal true,t)) :
    put false h = some (.normal nilValue,t) :=
  Assignment.Env.implicit_global absent rfl rfl write

theorem identified {h : World} (base : h.node 3 = some proto) :
    ∃ i, (reference h).1 = .object i ∧
      Get noAccessor (reference h).2 i (key "constructor") (.object i) 2
        (.normal (.object 4),(reference h).2) := by
  refine ⟨_,rfl,?_⟩
  exact ⟨_,.parent (Heap.node_allocate h exception) rfl rfl
    (.own (Heap.allocate_preserves base exception) rfl),.data⟩

end JsProof.Test262.DirectiveWrite
