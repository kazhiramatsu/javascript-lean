import Test262TargetSuperClass
import ObjectAssignmentEnv

/-!
The nested callback inherits the class constructor's strictness. Resolution checks the projected local frames and the global object before evaluating the numeric right-hand side. Only an assignment to the missing name in strict code creates the observed ReferenceError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassEntry
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn str ascii hidden)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Strict

def name := ascii "nonExistingBinding"
def missing := Key.string name
def errorProto := TargetSuper.proto (some 0) 7
def refProto := TargetSuper.proto (some 6) 9
def errorCtor := fn 1 "Error" 1 [GeneratorMeta.link 6 false]
def refCtor := fn 7 "ReferenceError" 1 [GeneratorMeta.link 8 false]
def globalWithError := root.put (key "ReferenceError") (.data (.object 9) true false true)
def begin :=
  let h := initial.setNode global globalWithError
  let h := ((h.allocate errorProto).2.allocate errorCtor).2
  ((h.allocate refProto).2.allocate refCtor).2
def ready := fresh origin "C" 0 begin
def receiver : Object := {prototype := some 10}
def before := (ready.allocate receiver).2
def exception : Object := {prototype := some 8}
def after := (before.allocate exception).2

def context (strict : Bool) : Compound.Env.Context Unit where
  name := name
  strict := strict
  unscopables := 1
  calls := deny
  load _ _ := none
  store _ _ _ := none
  referenceError h :=
    let (i,t) := h.allocate exception
    (.object i,t)

def scope : List Compound.Env.Record := [.frame 0,.frame 1,.frame 2,.object global false]
def rhs : Assignment.Env.Right Unit := fun h _ => some (.normal (num 42),h)
def target (strict : Bool) := Assignment.Env.actions (context strict) global scope rhs

def world : GeneratorMeta.World :=
  {helpers := .plain,heap := after,slots := [(7,.ctor),(9,.ctor),(11,.ctor),(13,.plain)]}

def handler (h : Store) : Option Store := do
  let (.throwValue (.object id),t) ← Assignment.run (target true) h | none
  let (.normal value,_) ← Objects.get deny t id (key "constructor") (.object id) 2 | none
  guard (value = .object 9)
  pure t

def body : FunctionNew.Base.Body Unit := fun _ h => do pure (.normal .undef, ← handler h)

theorem resolve (strict : Bool) :
    Compound.Env.Resolves (context strict) before scope (.normal none,before) :=
  Compound.Env.resolve_iff.mp rfl

theorem failure : Assignment.run (target true) before = some (.throwValue (.object 13),after) :=
  Assignment.Env.strict_missing (resolve true) rfl rfl rfl

def loose := before.setNode global (globalWithError.put missing (.fresh (num 42)))

theorem sloppy :
    Assignment.run (target false) before = some (.normal (num 42),loose) ∧
    Get deny loose global missing (.object global) 1 (.normal (num 42),loose) :=
  ⟨Assignment.Env.implicit_global (resolve false) rfl rfl (result:=true) (set_iff.mpr rfl),
    get_iff.mpr rfl⟩

def Observed (strict : Bool) :=
  (∃ e, TargetSuper.lexically strict globalWithError [("C",11)] = some e ∧
    e.read (.script strict) (key "C") = some (.object 11)) ∧
  read ready (key "ReferenceError") (.object 9) ∧
  Assignment.Executes (target true) before (.throwValue (.object 13),after) ∧
  before.node 13 = none ∧ after.node 13 = some exception ∧
  after.node 12 = some receiver ∧
  after.node global = some globalWithError ∧ globalWithError.own missing = none ∧
  Get deny after 13 (key "constructor") (.object 13) 2 (.normal (.object 9),after) ∧
  world.instanceTest (.object 13) 9 = some true ∧
  FunctionNew.Base.Constructed deny body 0 11 ready.nodes.length ready
    (.normal (.object 12),after)

theorem observed (strict : Bool) : Observed strict :=
  ⟨⟨_,rfl,rfl⟩,get_iff.mpr rfl,Assignment.run_iff.mp failure,rfl,rfl,rfl,rfl,rfl,
    get_iff.mpr rfl,rfl,FunctionNew.Base.construct_iff.mp rfl⟩

end Strict

end JsProof.Test262.ClassEntry
