import Test262SmStrictGlobalRead
import ObjectAssignmentEnv
import Test262EvalCellsDispatch

/-!
An unresolved write and its fresh ReferenceError share the same projected global with the loose retry. The declared variable, by contrast, belongs to an eval or caller frame depending on strictness. The two projections agree on the whole visible global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGlobal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Objects.Compound.Env (Context Record Resolves resolve_iff)
open SmStrictSyntax (analyze Shape Decoded decoded_iff directive)


open Assignment (Executes)
open EvalCells (Store gate destination instantiate writeVar fetch enter inside)

abbrev H := Heap Unit
def global (v : V) : Object := {properties := [(key "undeclared",.fresh v)]}
def proto : Object := {properties:=[(key "constructor",.data (.object 2) true false true)]}
def ctor : Object := {properties:=[(key "prototype",.data (.object 1) false false false)]}
def exception : Object := {prototype:=some 1}
def start : H := ⟨[{},proto,ctor],()⟩
def afterError : H := (start.allocate exception).2
def created (v : V) : H := ⟨[global v,proto,ctor,exception],()⟩
def backwards (v : V) : H := ⟨[global v,proto,ctor],()⟩

def context (strict : Bool) : Context Unit :=
  {WithEval.context Unit "undeclared" strict with
    referenceError := fun h =>
      let (i,t) := h.allocate exception
      (.object i,t)}

def scope : List Record := [.frame 2,.frame 1,.object 0 false]

def put (strict : Bool) (v : V) :=
  Assignment.Env.actions (context strict) 0 scope (fun h _ => some (.normal v,h))

structure Ordered (v : V) : Prop where
  missing : Resolves (context true) start scope (.normal none,start)
  failed : Executes (put true v) start (.throwValue (.object 3),afterError)
  fresh : start.node 3 = none ∧ afterError.node 3 = some exception
  identified : Get (context true).calls afterError 3 (key "constructor") (.object 3)
    2 (.normal (.object 2),afterError)
  stillAbsent : Resolves (context false) afterError scope (.normal none,afterError)
  createdNow : Executes (put false v) afterError (.normal v,created v)
  descriptor : (created v).node 0 = some (global v) ∧
    (global v).own (key "undeclared") = some (.data v true true true)
  retained : (created v).node 3 = some exception
  compileTargetAbsent : (global v).own (key "undeclared_at_compiletime") = none

theorem ordered (v : V) : Ordered v := by
  have m : Resolves (context true) start scope (.normal none,start) := resolve_iff.mp rfl
  have u : Resolves (context false) afterError scope (.normal none,afterError) := resolve_iff.mp rfl
  refine ⟨m,Assignment.run_iff.mp ?_,⟨rfl,rfl⟩,get_iff.mpr rfl,u,Assignment.run_iff.mp ?_,
    ⟨rfl,rfl⟩,rfl,rfl⟩
  · exact Assignment.Env.strict_missing m rfl rfl rfl
  · exact Assignment.Env.implicit_global (result:=true) u rfl rfl (set_iff.mpr rfl)

-- Reversing the helper's order suppresses the ReferenceError.
theorem reversed (v w : V) :
    Executes (put false v) start (.normal v,backwards v) ∧
    Resolves (context true) (backwards v) scope
      (.normal (some (.object 0 false)),backwards v) ∧
    Executes (put true w) (backwards v) (.normal w,backwards w) ∧
    ∀ x t, ¬ Executes (put true w) (backwards v) (.throwValue x,t) := by
  have second : Executes (put true w) (backwards v) (.normal w,backwards w) :=
    Assignment.run_iff.mp rfl
  exact ⟨Assignment.run_iff.mp rfl,resolve_iff.mp rfl,second,fun _ _ bad => by
    cases second.unique bad⟩

-- No script-level slot named var_declared is created by the predicate.
def localStart (v : V) : Store :=
  {script:={EvalCells.realm with globals:=global v}}
def localId (m : Bool) := if m then EvalCells.evalId else EvalCells.localId
def declared (m : Bool) (v : V) (w : Option V) :=
  (localStart v).bind (localId m) "var_declared" w

structure LocalAssignment (m : Bool) (v w : V) : Prop where
  permitted : gate true true m (localStart v) "var_declared" none =
    .ready (destination true true m)
  binding : instantiate (destination true true m) (localStart v) "var_declared" none =
    some (declared m v none)
  resolves : Resolves (EvalCells.context "var_declared" m) (declared m v none).heap
    (enter true inside) (.normal (some (.frame (localId m))),(declared m v none).heap)
  updated : writeVar (declared m v none) (destination true true m) "var_declared" w =
    some (declared m v (some w))
  localCell : fetch ⟨localId m,"var_declared"⟩ (declared m v (some w)).memory = some ⟨w,true⟩
  retained : (declared m v (some w)).script.globals = global v

theorem local_assignment (m : Bool) (v w : V) : LocalAssignment m v w := by
  refine ⟨?_,?_,resolve_iff.mp ?_,?_,?_,?_⟩ <;> cases m <;> rfl

end JsProof.Test262.SmStrictGlobal
