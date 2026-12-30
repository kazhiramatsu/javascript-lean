import Test262SimpleFormalCreate
import Test262CallTargetFrame

/-!
The initializer closes over the script's lexical cells, including foo before its initialization. The call frame sees the initialized cells and shadows the intrinsic eval only for the dynamic extent of this call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormal
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)

def goal := TopLevel.Goal.script false
def rx := key "eval"
def fn := key "foo"
def obj := key "evalValue"
def counter := key "exprCallCount"
def intrinsic := GeneratorMeta.fn 1 "eval" 1
def host : Object := {prototype := some 0,properties := [GeneratorMeta.hidden "eval" (.object 5) true]}
def initial := ((FunctionNew.start.allocate host).2.allocate intrinsic).2
def freshObject : Object := {prototype := some 0}
def withValue := (initial.allocate freshObject).2
def withFunction := (ordinary withValue "foo" 1).2
def global : Env := ⟨host,[]⟩
def evalHead : Head := ⟨none,["eval"]⟩
def reserve := ((global.push counter ⟨none,true⟩).push obj ⟨none,true⟩).push fn ⟨none,true⟩
def before := (reserve.push counter ⟨some (num 0),true⟩).push obj ⟨some (.object 6),true⟩
def ready := before.push fn ⟨some (.object 8),true⟩
def activation := CallTarget.call 4 false 8 .absent [.object 6]
def localEval (env : Env) := (env.push rx ⟨none,true⟩).push rx ⟨some (.object 6),true⟩
def after := ready.push counter ⟨some (num 1),true⟩

def declarations : Option Env := do
  let env ← global.declare goal counter .mutable
  let env ← env.declare goal obj .mutable
  let env ← env.declare goal fn .mutable
  let env ← env.initialize counter (num 0)
  env.initialize obj (.object 6)

structure Called (n : Nat) : Prop where
  setup : declarations = some before
  payload : initial.allocate freshObject = (6,withValue)
  uninitialized : before.read goal fn = none
  shape : Created evalHead "foo" withValue before
  capture : capture before evalHead.label (.object 8) = before
  initialized : before.initialize fn (.object 8) = some ready
  target : ready.read goal fn = some (.object 8)
  actual : ready.read goal obj = some (.object 6)
  frame : activation.callee = 8 ∧ activation.receiver = some (.object 4) ∧
    activation.args = [.object 6] ∧ activation.newTarget = none
  bound : (ready.push rx ⟨none,true⟩).initialize rx (.object 6) = some (localEval ready)
  alias : Arguments.Selection.linked false activation.args.length evalHead.params 0 = true
  shadow : (localEval ready).read goal rx = some (.object 6) ∧
    (localEval ready).read goal obj = some (.object 6) ∧
    withFunction.node 6 = some freshObject
  update : (localEval ready).read goal counter = some (num 0) ∧
    CountedLoop.Increment 0 ∧ ready.assign goal counter (num 1) = some after
  retained : (localEval after).read goal rx = some (.object 6) ∧
    (localEval after).read goal counter = some (num 1)
  unchanged : TopLevel.find rx after.locals = none ∧
    after.target.own rx = some (.data (.object 5) true false true) ∧
    withFunction.node 5 = some intrinsic
  count : after.read goal counter = some (num n)
  expected : n = 1

theorem one_call {n} : n = 1 ↔ Called n := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,created ..,rfl,rfl,rfl,rfl,
      ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,
      ⟨rfl,CountedLoop.exact_increment (by decide),rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  · exact fun h => h.expected

/-- Shadowing preserves all outer references distinct from the formal.
The actual value is observed without any call to the eval intrinsic. -/
theorem shadows (env : Env) (v : V) (other : Key) (ne : rx ≠ other) :
    let active := env.push rx ⟨some v,true⟩
    active.read goal rx = some v ∧ active.read goal other = env.read goal other :=
  ⟨TopLevel.read_head ..,TopLevel.read_other _ _ ne _⟩

end JsProof.Test262.SimpleFormal
