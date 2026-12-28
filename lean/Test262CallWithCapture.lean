import Test262CallWithEffects

/-!
Placement matters. Capturing before with reads the global. Capturing within the body reads the property even after a throw, catch and scope restoration. Nested with uses the outer object's __obj property, not the global variable again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)

namespace Captured

def slot := variableSlot "__func" .undef

def globals (x : V) := [variableSlot "a" x,variableSlot "__obj" (.object 1),slot]
def fresh (x y : V) := WithCapture.make (globals x) [data "a" y]
def small (x y : V) := WithCapture.make [variableSlot "a" x,variableSlot "__obj" (.object 1)]
  [data "a" y]

def captureA := close "__func" "a" environment
def destination := save (WithCapture.call "__func")

def first (x y : V) (inside : Bool) : Option V := do
  if inside then
    getResult (← normal (underGlobal (save localCall)) (small x y))
  else
    let s ← normal (close "__func" "a" globalScope) (fresh x y)
    getResult (← normal (underGlobal destination) s)

theorem placement (x y : V) : first x y false = some x ∧ first x y true = some y :=
  ⟨rfl,rfl⟩

def caught (body : Action) : Action :=
  TryFlow.run .undef body (some (fun _ => TryFlow.empty)) none

def abrupt (payload : V) :=
  follow captureA (TryFlow.raise payload)

def nested (x y z : V) : Machine :=
  {heap := ⟨[{properties := globals x},
    {properties := [data "a" y,data "__obj" (.object 2)]},
    {properties := [data "a" z]}],{}⟩}

def nestedClose := close "__func" "a" (.object 2 true)

def nestedAbrupt (payload : V) :=
  underGlobal (withName environment (follow nestedClose (TryFlow.raise payload)))

def code (s : Machine) : Option (Chain × V) := do
  let c ← codeAt s
  let (v,_) ← WithCapture.call "__func" s
  pure (c.saved,v)

theorem on_throw (x y tag : V) :
    ∃ s, underGlobal (abrupt tag) (fresh x y) = some (.thrown tag,s) ∧
      s.chain = [globalScope] ∧ code s = some ([environment,globalScope],y) ∧
      read s.heap 0 "a" = some x := ⟨_,rfl,rfl,rfl,rfl⟩

theorem nesting (x y z tag : V) :
    ∃ s, nestedAbrupt tag (nested x y z) = some (.thrown tag,s) ∧
      s.chain = [globalScope] ∧
      code s = some ([.object 2 true,environment,globalScope],z) ∧
      read s.heap 0 "a" = some x ∧ read s.heap 1 "a" = some y :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def run (x y tag : V) (third : Option V) (innerCatch : Bool) : Option V := do
  let s ← match third with
    | some z => normal (caught (nestedAbrupt tag)) (nested x y z)
    | none =>
      if innerCatch then do
        let t ← normal (underGlobal (caught (abrupt tag))) (fresh x y)
        failedDelete t
      else normal (caught (underGlobal (abrupt tag))) (fresh x y)
  getResult (← normal destination s)

theorem after (x y tag : V) (third : Option V) (innerCatch : Bool) :
    run x y tag third innerCatch = some (third.getD y) := by
  cases third <;> cases innerCatch <;> rfl

end Captured

end JsProof.Test262.CallWith
