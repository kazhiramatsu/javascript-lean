import Test262CallWithFunctionKey

/-!
Sloppy, simple functions create an ordinary writable callee descriptor on the argument bag. The outer object passed as the first actual has its own unrelated callee property. Resolving b falls through the with object and the activation to a predeclared global.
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

namespace Callee

def initial (named : Bool) (callee payload : V) : Store :=
  let shared := if named then data else variableSlot
  let props := [shared "callee" callee,variableSlot "b" .undef,shared "__obj" (.object 2)]
  let globals := if named then variableSlot "f" (.object 4) :: props else props
  let actuals := ArgumentScripts.withMethods false (Objects.Arguments.visible 3 [.object 2]) 4 5
  ⟨[{properties := globals},actuals,{properties := [data "callee" payload]}, {},
    fn 3 (if named then "f" else "") 0,fn 3 "values" 0],{}⟩

/-- Symbol id zero in the arguments object denotes Symbol.iterator.
Use a distinct identity for Symbol.unscopables. -/
def context (name : String) : Objects.Compound.Env.Context Memory :=
  {ctx name with
    unscopables := 1
    load := fun _ i => if name = "arguments" ∧ i = 0 then some (.object 1) else none}

def writeName (x : String) (owner : Record) (v : V) : Action := fun s => do
  let (out,h) ← WithEval.assign (context x) s.chain owner (constant v s.chain) s.heap
  pure (.normal (some out),⟨s.chain,h⟩)

def retrieve : ReadValue := fun s => WithEval.fetch (context "arguments") s.chain (.frame 0) s.heap

def done : Action := fun s => do
  let (v,h) ← retrieve s
  pure (.returned v,⟨s.chain,h⟩)

def body (named : Bool) (x : V) : Action := fun s => do
  let (v,h) ← retrieve s
  let changes := follow (writeName "callee" environment x) (writeName "b" globalScope (flag true))
  let run := if named then under v (follow changes done) else follow (under v changes) done
  run ⟨s.chain,h⟩

def invoke (named : Bool) (x : V) : ReadValue := fun s => do
  let t ← if named then do
      let (.object 4,h) ← load "f" globalScope s | none
      pure h
    else pure s.heap
  let (.object 2,h) ← load "__obj" globalScope ⟨s.chain,t⟩ | none
  let (.ok result,t) ← ReturnFlow.invoke .undef (body named x) ⟨.frame 0::s.chain,h⟩ | none
  pure (result,t.heap)

def after (named : Bool) (callee payload next : V) :=
  normal (save (invoke named next)) ⟨[globalScope],initial named callee payload⟩

theorem own_changed (named : Bool) (callee payload next : V) :
    ∃ s o, after named callee payload next = some s ∧ s.heap.node 1 = some o ∧
      o.own (key "callee") = some (.data next true false true) ∧
      o.own (Objects.Assign.indexKey 0) = some (.fresh (.object 2)) ∧
      o.own (.symbol 0) = some (.data (.object 5) true false true) ∧
      o.own (.symbol 1) = none ∧ read s.heap 2 "callee" = some payload ∧
      getResult s = some (.object 1) ∧ s.chain = [globalScope] := by
  cases named <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def run (named : Bool) (callee payload next : V) : Option (List V) := do
  let s ← after named callee payload next
  let (.object 2,h) ← load "__obj" globalScope s | none
  let .object i ← getResult s | none
  pure [← read h 0 "callee",← read h 2 "callee",← read h i "callee",← read h 0 "b"]

theorem observations (named : Bool) (callee payload next : V) :
    run named callee payload next = some [callee,payload,next,flag true] := by
  cases named <;> rfl

end Callee

end JsProof.Test262.CallWith
