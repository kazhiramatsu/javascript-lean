import Test262ArrayLiveState

/-!
Body operations receive the slot value already read by the array
algorithm. A write to the receiver cannot replace that argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

def Mutation.evaluate (x : V) : Mutation → Option Bool
  | .different v => some (!GeneratorMeta.strict x (.primitive v))
  | .atLeast n => do
    let .primitive (.number v) := x | none
    return v.ge (.ofNat n)

def update (a : Change) (x : V) (h : Memory) : Option Reply := do
  let t ← ArrayDelete.write h source a.index (.primitive a.value)
  let ret := (a.answer.map flag).getD .undef
  if ← a.test.evaluate x then
    return (.normal ret,← setValue t global (key a.name) (flag a.assign))
  return (.normal ret,t)

def observeLength (h : Memory) (n : Nat) (args : List V) : Option Reply := do
  let [_,_,_,.object id] := args | none
  guard (decide (id = source))
  let v ← Indexed.read h id lengthKey
  return (.normal (flag (GeneratorMeta.strict v (num n))),h)

def invoke (a : Action) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  match a with
  | .freeze _ => return (.normal .undef,← freeze h)
  | .size _ n => observeLength h n fn.args
  | .mark c =>
    let [x,_,.object i] := fn.args | none
    guard (decide (i = source))
    update c x h
  | .sum => ArrayDelete.answer h fn.args .add
  | .track count probe =>
    let i ← ArrayOrder.position false fn.args
    let state : ArrayOrder.Init := {count:=some count,marks:=true}
    ArrayOrder.runBody (.keys state probe) false h i

def ops (p : Program) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with
    invoke := invoke p.action
    allocate := ArraySpecies.create IteratorMutate.species}

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.initial.map Value.primitive⟩

variable {p : Program} {h : Memory} {c : Change} {x : V} {out : Reply} {fn : Invocation}

theorem updated (ok : update c x h = some out) :
    ∃ t, ArrayDelete.Written h source c.index (.primitive c.value) t ∧
      ((c.test.evaluate x = some false ∧ out.2 = t) ∨
        (c.test.evaluate x = some true ∧
          Set IteratorCells.invoke t global (key c.name) (flag c.assign) (.object global)
          t.nodes.length (.normal true,out.2))) := by
  obtain ⟨t,write,rest⟩ := unpack ok
  obtain ⟨b,test,done⟩ := unpack rest
  refine ⟨t,ArrayDelete.written write,?_⟩
  cases b with
  | false => cases done; exact .inl ⟨test,rfl⟩
  | true =>
    obtain ⟨_,put,last⟩ := unpack done
    cases last
    exact .inr ⟨test,assigned put⟩

theorem live_length {n prev cur idx}
    (ok : observeLength h n [prev,cur,idx,.object source] = some out) :
    ∃ v, Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal v,h) ∧ out = (.normal (flag (GeneratorMeta.strict v (num n))),h) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨v,hit,done⟩ := unpack rest
  cases done
  exact ⟨v,Indexed.get_data hit _,rfl⟩

theorem body_called {tr ev} (run : ArrayCallback.Executes (ops p) h (request p) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    ArrayCallback.LastArgument fn source ∧
      ∃ prior result, invoke p.action prior fn = some result := by
  refine ⟨ArrayCallback.original_receiver rfl run mem called,?_⟩
  cases run with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,ran⟩

theorem freezes_method {wrapper} (ok : invoke (.freeze wrapper) h fn = some out) :
    out.1 = .normal .undef ∧ freeze h = some out.2 := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,hit,done⟩ := unpack rest
  cases done
  exact ⟨rfl,hit⟩
end JsProof.Test262.ArrayLive
