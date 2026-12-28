import Test262ArrayInheritedSetup

/-!
Ordinary data reads and array species allocation retain the original
receiver. A callback sees the object identified by the argument,
not the holder of an inherited property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
def ordered (first : Bool) (x y : V) :=
  if first then GeneratorMeta.strict x y else GeneratorMeta.strict y x

def answer (fn : Function) (h : Memory) (v index : V) : Option (Outcome State V) := do
  if ordered fn.indexFirst index (num fn.atIndex) then
    let shared ← Indexed.read h global sharedKey
    let eq := ordered fn.argumentFirst v shared
    match fn.answer with
    | .compare neg _ => return (.normal (flag (eq != neg)),h)
    | .save _ => return (.normal .undef,← setValue h global resultKey (flag eq))
  else
    match fn.answer with
    | .compare _ fallback => return (.normal (flag fallback),h)
    | .save _ => return (.normal .undef,h)

def invoke (fn : Function) (id : ObjectId) (h : Memory) (call : Invocation) :
    Option (Outcome State V) := do
  guard (decide (call.callback = .object mapFn))
  let [v,i,.object j] := call.args | none
  guard (decide (j = id))
  answer fn h v i

def species (p : Program) (id : ObjectId) : ArraySpecies.Ops State :=
  { ArrayPrepare.species with
    isArray := fun h i => if i = id then some (.normal p.shape.direct,h) else none }

def ops (p : Program) (id : ObjectId) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    invoke:=invoke p.fn id,allocate:=ArraySpecies.create (species p id) }

def request (p : Program) (id : ObjectId) : ArrayCallback.Request :=
  ⟨p.method,.object id,.object mapFn,none⟩

def runMethod (p : Program) (id : ObjectId) (h : Memory) :=
  ArrayCallback.Gap.run (ops p id) h (request p id) p.shape.schedule

variable {p : Program} {id : ObjectId} {h t : Memory} {out : Outcome State V}

theorem ordinary_ops (p : Program) (id : ObjectId) : ArrayCallback.Gap.ordinary (ops p id) :=
  ⟨IteratorCells.invoke,IteratorCells.box,(IteratorCells.callback .undef).base.convert,rfl⟩

theorem replay (ok : runMethod p id h = some out) :
    Replayed (ops p id) h (request p id) out := by
  refine ArrayCallback.Gap.run_sound (schedule:=p.shape.schedule) ?_ ok
  intro q t prep
  rw [(BranchScripts.same_request prep).1]
  exact ordinary_ops p id

theorem receiver {call : Invocation} {fn : Function}
    (ok : invoke fn id h call = some out) :
    call.callback = .object mapFn ∧ ∃ value index,
      call.args = [value,index,.object id] ∧ answer fn h value index = some out := by
  obtain ⟨_,cb,ran⟩ := unpack ok
  refine ⟨of_decide_eq_true (guarded cb),?_⟩
  cases args : call.args with
  | nil => rw [args] at ran; cases ran
  | cons v tail =>
    cases tail with
    | nil => rw [args] at ran; cases ran
    | cons i tail =>
      cases tail with
      | nil => rw [args] at ran; cases ran
      | cons obj tail =>
        cases tail with
        | cons => rw [args] at ran; cases obj <;> cases ran
        | nil =>
          cases obj with
          | object j =>
            rw [args] at ran
            obtain ⟨_,arg,done⟩ := unpack ran
            have eq := of_decide_eq_true (guarded arg)
            cases eq
            exact ⟨_,_,rfl,done⟩
          | _ => rw [args] at ran; cases ran

theorem callback {tr : Trail State} {ev fn}
    (ok : ArrayCallback.Executes (ops p id) h (request p id) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    ∃ start result v idx, fn.args = [v,idx,.object id] ∧ answer p.fn start v idx = some result := by
  cases ok with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨start,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,(receiver ran).2⟩

theorem saved {fn : Function} {index v b} (form : fn.answer = .save b)
    (atKey : ordered fn.indexFirst index (num fn.atIndex) = true)
    (ok : answer fn h v index = some out) :
    ∃ shared, Get IteratorCells.invoke h global sharedKey (.object global) h.nodes.length
      (.normal shared,h) ∧ out.1 = .normal .undef ∧
      Set IteratorCells.invoke h global resultKey (flag (ordered fn.argumentFirst v shared))
        (.object global) h.nodes.length (.normal true,out.2) := by
  rw [answer,ite_eq_left atKey] at ok
  obtain ⟨x,read,rest⟩ := unpack ok
  dsimp only at rest
  rw [form] at rest
  obtain ⟨u,write,eq⟩ := unpack rest
  cases eq
  exact ⟨x,Indexed.get_data read _,rfl,assigned write⟩
end JsProof.Test262.ArrayInherited
