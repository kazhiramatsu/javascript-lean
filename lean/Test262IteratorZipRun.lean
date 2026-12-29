import Test262IteratorZipCalls

/-!
Resolve the named static method, evaluate its argument objects, read
mode, acquire each input, allocate a branded helper, then run explicit
requests on the continuation returned by the previous request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def method (keyed : Bool) : IteratorDraft.Method := if keyed then .zipKeyed else .zip

structure ProgramState where
  heap : Memory
  mode : Zip.Mode := .shortest
  format : Zip.Format := .array arrayProto
  lanes : List Zip.Lane := []

def machine (w : ProgramState) : Zip.Machine State := ⟨hooks,0,w.mode,w.format⟩

def create (cfg : Zip.Config) (h : Memory) (fmt : Zip.Format) (xs : List Zip.Lane) :
    ProgramState :=
  let (id,u) := h.allocate {prototype := some helperProto}
  let t := save (Helper.phase u .suspendedStart) {data u with helper := some id}
  ⟨t,cfg.mode,fmt,xs⟩

def start (input : Input) (h : Memory) : Option ProgramState := do
  let m := method input.keyed
  guard (read h IteratorDraft.ctor (key m.key) = some (.object m.id))
  let (src,opt,t) ← arguments input h
  let (.normal cfg,u) ← Zip.configure hooks t (.object src) opt | none
  if input.keyed then
    let (.normal (ks,xs),v) ← Zip.keyedLanes hooks (Zip.ordinary hooks) symbol cfg u | none
    return create cfg v (.keyed ks) xs
  else
    let (.normal xs,v) ← Zip.arrayLanes hooks symbol (input.refs.length+1) cfg u | none
    return create cfg v (.array arrayProto) xs

def rowMatches (h : Memory) (result : V) (index : Key) (n : Nat) (arr : Bool) : Bool :=
  match result with
  | .object id =>
    match read h id IteratorResult.valueKey with
    | some (.object row) =>
      decide (read h id IteratorResult.doneKey = some (flag false)) &&
      decide (read h row index = some (num n)) &&
      (!arr || decide (read h row Assign.lengthKey = some (num 1)))
    | _ => false
  | _ => false

def accepts : Expected → Answer → Bool
  | .throws .typeError,(.typeError,_) => true
  | .throws .expected,(.throwValue (.object i),h) =>
    decide ((h.node i).map Object.prototype = some (some expectedProto))
  | .throws .test,(.throwValue (.object i),h) =>
    decide ((h.node i).map Object.prototype = some (some testProto))
  | .effect,(.normal _,_) => true
  | .done true,(.normal v,h) => doneResult h v .undef true
  | .done false,(.normal (.object i),h) =>
    decide (read h i IteratorResult.doneKey = some (flag true))
  | .array n,(.normal v,h) => rowMatches h v (Assign.indexKey 0) n true
  | .keyed s n,(.normal v,h) => rowMatches h v (key s) n false
  | _,_ => false

def update (w : ProgramState) (answer : Zip.Response State) : ProgramState :=
  {w with heap := answer.answer.2, lanes := answer.lanes}

def command (w : ProgramState) : Action → Option ProgramState
  | .start input => start input w.heap
  | .request q expected => do
    guard (invokes w.heap q)
    let result ← Zip.resume (machine w) w.lanes w.heap q
    guard (accepts expected result.answer)
    return update w result
  | .reset => some {w with heap := save w.heap {data w.heap with log := []}}
  | .trace effects => if (data w.heap).log.reverse = effects then some w else none
  | .count n => if (data w.heap).returns = n then some w else none

def run : List Action → ProgramState → Option ProgramState
  | [],w => if (data w.heap).invalid then none else some w
  | a::rest,w => do run rest (← command w a)
end JsProof.Test262.IteratorZip
